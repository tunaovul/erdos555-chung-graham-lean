import Erdos555ChungGraham

/-! Checks that `Erdos555ChungGraham.chung_graham` proves `Erdos555ChungGraham.statement` and prints
the axioms the proof depends on. -/

theorem check : Erdos555ChungGraham.statement := Erdos555ChungGraham.chung_graham

#print axioms check
