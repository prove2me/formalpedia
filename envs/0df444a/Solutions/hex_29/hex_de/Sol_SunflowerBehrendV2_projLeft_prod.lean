-- Prove2me | solution 1 for SunflowerBehrendV2.projLeft_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:55:58.696742+00:00
-- url     : https://prove2.me/submissions/f7240324-197f-4de1-b3da-b4b28aa14492

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {U : Nat} {A B : List Nat} (hA : ∀ x ∈ A, x < U) :
    projLeft U (A ++ shiftSet U B) = A := by
  unfold projLeft
  rw [List.filter_append]
  have h1 : A.filter (fun x => decide (x < U)) = A := by
    induction A with
    | nil => rfl
    | cons a rest ih =>
        have ha : a < U := hA a (List.mem_cons_self ..)
        simp only [List.filter_cons, decide_eq_true ha, ite_true]
        rw [ih (fun x hx => hA x (List.mem_cons_of_mem a hx))]
  have h2 : (shiftSet U B).filter (fun x => decide (x < U)) = [] := by
    induction B with
    | nil => rfl
    | cons b rest ih =>
        have hlt : ¬ (b + U < U) := by omega
        simp only [shiftSet, List.map_cons, List.filter_cons, decide_eq_false hlt, Bool.false_eq_true, ite_false]
        exact ih
  rw [h1, h2, List.append_nil]
