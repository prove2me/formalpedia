-- Prove2me | solution 2 for WeightedUnionClosed.gated_family_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:41:58.426281+00:00
-- url     : https://prove2.me/submissions/f966ebb7-c608-4b91-95cb-d31088192ce8

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {U E' : Type} (H : (E' → Bool) → Prop) (Emax : E' → Bool)
    (hH : IsUnionClosed (subsetSemilattice E') H)
    (hmax : ∀ T, H T → bUnion Emax T = Emax) :
    IsUnionClosed (subsetSemilattice (Sum U (U × E'))) (GatedFamily H Emax) := by
  intro X Y hX hY u
  have hXu := hX u
  have hYu := hY u
  constructor
  · exact hH (fun e => X (Sum.inr (u, e))) (fun e => Y (Sum.inr (u, e))) hXu.1 hYu.1
  · intro hXY
    change (X (Sum.inl u) || Y (Sum.inl u)) = true at hXY
    cases hx : X (Sum.inl u)
    · rw [hx] at hXY
      simp only [Bool.false_or] at hXY
      have hYe : (fun e => Y (Sum.inr (u, e))) = Emax := hYu.2 hXY
      have hcomm : bUnion (fun e => X (Sum.inr (u, e))) (fun e => Y (Sum.inr (u, e))) =
          bUnion (fun e => Y (Sum.inr (u, e))) (fun e => X (Sum.inr (u, e))) :=
        (subsetSemilattice E').join_comm _ _
      change bUnion (fun e => X (Sum.inr (u, e))) (fun e => Y (Sum.inr (u, e))) = Emax
      rw [hcomm, hYe]
      exact hmax _ hXu.1
    · have hXe : (fun e => X (Sum.inr (u, e))) = Emax := hXu.2 hx
      change bUnion (fun e => X (Sum.inr (u, e))) (fun e => Y (Sum.inr (u, e))) = Emax
      rw [hXe]
      exact hmax _ hYu.1
