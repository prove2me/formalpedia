-- Prove2me | solution 1 for WeightedUnionClosed.gated_family_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:41:32.987756+00:00
-- url     : https://prove2.me/submissions/ccf53a23-2ba1-4f2c-a9f9-463930c9ff1a

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {U E' : Type} (H : (E' → Bool) → Prop) (Emax : E' → Bool)
    (hH : IsUnionClosed (subsetSemilattice E') H)
    (hmax : ∀ T, H T → bUnion Emax T = Emax) :
    IsUnionClosed (subsetSemilattice (Sum U (U × E'))) (GatedFamily H Emax) := by
  intro X Y hX hY u
  obtain ⟨hXH, hXg⟩ := hX u
  obtain ⟨hYH, hYg⟩ := hY u
  refine ⟨hH _ _ hXH hYH, ?_⟩
  intro h
  have h' : (X (Sum.inl u) || Y (Sum.inl u)) = true := h
  have hf : (fun e => bUnion X Y (Sum.inr (u, e))) = bUnion (fun e => X (Sum.inr (u, e))) (fun e => Y (Sum.inr (u, e))) := rfl
  show (fun e => bUnion X Y (Sum.inr (u, e))) = Emax
  rw [hf]
  rcases Bool.or_eq_true_iff.mp h' |>.imp id id with hx | hy
  · rw [hXg hx]; exact hmax _ hYH
  · rw [hYg hy]
    have : bUnion (fun e => X (Sum.inr (u, e))) Emax = bUnion Emax (fun e => X (Sum.inr (u, e))) :=
      funext fun e => Bool.or_comm _ _
    rw [this]; exact hmax _ hXH
