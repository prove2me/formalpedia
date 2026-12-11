-- Prove2me | solution 1 for WeightedUnionClosed.regime_III_global_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:43:50.26854+00:00
-- url     : https://prove2.me/submissions/044adb6d-22bd-4a1d-bee7-5c93cc05b7af

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution
    {α W : Type} (J : JoinSemilattice α)
    (leW ltW : W → W → Prop) (zeroW : W)
    (hnonneg : ∀ x, leW zeroW x)
    (htotal : ∀ x y, leW x y ∨ ltW y x)
    (hzero_or_pos : ∀ x, x = zeroW ∨ ltW zeroW x)
    (meanLe : W → W → W → Prop)
    (hpos_left : ∀ u v z, ltW zeroW u → meanLe u v z → ltW zeroW z)
    (hstrict_right : ∀ u v, ltW zeroW v → ltW v u → ¬ meanLe u v v)
    (w : α → W)
    (hM : ∀ a b, meanLe (w a) (w b) (w (J.join a b))) :
    ∀ a b, leJ J a b → leW (w a) (w b) := by
  intro a b hab
  cases hzero_or_pos (w a) with
  | inl ha0 => rw [ha0]; exact hnonneg (w b)
  | inr hapos =>
    have hjoin : w (J.join a b) = w b := by rw [hab]
    have hMb : meanLe (w a) (w b) (w b) := by
      have h0 := hM a b
      rw [hjoin] at h0
      exact h0
    have hbpos : ltW zeroW (w b) := hpos_left (w a) (w b) (w b) hapos hMb
    cases htotal (w a) (w b) with
    | inl hle => exact hle
    | inr hlt => exact False.elim (hstrict_right (w a) (w b) hbpos hlt hMb)
