-- Prove2me | solution 1 for NullConeAxialCapAnchor.sharp_seed_transfer_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T01:42:43.537871+00:00
-- url     : https://prove2.me/submissions/eee9b77c-84cf-4ef0-bf6b-45f50102d1ba

import Mathlib.Analysis.InnerProductSpace.LinearMap

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P B C : H →L[ℂ] H) (V W : H ≃ₗᵢ[ℂ] H) (ψ model : H)
    (hψ : P ψ = ψ) (hV : ∀ x, P x = x → V x = x)
    (hPV : ∀ x, P (V x) = P x)
    (hPW : ∀ x, P (W x) = W (P x))
    (hPB : ∀ x, P (B x) = B (P x))
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) :
    let D := fun x : H => V (C (V.symm x)) - C x
    let response := B (W (D ψ) - D (W ψ))
    P response = 0 ∧ ‖P model‖ ≤ ‖model - response‖ := by
  let D := fun x : H => V (C (V.symm x)) - C x
  let response := B (W (D ψ) - D (W ψ))
  change P response = 0 ∧ ‖P model‖ ≤ ‖model - response‖
  have hD (x : H) (hx : P x = x) : P (D x) = 0 := by
    have hinv : V.symm x = x := by
      calc
        V.symm x = V.symm (V x) := congrArg V.symm (hV x hx).symm
        _ = x := V.symm_apply_apply x
    dsimp [D]
    rw [hinv, map_sub, hPV, sub_self]
  have hw : P (W ψ) = W ψ := by rw [hPW, hψ]
  have hzero : P response = 0 := by
    dsimp only [response]
    rw [hPB, map_sub, hPW, hD ψ hψ, hD (W ψ) hw, map_zero, sub_zero, map_zero]
  exact ⟨hzero, by simpa only [map_sub, hzero, sub_zero] using hP (model - response)⟩
