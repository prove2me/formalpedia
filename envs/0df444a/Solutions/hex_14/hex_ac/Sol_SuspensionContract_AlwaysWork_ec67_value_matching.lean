-- Prove2me | solution 1 for SuspensionContract.AlwaysWork.ec67_value_matching
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:51.162874+00:00
-- url     : https://prove2.me/submissions/1eb25ff8-3112-4e1e-9eb5-8ea952a39391

import Mathlib
import Definitions.hex_57.hex_9d.Def_SuspensionContract_AlwaysWork_Setting
import Definitions.hex_42.hex_d8.Def_SuspensionContract_AlwaysWork_ValueFunctions

open SuspensionContract.AlwaysWork

theorem solution (P : Params) (hP : P.Standing) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ : θ ≤ P.wbar) :
    P.Vc (P.C1 θ) θ = P.Vbar + P.mOf θ * (θ - P.wbar) ∧
      deriv (P.Vc (P.C1 θ)) θ = P.mOf θ := by
  obtain ⟨hr, hrρ⟩ := hP.2.2.2.1
  have hρ := hr.trans_le hrρ
  let t := P.r / P.ρ * θ ^ (P.r / P.ρ - 1)
  have ht : 0 < t := mul_pos (div_pos hr hρ) (Real.rpow_pos_of_pos hθ0 _)
  have hD : 0 < (P.ρ / P.r - 1) * θ + P.wbar :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ((one_le_div hr).mpr hrρ)) hθ0.le)
      (hθ0.trans_le hθ)
  have hc : P.C1 θ * t * ((P.ρ / P.r - 1) * θ + P.wbar) =
      P.Vbar - P.vlow - P.wbar := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos ht hD).ne'
  have hm : P.mOf θ = 1 + P.C1 θ * t := by
    unfold Params.mOf
    rw [div_eq_iff hD.ne', add_mul, one_mul, hc]
    ring
  rw [hm]
  constructor
  · have hp : θ ^ (P.r / P.ρ) = t * (P.ρ / P.r * θ) := by
      dsimp [t]
      rw [mul_mul_mul_comm, div_mul_div_cancel₀ hρ.ne', div_self hr.ne', one_mul,
        Real.rpow_sub_one hθ0.ne', div_mul_cancel₀ _ hθ0.ne']
    rw [Params.Vc, hp]
    linear_combination hc
  · have hd : HasDerivAt (fun w : ℝ => w ^ (P.r / P.ρ)) t θ :=
      Real.hasDerivAt_rpow_const (Or.inl hθ0.ne')
    exact (((hasDerivAt_id' θ).const_add P.vlow).add (hd.const_mul (P.C1 θ))).deriv
