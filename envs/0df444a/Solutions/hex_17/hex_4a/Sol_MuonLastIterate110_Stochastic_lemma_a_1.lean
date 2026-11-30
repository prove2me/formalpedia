-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.lemma_a_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:14:48.898908+00:00
-- url     : https://prove2.me/submissions/ce66eae6-68a6-4976-8e7d-247c31db19f8

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open scoped RealInnerProductSpace

namespace MuonLastIterate110.Stochastic.C2Aux

theorem hasGradient_of_A31 {m n : ℕ} {F : Mat m n → ℝ} {L Finf : ℝ}
    (hF : Assumption31 F L Finf) (x : Mat m n) : HasGradientAt F (gradient F x) x :=
  ((hF.1.differentiable (by norm_num)) x).hasGradientAt

theorem descent {m n : ℕ} {F : Mat m n → ℝ} {L Finf : ℝ}
    (hF : Assumption31 F L Finf) (X Y : Mat m n) :
    F Y ≤ F X + ⟪gradient F X, Y - X⟫ + L / 2 * ‖Y - X‖ ^ 2 := by
  set d := Y - X with hd
  have hL := hF.2.1
  let f : ℝ → ℝ := fun t => F (X + t • d) - t * ⟪gradient F X, d⟫ - L / 2 * t ^ 2 * ‖d‖ ^ 2
  let f' : ℝ → ℝ := fun t => ⟪gradient F (X + t • d), d⟫ - ⟪gradient F X, d⟫ - L * t * ‖d‖ ^ 2
  have hder : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => X + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add X
    have h2 : HasDerivAt (fun s : ℝ => F (X + s • d)) ⟪gradient F (X + t • d), d⟫ t := by
      have := (hasGradient_of_A31 hF (X + t • d)).hasFDerivAt.comp_hasDerivAt t h1
      exact this
    have h3 : HasDerivAt (fun s : ℝ => s * ⟪gradient F X, d⟫) ⟪gradient F X, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F X, d⟫
    have h4 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      rw [show ((2:ℕ):ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at this
      exact this.congr_deriv (by ring)
    exact (h2.sub h3).sub h4
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact HasDerivAt.continuousOn (fun t _ => hder t)
    · intro t _; exact (hder t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : (0:ℝ) < t := ht
      show ⟪gradient F (X + t • d), d⟫ - ⟪gradient F X, d⟫ - L * t * ‖d‖ ^ 2 ≤ 0
      rw [← inner_sub_left]
      have hcs := real_inner_le_norm (gradient F (X + t • d) - gradient F X) d
      have hlip := hF.2.2.2 (X + t • d) X
      have : X + t • d - X = t • d := by abel
      rw [this, norm_smul, Real.norm_of_nonneg ht'.le] at hlip
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      nlinarith
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [f, one_smul, one_mul, zero_mul, sub_zero, one_pow] at this
  have hY : X + d = Y := by rw [hd]; abel
  rw [hY] at this
  have h0 : F (X + (0:ℝ) • d) = F X := by rw [zero_smul, add_zero]
  linarith

end MuonLastIterate110.Stochastic.C2Aux

open MuonLastIterate110.Stochastic in
theorem solution {m n : ℕ} (F : Mat m n → ℝ) (L Finf : ℝ) (hF : Assumption31 F L Finf)
    (X : Mat m n) :
    ‖gradient F X‖ ^ 2 ≤ 2 * L * (F X - Finf) := by
  have hL := hF.2.1
  have h := C2Aux.descent hF X (X - L⁻¹ • gradient F X)
  have hlow := hF.2.2.1 (X - L⁻¹ • gradient F X)
  have e1 : X - L⁻¹ • gradient F X - X = -(L⁻¹ • gradient F X) := by abel
  rw [e1, inner_neg_right, inner_smul_right, norm_neg, norm_smul, real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (inv_nonneg.2 hL.le)] at h
  have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  have key : F (X - L⁻¹ • gradient F X) ≤ F X - L⁻¹ / 2 * ‖gradient F X‖ ^ 2 := by
    have : L / 2 * (L⁻¹ * ‖gradient F X‖) ^ 2 = L⁻¹ / 2 * ‖gradient F X‖ ^ 2 := by
      field_simp
    nlinarith
  have : L⁻¹ * ‖gradient F X‖ ^ 2 ≤ 2 * (F X - Finf) := by linarith
  have := mul_le_mul_of_nonneg_left this hL.le
  rw [← mul_assoc, hLi, one_mul] at this
  linarith
