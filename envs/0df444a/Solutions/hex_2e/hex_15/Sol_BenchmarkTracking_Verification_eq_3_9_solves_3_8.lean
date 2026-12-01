-- Prove2me | solution 1 for BenchmarkTracking.Verification.eq_3_9_solves_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:23:23.995985+00:00
-- url     : https://prove2.me/submissions/bc9d53ca-70cf-446f-b64e-9408a33d5bd0

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open Set Matrix
open scoped Matrix

namespace BenchmarkTracking.Verification

private theorem mu_covInv_dot {d : ℕ} (M : Params d) (v : Fin d → ℝ) :
    M.mu ⬝ᵥ (M.covInv *ᵥ v) = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ (M.sigma⁻¹ *ᵥ v) := by
  unfold Params.covInv
  rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]

private theorem mu_covInv_sigma {d : ℕ} (M : Params d) (hdet : M.sigma.det ≠ 0) (v : Fin d → ℝ) :
    M.mu ⬝ᵥ (M.covInv *ᵥ (M.sigma *ᵥ v)) = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ v := by
  rw [mu_covInv_dot, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

private theorem dot_self_pos_of_ne {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  unfold dotProduct
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem alpha_sq {d : ℕ} (M : Params d) :
    M.alpha ^ 2 = (M.sigma⁻¹ *ᵥ M.mu) ⬝ᵥ (M.sigma⁻¹ *ᵥ M.mu) := by
  unfold Params.alpha
  rw [Real.sq_sqrt, mu_covInv_dot]
  rw [mu_covInv_dot]
  unfold dotProduct
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)

private theorem alpha_pos {d : ℕ} (M : Params d) (hM : M.Standing) : 0 < M.alpha := by
  obtain ⟨-, hdet, hmu, -⟩ := hM
  unfold Params.alpha
  apply Real.sqrt_pos.mpr
  rw [mu_covInv_dot]
  apply dot_self_pos_of_ne
  intro h0
  apply hmu
  have : M.sigma *ᵥ (M.sigma⁻¹ *ᵥ M.mu) = M.mu := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [← this, h0, Matrix.mulVec_zero]

private theorem abs_dot_le {d : ℕ} (a g : Fin d → ℝ) (hg : g ⬝ᵥ g = 1) :
    |a ⬝ᵥ g| ≤ Real.sqrt (a ⬝ᵥ a) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a g
  have h1 : a ⬝ᵥ a = ∑ i, a i ^ 2 := by unfold dotProduct; simp [sq]
  have h2 : g ⬝ᵥ g = ∑ i, g i ^ 2 := by unfold dotProduct; simp [sq]
  rw [h1]
  rw [h2] at hg
  rw [hg, mul_one] at this
  exact this

private theorem abs_rho1_le_one {d : ℕ} (M : Params d) (hM : M.Standing) : |M.rho1| ≤ 1 := by
  have hα := alpha_pos M hM
  obtain ⟨-, hdet, -, -, -, hg, -⟩ := hM
  unfold Params.rho1
  rw [mu_covInv_sigma M hdet, abs_div, abs_of_pos hα, div_le_one hα]
  have := abs_dot_le (M.sigma⁻¹ *ᵥ M.mu) M.gamma hg
  unfold Params.alpha
  rwa [mu_covInv_dot]

private theorem abs_rho2_le_one {d : ℕ} (M : Params d) (hM : M.Standing) : |M.rho2| ≤ 1 := by
  have hα := alpha_pos M hM
  obtain ⟨-, hdet, -, -, -, -, hg, -⟩ := hM
  unfold Params.rho2
  rw [mu_covInv_sigma M hdet, abs_div, abs_of_pos hα, div_le_one hα]
  have := abs_dot_le (M.sigma⁻¹ *ᵥ M.mu) M.eta hg
  unfold Params.alpha
  rwa [mu_covInv_dot]

private theorem ell_props {d : ℕ} (M : Params d) (hα : 0 < M.alpha) (hZ : M.kappa2 < M.muZ) (ρ : ℝ)
    (hρ : M.muZ < ρ) :
    M.alpha ^ 2 / 2 * M.ell ρ ^ 2 + (ρ - M.kappa2 - M.alpha ^ 2 / 2) * M.ell ρ + M.muZ - ρ = 0 ∧
      0 < M.ell ρ ∧ M.ell ρ < 1 := by
  set a := M.alpha with ha
  set b := ρ - M.kappa2 - a ^ 2 / 2 with hb
  have ha2 : 0 < a ^ 2 := by positivity
  have hD : 0 ≤ b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ) := by nlinarith
  set s := Real.sqrt (b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ)) with hs
  have hs2 : s ^ 2 = b ^ 2 + 2 * a ^ 2 * (ρ - M.muZ) := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hell : M.ell ρ = (-b + s) / a ^ 2 := rfl
  have hsb : b < s := by
    by_contra h; push_neg at h
    nlinarith [mul_pos ha2 (sub_pos.mpr hρ)]
  have hab : 0 < a ^ 2 + b := by rw [hb]; nlinarith
  have hs1 : s < a ^ 2 + b := by
    by_contra h; push_neg at h
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hell]; field_simp; nlinarith
  · rw [hell]; apply div_pos _ ha2; linarith
  · rw [hell, div_lt_one ha2]; linarith

private theorem derivWithin_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {x : ℝ} (hx : 0 ≤ x) : derivWithin f (Ici 0) x = f' x :=
  (hf x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

private theorem hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun a => Real.exp (c * a)) (c * Real.exp (c * x)) x := by
  have := ((hasDerivAt_id x).const_mul c).exp
  simp only [id, mul_one] at this
  convert this using 1; ring

/-- generic explicit function `A e^{k r} + Bc e^{-r} + z (E e^{-r} − F e^{-ℓ r})` -/
private theorem explicit_sol38_generic {d : ℕ} (M : Params d) (ρ A k Bc E F ℓ : ℝ)
    (hk : M.alpha ^ 2 / 2 * A * k ^ 2 + (M.alpha ^ 2 / 2 - ρ) * A * k +
      (1 - M.p) / M.p * M.beta ^ (-M.p / (1 - M.p)) = ρ * A)
    (hkk : k = M.p / (1 - M.p))
    (hE : E = M.beta)
    (hℓ : M.alpha ^ 2 / 2 * (-F * ℓ ^ 2) + (M.alpha ^ 2 / 2 - ρ) * (F * ℓ) + M.muZ * (-F) +
      M.kappa2 * (F * ℓ) = ρ * (-F))
    (hN : A * k - Bc + 0 = 0) (hF : F * ℓ - E = 0) :
    IsClassicalSol38 M ρ (fun r z => A * Real.exp (k * r) + Bc * Real.exp ((-1) * r) +
      z * (E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r))) := by
  set l : ℝ → ℝ → ℝ := fun r z => A * Real.exp (k * r) + Bc * Real.exp ((-1) * r) +
      z * (E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r)) with hl
  -- r-derivative
  set lr : ℝ → ℝ → ℝ := fun r z => A * (k * Real.exp (k * r)) + Bc * ((-1) * Real.exp ((-1) * r)) +
      z * (E * ((-1) * Real.exp ((-1) * r)) - F * ((-ℓ) * Real.exp ((-ℓ) * r))) with hlr
  have hdr : ∀ z r, HasDerivAt (fun a => l a z) (lr r z) r := by
    intro z r
    exact (((hasDerivAt_exp_mul k r).const_mul A).add ((hasDerivAt_exp_mul (-1) r).const_mul Bc)).add
      ((((hasDerivAt_exp_mul (-1) r).const_mul E).sub
        ((hasDerivAt_exp_mul (-ℓ) r).const_mul F)).const_mul z)
  set lrr : ℝ → ℝ → ℝ := fun r z => A * (k * (k * Real.exp (k * r))) +
      Bc * ((-1) * ((-1) * Real.exp ((-1) * r))) +
      z * (E * ((-1) * ((-1) * Real.exp ((-1) * r))) - F * ((-ℓ) * ((-ℓ) * Real.exp ((-ℓ) * r))))
    with hlrr
  have hdrr : ∀ z r, HasDerivAt (fun a => lr a z) (lrr r z) r := by
    intro z r
    exact (((((hasDerivAt_exp_mul k r).const_mul k).const_mul A).add
      (((hasDerivAt_exp_mul (-1) r).const_mul (-1)).const_mul Bc))).add
      (((((hasDerivAt_exp_mul (-1) r).const_mul (-1)).const_mul E).sub
        (((hasDerivAt_exp_mul (-ℓ) r).const_mul (-ℓ)).const_mul F)).const_mul z)
  -- z-derivatives
  have hdz : ∀ r z, HasDerivAt (fun b => l r b)
      (E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r)) z := by
    intro r z
    have := ((hasDerivAt_id z).mul_const (E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r))).const_add
      (A * Real.exp (k * r) + Bc * Real.exp ((-1) * r))
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro b; simp only [hl, id] <;> ring
  have hdzz : ∀ r z, HasDerivAt (fun (_ : ℝ) => E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r))
      0 z := fun r z => hasDerivAt_const (x := z) (_ : ℝ)
  have hdrz : ∀ r z, HasDerivAt (fun b => lr r b)
      (E * ((-1) * Real.exp ((-1) * r)) - F * ((-ℓ) * Real.exp ((-ℓ) * r))) z := by
    intro r z
    have := ((hasDerivAt_id z).mul_const
      (E * ((-1) * Real.exp ((-1) * r)) - F * ((-ℓ) * Real.exp ((-ℓ) * r)))).const_add
      (A * (k * Real.exp (k * r)) + Bc * ((-1) * Real.exp ((-1) * r)))
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro b; simp only [hlr, id] <;> ring
  -- values of the within-derivatives
  have p1 : ∀ r z, 0 ≤ r → pd2₁ l (Ici 0) r z = lr r z := fun r z hr =>
    derivWithin_Ici_of_hasDerivAt (hdr z) hr
  have p2 : ∀ r z, 0 ≤ z → pd2₂ l (Ici 0) r z = E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r) :=
    fun r z hz => derivWithin_Ici_of_hasDerivAt (f' := fun _ => _) (hdz r) hz
  have p11 : ∀ r z, 0 ≤ r → pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z = lrr r z := by
    intro r z hr
    show derivWithin (fun a => pd2₁ l (Ici 0) a z) (Ici 0) r = _
    have hc : derivWithin (fun a => pd2₁ l (Ici 0) a z) (Ici 0) r =
        derivWithin (fun a => lr a z) (Ici 0) r :=
      derivWithin_congr (fun a ha => p1 a z ha) (p1 r z hr)
    rw [hc]
    exact derivWithin_Ici_of_hasDerivAt (hdrr z) hr
  have p22 : ∀ r z, 0 ≤ z → pd2₂ (pd2₂ l (Ici 0)) (Ici 0) r z = 0 := by
    intro r z hz
    show derivWithin (fun b => pd2₂ l (Ici 0) r b) (Ici 0) z = _
    have hc : derivWithin (fun b => pd2₂ l (Ici 0) r b) (Ici 0) z =
        derivWithin (fun (_ : ℝ) => E * Real.exp ((-1) * r) - F * Real.exp ((-ℓ) * r)) (Ici 0) z :=
      derivWithin_congr (fun b hb => p2 r b hb) (p2 r z hz)
    rw [hc]
    exact derivWithin_Ici_of_hasDerivAt (f' := fun _ => 0) (hdzz r) hz
  have p12 : ∀ r z, 0 ≤ r → 0 ≤ z → pd2₂ (pd2₁ l (Ici 0)) (Ici 0) r z =
      E * ((-1) * Real.exp ((-1) * r)) - F * ((-ℓ) * Real.exp ((-ℓ) * r)) := by
    intro r z hr hz
    show derivWithin (fun b => pd2₁ l (Ici 0) r b) (Ici 0) z = _
    have hc : derivWithin (fun b => pd2₁ l (Ici 0) r b) (Ici 0) z =
        derivWithin (fun b => lr r b) (Ici 0) z :=
      derivWithin_congr (fun b _ => p1 r b hr) (p1 r z hr)
    rw [hc]
    exact derivWithin_Ici_of_hasDerivAt (f' := fun _ => _) (hdrz r) hz
  refine ⟨?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    simp only [hl]
    fun_prop
  · intro r z hr hz
    rw [p11 r z hr.le, p1 r z hr.le, p22 r z hz.le, p2 r z hz.le, p12 r z hr.le hz.le]
    simp only [hl, hlr, hlrr]
    have e1 : Real.exp ((-1) * r) = Real.exp (-r) := by ring_nf
    rw [e1]
    subst hE
    rw [← hkk]
    linear_combination (Real.exp (k * r)) * hk + (z * Real.exp ((-ℓ) * r)) * hℓ
  · intro z hz
    rw [p1 0 z le_rfl]
    simp only [hlr, mul_zero, Real.exp_zero, mul_one]
    linear_combination hN + z * hF


end BenchmarkTracking.Verification

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ) (hρZ : M.muZ < ρ) (hZ : M.kappa2 < M.muZ) :
    IsClassicalSol38 M ρ (fun r z =>
      M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
        M.C2 ρ * M.beta * Real.exp (-r) +
        z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r)))) := by
  have hα := alpha_pos M hM
  obtain ⟨hq, hℓ0, -⟩ := ell_props M hα hZ ρ hρZ
  have hβ : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  have hp1 : M.p < 1 := hM.2.2.2.2.2.2.2.2.1
  have hp0 : M.p ≠ 0 := hM.2.2.2.2.2.2.2.2.2
  have h1p : 0 < 1 - M.p := by linarith
  have hD : 0 < 2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p := by
    rw [div_lt_iff₀ (by positivity)] at hρp; linarith
  have hfun : (fun r z =>
      M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
        M.C2 ρ * M.beta * Real.exp (-r) +
        z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r)))) =
      (fun r z => (M.C1 ρ * M.beta ^ (-M.p / (1 - M.p))) * Real.exp ((M.p / (1 - M.p)) * r) +
        (M.C2 ρ * M.beta) * Real.exp ((-1) * r) +
        z * (M.beta * Real.exp ((-1) * r) - (M.beta / M.ell ρ) * Real.exp ((-M.ell ρ) * r))) := by
    funext r z; ring_nf
  rw [hfun]
  have hrp : M.beta ^ (-1 / (1 - M.p)) * M.beta = M.beta ^ (-M.p / (1 - M.p)) := by
    conv_lhs => rw [show M.beta ^ (-1 / (1 - M.p)) * M.beta =
      M.beta ^ (-1 / (1 - M.p)) * M.beta ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hβ]
    congr 1
    field_simp
    ring
  refine explicit_sol38_generic M ρ _ _ _ _ _ _ ?hk rfl rfl ?hl ?hN ?hF
  case hk =>
    unfold Params.C1
    have h1p' := h1p.ne'
    generalize hDd : 2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p = D at hD ⊢
    have hD' := hD.ne'
    field_simp
    rw [← hDd]
    ring
  case hl =>
    simp only [div_eq_mul_inv]
    linear_combination (-(M.beta) * (M.ell ρ)⁻¹) * hq
  case hN =>
    unfold Params.C1 Params.C2
    rw [← hrp]
    have h1p' := h1p.ne'
    generalize hDd : 2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p = D at hD ⊢
    have hD' := hD.ne'
    field_simp
    ring
  case hF =>
    field_simp
    ring
