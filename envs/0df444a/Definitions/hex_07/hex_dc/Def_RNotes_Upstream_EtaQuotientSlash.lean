-- Prove2me | Definitions.hex_07.hex_dc.Def_RNotes_Upstream_EtaQuotientSlash
-- name    : RNotes_Upstream_EtaQuotientSlash
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:43.357583+00:00
-- url     : https://prove2.me/theorems/07dc8413-821e-55c1-9c6c-6fb5097367e4
-- title:
--   Lost Notebook formalization support module Upstream.EtaQuotientSlash
-- statement:
--   Support module `RNotes.Upstream.EtaQuotientSlash` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.EtaQuotientSlash of the rnote repository at 10f18208.

import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.SlashActions
import Definitions.hex_8f.hex_61.Def_RNotes_Upstream_EtaSL2Transform
import Definitions.hex_b0.hex_d1.Def_RNotes_Upstream_NewmanPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Newman's criterion: slash invariance of eta quotients on Γ₀(N)

Let `N > 0` and `r : ℕ → ℤ`, and put `F(z) = ∏_{δ ∣ N} η(δ z)^{r_δ}`. Suppose
`∑ r_δ = 2k` with `k` even, `∑ δ r_δ ≡ 0` and `∑ (N/δ) r_δ ≡ 0 (mod 24)`, and `∏ δ^{r_δ}` is the
square of a rational. Then `F(γ z) = (c z + d)^k F(z)` for every `γ = (a b; c d) ∈ Γ₀(N)`
(`etaProd_smul`), so `F` is invariant under the weight-`k` slash action of `Γ₀(N)`
(`etaProd_slash_invariant`). This is the theorem of Newman and Gordon–Hughes (Ono,
*The web of modularity*, Thm. 1.64) in the case of trivial character.

For `c > 0` each factor transforms by the law for `η` applied to `(a, δ b; c/δ, d)`; the square
roots combine to `(-i (c z + d))^k`, and the phases combine to `exp(π i X / 12)` with
`X + 6k ≡ 0 (mod 24)` by `NewmanPhase.phase_congr`. For `c = 0` only the translation `z ↦ z + n`
remains, and `c < 0` reduces to `c > 0` through `-γ` because `k` is even.
-/

set_option autoImplicit false

/- The eta law was checked with this elaboration option; the matrix computations below use it
too. -/
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open Complex ModularGroup RNotes.Upstream RNotes.Upstream.DedekindSum

open UpperHalfPlane hiding I

open scoped ModularForm MatrixGroups Real

namespace RNotes.Upstream.EtaQuotientSlash

/-- The point `δ z` of the upper half-plane. -/
def scaleH (δ : ℕ) (hδ : 0 < δ) (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ((δ : ℂ) * z) (by
    have h : (0 : ℝ) < δ := by exact_mod_cast hδ
    simpa [Complex.mul_im] using mul_pos h z.im_pos)

lemma coe_scaleH (δ : ℕ) (hδ : 0 < δ) (z : ℍ) : ((scaleH δ hδ z : ℍ) : ℂ) = (δ : ℂ) * z :=
  rfl

/-- For `γ = (a b; c d)` and `c = δ C`, the matrix `(a, δ b; C, d)` satisfies
`δ (γ z) = (a, δ b; C, d) (δ z)`. -/
lemma companion (γ : SL(2, ℤ)) (δ C : ℕ) (hδ : 0 < δ) (hC : (δ : ℤ) * C = γ 1 0) :
    ∃ γ' : SL(2, ℤ), (γ' 0 0 : ℤ) = γ 0 0 ∧ (γ' 1 1 : ℤ) = γ 1 1 ∧ (γ' 1 0 : ℤ) = C ∧
      ∀ τ : ℍ, (δ : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ' • scaleH δ hδ τ : ℍ) : ℂ) := by
  have hdet := EtaSL2.det_eq γ
  refine ⟨⟨!![γ 0 0, δ * γ 0 1; C, γ 1 1], ?_⟩, rfl, rfl, rfl, fun τ => ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hdet - γ 0 1 * hC
  · rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_scaleH]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast]
    have hden : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) τ
    have hC' : ((γ 1 0 : ℤ) : ℂ) = (δ : ℂ) * (C : ℂ) := by rw [← hC]; push_cast; ring
    have hden' : (C : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h : (C : ℂ) * ((δ : ℂ) * (τ : ℂ)) + ((γ 1 1 : ℤ) : ℂ) =
          ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by rw [hC']; ring
      rw [h]
      exact hden
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden hden']
    linear_combination (-(δ : ℂ) * (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 0 1 : ℤ) : ℂ)) * (τ : ℂ)) * hC'

/-- The eta law for `z ↦ η(δ z)` under `γ = (a b; c d)` with `c = δ C`, `C > 0`. -/
lemma eta_scaled_smul (γ : SL(2, ℤ)) (δ C : ℕ) (hδ : 0 < δ) (hCpos : 0 < C)
    (hC : (δ : ℤ) * C = γ 1 0) (z : ℍ) :
    η ((δ : ℂ) * ((γ • z : ℍ) : ℂ)) =
      cexp (π * I / 12 *
          ((((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (C : ℚ) - 12 * dedekindSum (γ 1 1) C : ℚ) : ℂ)) *
        Complex.sqrt (-I * ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ))) * η ((δ : ℂ) * z) := by
  obtain ⟨γ', h00, h11, h10, hact⟩ := companion γ δ C hδ hC
  have hphi : EtaSL2.phi γ' =
      ((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (C : ℚ) - 12 * dedekindSum (γ 1 1) C := by
    unfold EtaSL2.phi
    rw [h00, h11, h10, Int.toNat_natCast]
  have hS : Complex.sqrt (-I * (((C : ℕ) : ℤ) * ((δ : ℂ) * (z : ℂ)) + ((γ 1 1 : ℤ) : ℂ))) =
      Complex.sqrt (-I * (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ))) := by
    rw [← hC]; push_cast; ring_nf
  rw [hact z, EtaSL2.law γ' (by rw [h10]; exact_mod_cast hCpos) (scaleH δ hδ z), coe_scaleH,
    hphi, h11, h10, hS]

/-- `∏ exp(π i φ_δ / 12)^{r_δ} = exp(π i (∑ r_δ φ_δ) / 12)`. -/
lemma prod_cexp_zpow (s : Finset ℕ) (r : ℕ → ℤ) (φ : ℕ → ℚ) :
    ∏ δ ∈ s, cexp (π * I / 12 * (φ δ : ℂ)) ^ r δ =
      cexp (π * I / 12 * ((∑ δ ∈ s, (r δ : ℚ) * φ δ : ℚ) : ℂ)) := by
  rw [Finset.prod_congr rfl fun δ _ => (Complex.exp_int_mul _ (r δ)).symm, ← Complex.exp_sum,
    Rat.cast_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Rat.cast_mul, Rat.cast_intCast]
  ring

/-- **Newman's criterion**, pointwise form: `F(γ z) = (c z + d)^k F(z)` on `Γ₀(N)`. -/
theorem etaProd_smul (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (hN : 0 < N)
    (hw : ∑ δ ∈ N.divisors, r δ = k * 2) (heven : Even k)
    (hI : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : ∃ s : ℚ, ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ) = s ^ 2)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    ∏ δ ∈ N.divisors, η ((δ : ℂ) * ((γ • z : ℍ) : ℂ)) ^ (r δ) =
      ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ k * ∏ δ ∈ N.divisors, η ((δ : ℂ) * z) ^ (r δ) := by
  wlog hc : 0 ≤ (γ 1 0 : ℤ) generalizing γ
  · have h10 : ((-γ : SL(2, ℤ)) 1 0 : ℤ) = -(γ 1 0) := by simp
    have h11 : ((-γ : SL(2, ℤ)) 1 1 : ℤ) = -(γ 1 1) := by simp
    have hneg : -γ ∈ CongruenceSubgroup.Gamma0 N := by
      rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
      rw [h10]
      push_cast
      rw [hγ, neg_zero]
    have h := this (-γ) hneg (by rw [h10]; linarith)
    rw [ModularGroup.SL_neg_smul, h10, h11] at h
    rw [h]
    congr 1
    push_cast
    rw [show -((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + -((γ 1 1 : ℤ) : ℂ) =
      -(((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) by ring, heven.neg_zpow]
  rcases hc.eq_or_lt with h0c | hpos
  · -- `c = 0`: a translation
    obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero h0c.symm
    have hd : (γ 1 1 : ℤ) = 1 ∨ (γ 1 1 : ℤ) = -1 := by
      have hdet := EtaSL2.det_eq γ
      rw [← h0c, mul_zero, sub_zero, mul_comm] at hdet
      exact Int.eq_one_or_neg_one_of_mul_eq_one hdet
    have hfac : (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k = 1 := by
      rw [← h0c]
      rcases hd with h | h <;> rw [h] <;> simp [heven.neg_one_zpow]
    rw [hfac, one_mul, hn z, modular_T_zpow_smul, coe_vadd]
    have hfac' : ∀ δ ∈ N.divisors, η ((δ : ℂ) * (((n : ℝ) : ℂ) + (z : ℂ))) ^ r δ =
        cexp (π * I * ((δ * n : ℤ) : ℂ) / 12) ^ r δ * η ((δ : ℂ) * z) ^ r δ := fun δ _ => by
      rw [show (δ : ℂ) * (((n : ℝ) : ℂ) + (z : ℂ)) = (δ : ℂ) * z + ((δ * n : ℤ) : ℂ) by
        push_cast; ring, EtaSL2.eta_add_int, mul_zpow]
    rw [Finset.prod_congr rfl hfac', Finset.prod_mul_distrib]
    suffices h1 : ∏ δ ∈ N.divisors, cexp (π * I * ((δ * n : ℤ) : ℂ) / 12) ^ r δ = 1 by
      rw [h1, one_mul]
    obtain ⟨v, hv⟩ := hI
    rw [Finset.prod_congr rfl fun δ _ => (Complex.exp_int_mul _ (r δ)).symm, ← Complex.exp_sum]
    have hvC : ((∑ δ ∈ N.divisors, (δ : ℤ) * r δ : ℤ) : ℂ) = ((24 * v : ℤ) : ℂ) := by rw [hv]
    have hsum : ∑ δ ∈ N.divisors, ((r δ : ℤ) : ℂ) * (π * I * ((δ * n : ℤ) : ℂ) / 12) =
        ((n * v : ℤ) : ℂ) * (2 * π * I) := by
      have h2 : ∑ δ ∈ N.divisors, ((r δ : ℤ) : ℂ) * (π * I * ((δ * n : ℤ) : ℂ) / 12) =
          (π * I * (n : ℂ) / 12) * ((∑ δ ∈ N.divisors, (δ : ℤ) * r δ : ℤ) : ℂ) := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        push_cast
        ring
      rw [h2, hvC]
      push_cast
      ring
    rw [hsum, Complex.exp_int_mul_two_pi_mul_I]
  · -- `c > 0`
    set cN : ℕ := (γ 1 0 : ℤ).toNat with hcN_def
    have hcN : ((cN : ℕ) : ℤ) = γ 1 0 := Int.toNat_of_nonneg hc
    have hcpos : 0 < cN := by omega
    have hNc : N ∣ cN := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
      rw [← hcN] at h
      exact_mod_cast h
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = Complex.sqrt (-I * ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ))) :=
      ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℚ, φ = fun δ =>
        ((γ 0 0 + γ 1 1 : ℤ) : ℚ) / ((cN / δ : ℕ) : ℚ) - 12 * dedekindSum (γ 1 1) (cN / δ) :=
      ⟨_, rfl⟩
    have hden : ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    have hSne : S ≠ 0 := by
      intro h0S
      have h2 := EtaSL2.sqrt_sq (-I * ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)))
      rw [← hS, h0S] at h2
      exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) hden (by rw [← h2]; norm_num)
    have hfac : ∀ δ ∈ N.divisors, η ((δ : ℂ) * ((γ • z : ℍ) : ℂ)) ^ r δ =
        cexp (π * I / 12 * (φ δ : ℂ)) ^ r δ * S ^ r δ * η ((δ : ℂ) * z) ^ r δ := fun δ hδ => by
      have hδpos := Nat.pos_of_mem_divisors hδ
      have hδc : δ ∣ cN := (Nat.dvd_of_mem_divisors hδ).trans hNc
      have hCpos : 0 < cN / δ := Nat.div_pos (Nat.le_of_dvd hcpos hδc) hδpos
      have hC : (δ : ℤ) * ((cN / δ : ℕ) : ℤ) = γ 1 0 := by
        rw [← hcN]
        exact_mod_cast Nat.mul_div_cancel' hδc
      rw [eta_scaled_smul γ δ (cN / δ) hδpos hCpos hC z, mul_zpow, mul_zpow, hφ, ← hS]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_cexp_zpow, NewmanPhase.prod_zpow_eq S hSne, hw]
    suffices hE : cexp (π * I / 12 * ((∑ δ ∈ N.divisors, (r δ : ℚ) * φ δ : ℚ) : ℂ)) *
        S ^ (k * 2) = (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k by
      rw [hE]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * ((cN : ℕ) : ℤ) = 1 := by
      rw [hcN]; exact EtaSL2.det_eq γ
    obtain ⟨t, ht⟩ := NewmanPhase.phase_congr N r k cN (γ 0 0) (γ 0 1) (γ 1 1) hN hcpos hNc hdet
      hw heven hI h0 hsq
    have ht' : ∑ δ ∈ N.divisors, (r δ : ℚ) * φ δ + 6 * k = 24 * t := by
      rw [hφ]; exact ht
    generalize ∑ δ ∈ N.divisors, (r δ : ℚ) * φ δ = Q at ht' ⊢
    have hQ : ((Q : ℚ) : ℂ) = 24 * (t : ℂ) - 6 * (k : ℂ) := by
      have h := congrArg (fun x : ℚ => (x : ℂ)) ht'
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast] at h
      linear_combination h
    have hS2 : S ^ (k * 2) =
        (-I) ^ k * (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k := by
      rw [hS, mul_comm k 2, zpow_mul, zpow_ofNat, EtaSL2.sqrt_sq, mul_zpow]
    rw [hS2, hQ, ← mul_assoc]
    suffices h1 : cexp (π * I / 12 * (24 * (t : ℂ) - 6 * (k : ℂ))) * (-I) ^ k = 1 by
      rw [h1, one_mul]
    obtain ⟨j, rfl⟩ := heven
    have harg : π * I / 12 * (24 * (t : ℂ) - 6 * ((j + j : ℤ) : ℂ)) =
        (t : ℂ) * (2 * π * I) + ((-j : ℤ) : ℂ) * (π * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_int_mul,
      Complex.exp_pi_mul_I, ← two_mul, zpow_mul, zpow_ofNat, neg_sq, I_sq, zpow_neg]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))

/-- **Newman's criterion**: the eta quotient `∏_{δ ∣ N} η(δ z)^{r_δ}` is invariant under the
weight-`k` slash action of `Γ₀(N)`. -/
theorem etaProd_slash_invariant (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (hN : 0 < N)
    (hw : ∑ δ ∈ N.divisors, r δ = k * 2) (heven : Even k)
    (hI : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h0 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hsq : ∃ s : ℚ, ∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ) = s ^ 2) :
    ∀ γ ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)),
      ((fun τ : ℍ => ∏ δ ∈ N.divisors, η ((δ : ℂ) * (τ : ℂ)) ^ (r δ)) ∣[k] γ) =
        fun τ : ℍ => ∏ δ ∈ N.divisors, η ((δ : ℂ) * (τ : ℂ)) ^ (r δ) := by
  intro γ hγ
  rcases hγ with ⟨g, hg, rfl⟩
  funext τ
  exact (ModularForm.slash_action_eq'_iff k _ g τ).mpr
    (etaProd_smul N r k hN hw heven hI h0 hsq g hg τ)

end RNotes.Upstream.EtaQuotientSlash


