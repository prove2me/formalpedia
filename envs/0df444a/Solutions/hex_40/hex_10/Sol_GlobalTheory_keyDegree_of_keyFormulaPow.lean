-- Prove2me | solution 1 for GlobalTheory.keyDegree_of_keyFormulaPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:01:47.190468+00:00
-- url     : https://prove2.me/submissions/7c9b803a-31d0-4107-ac97-c56ef17ecfe7

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Theorems.hex_6c.hex_16.Thm_GlobalTheory_KeyPow_sum_log_norm_eq_finsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution (h : KeyFormulaPow) : KeyDegreeSt := by
  obtain ⟨N, hN, κ, hH, hF, hU, -, hA⟩ := h
  intro K _ _ x oa od nth nη hloc harch
  have hn : 1 ≤ N x.P.g := hN _
  have hn' : (N x.P.g : ℝ) ≠ 0 := by exact_mod_cast (by omega : N x.P.g ≠ 0)
  have hval : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭.valuation K (κ K x : K) =
      WithZero.exp (-(N x.P.g * (8 * oa 𝔭 - 4 * od 𝔭))) := fun 𝔭 => by
    obtain ⟨a, M, ⟨R, _, _, _, _, _, y, th', hth', v', hv', hR, ha, hM, hPB⟩, hoa, hod⟩ := hloc 𝔭
    obtain ⟨u, hu, -⟩ := hU R K y _ hPB
    have e := hH K x.P x.g_pos x.rig x.rig_gen x.th x.th_ne x.v x.basis th' hth' v' hv' a M ha hM
    have hu1 : 𝔭.valuation K (algebraMap R K u) = 1 := by
      refine eq_one_of_one_le_mul_left (hR (u : R)) (hR (u⁻¹ : Rˣ)) ?_
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have e' := congrArg (𝔭.valuation K) e
    rw [hu, map_mul, map_mul, map_pow, map_pow, hu1, hoa, hod, _root_.mul_one, ← WithZero.exp_nsmul,
      ← WithZero.exp_nsmul] at e'
    have h0 : 𝔭.valuation K (κ K x : K) ≠ 0 := by simp
    change _ = _ * 𝔭.valuation K (κ K x : K) at e'
    rw [← WithZero.exp_log h0, ← WithZero.exp_add, WithZero.exp_inj] at e'
    rw [← WithZero.exp_log h0, WithZero.exp_inj]
    simp only [nsmul_eq_mul] at e'
    push_cast at e'
    linarith
  have hσ : ∀ σ : K →+* ℂ, (0 < nth σ ∧ 0 < nη σ) ∧ Real.log ‖σ (κ K x : K)‖ +
      N x.P.g * (4 * Real.log (nth σ) + 2 * Real.log (nη σ)) = N x.P.g * (2 * x.P.g * Real.log (2 * Real.pi)) := fun σ => by
    obtain ⟨x', hPB, u, Hm, W, χ, θ, Fd, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := harch σ
    have e := hA x' u Hm W χ θ Fd _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hg : x'.P.g = x.P.g := by obtain ⟨-, -, -, hg, -⟩ := hPB; exact hg
    rw [hF K ℂ σ x x' hPB, hg] at e
    have p₁ : 0 ≤ nth σ := h₆ ▸ div_nonneg (integral_nonneg fun z => by positivity) ENNReal.toReal_nonneg
    have p₂ : 0 ≤ nη σ := h₇ ▸ by positivity
    have hne : ‖σ (κ K x : K)‖ * nth σ ^ (4 * N x.P.g) * nη σ ^ (2 * N x.P.g) ≠ 0 := by
      rw [e]; have := Real.pi_pos; positivity
    have q₀ := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have q₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have q₂ := right_ne_zero_of_mul hne
    refine ⟨⟨p₁.lt_of_ne' fun h0 => q₁ (by rw [h0]; exact zero_pow (by omega)),
      p₂.lt_of_ne' fun h0 => q₂ (by rw [h0]; exact zero_pow (by omega))⟩, ?_⟩
    have e' := congrArg Real.log e
    rw [Real.log_mul (mul_ne_zero q₀ q₁) q₂, Real.log_mul q₀ q₁, Real.log_pow, Real.log_pow, Real.log_pow] at e'
    push_cast at e'
    linarith
  obtain ⟨hs, hp⟩ := KeyPow.sum_log_norm_eq_finsum (κ K x).ne_zero _ hval
  have hs' : (Function.support fun 𝔭 => 8 * oa 𝔭 - 4 * od 𝔭).Finite :=
    hs.subset fun 𝔭 h => mul_ne_zero (by omega) h
  refine ⟨fun σ => (hσ σ).1, hs', mul_left_cancel₀ hn' ?_⟩
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (K →+* ℂ))) rfl fun σ _ => (hσ σ).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul, hp] at hsum
  rw [mul_add, mul_finsum]
  simp only [Int.cast_mul (N x.P.g : ℤ), Int.cast_natCast, _root_.mul_assoc] at hsum ⊢
  linarith
end GlobalTheory
