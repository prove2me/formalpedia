-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.deg_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:23.018689+00:00
-- url     : https://prove2.me/submissions/3221d10e-ce82-4fcb-b155-429dbe3839f6

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
theorem _root_.solution (h : KeyDegreeSt) (x : KeyIn K) (oa od : HeightOneSpectrum (𝓞 K) → ℤ) (nth nη : (K →+* ℂ) → ℝ)
    (h₁ : ∀ 𝔭, ∃ a M, KeyPow.IsLocalModel x 𝔭 a M ∧
      𝔭.valuation K a = WithZero.exp (-oa 𝔭) ∧ 𝔭.valuation K M.det = WithZero.exp (-od 𝔭))
    (h₂ : ∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ KeyPow.IsArchNorm x' (nth σ) (nη σ))
    (ha : (Function.support oa).Finite) (hd : (Function.support od).Finite) :
    IsDegDe x ((1 / 2) * ((∑ᶠ 𝔭, (od 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) -
      (1 / 2) * ∑ σ, Real.log (nη σ)) / Module.finrank ℚ K) + x.P.g / 4 * Real.log (2 * Real.pi)) := by
  obtain ⟨hpos, -, e⟩ := h K x oa od nth nη h₁ h₂
  refine ⟨oa, nth, fun 𝔭 => ?_, ha, fun σ => ⟨(hpos σ).1, ?_⟩, ?_⟩
  · obtain ⟨a, M, p, q, -⟩ := h₁ 𝔭; exact ⟨a, M, p, q⟩
  · obtain ⟨x', p, q⟩ := h₂ σ; exact ⟨x', _, p, q⟩
  have hf : ∀ (c : HeightOneSpectrum (𝓞 K) → ℤ) (r : ℝ), (Function.support c).Finite →
      (Function.support fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
        r * ((c 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal))).Finite :=
    fun c r hc => hc.subset fun 𝔭 h𝔭 h0 => h𝔭 (by simp [h0])
  have e2 : ∑ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), ((8 * oa 𝔭 - 4 * od 𝔭 : ℤ) : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) =
      8 * ∑ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), (oa 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) -
        4 * ∑ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), (od 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) := by
    rw [mul_finsum, mul_finsum, ← finsum_sub_distrib (hf oa 8 ha) (hf od 4 hd)]
    exact finsum_congr fun 𝔭 => by push_cast; ring
  rw [e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp
  linarith
end GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
