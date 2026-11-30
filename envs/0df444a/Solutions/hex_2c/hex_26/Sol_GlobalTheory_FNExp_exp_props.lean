-- Prove2me | solution 1 for GlobalTheory.FNExp.exp_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:24:20.923151+00:00
-- url     : https://prove2.me/submissions/139a7c3c-63a9-47b6-a5a1-36cc53b5104a

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasCommonExponentDenominatorRingOperationsStatement
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveBasicPropertiesStatement
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConvergesStatement
import Definitions.hex_36.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveMulStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement
import Definitions.hex_87.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneEqZeroOfVanishAboveImStatement
import Definitions.hex_c9.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityProperties
import Theorems.hex_da.hex_39.Thm_GlobalTheory_FNExp_up_add
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_FNExp_up_sub
import Theorems.hex_9f.hex_f4.Thm_GlobalTheory_FNExp_up_mul
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_FNExp_up_inv
import Theorems.hex_9a.hex_e6.Thm_GlobalTheory_T_den_inv_and_hs_inv_of_hs
import Theorems.hex_9f.hex_4f.Thm_GlobalTheory_T_hahnSeries_eq_of_qExpansionSumAbove_eventually_eq
import Theorems.hex_e0.hex_b0.Thm_GlobalTheory_T_hasCommonExponentDenominator_ring_operations
import Theorems.hex_37.hex_41.Thm_GlobalTheory_T_hasQExpansionSumAbove_basic_properties
import Theorems.hex_41.hex_68.Thm_GlobalTheory_T_hasQExpansionSumAbove_mul
import Theorems.hex_11.hex_f2.Thm_GlobalTheory_T_upperHalfPlane_eq_zero_of_vanish_above_im


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNExp
namespace GlobalTheory.FNExp
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ), (∀ (f f' : ℍ → ℂ) (h h' : HahnSeries ℚ Ω), IsExp ε f h → IsExp ε f' h' → IsExp ε (f + f') (h + h') ∧ IsExp ε (f - f') (h - h') ∧ IsExp ε (f * f') (h * h')) ∧ (∀ (f : ℍ → ℂ) (h h' : HahnSeries ℚ Ω), IsExp ε f h → IsExp ε f h' → h = h') ∧ (∀ c : Ω, IsExp ε (fun _ => ε c) (HahnSeries.C c)) ∧ (∀ f : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → IsExp ε f (0 : HahnSeries ℚ Ω) → f = 0) ∧ ∀ (f : ℍ → ℂ) (h : HahnSeries ℚ Ω), h ≠ 0 → IsExp ε f h → IsExp ε f⁻¹ h⁻¹ := by
  intro Ω _ ε
  obtain ⟨hden, hsing⟩ := GlobalTheory.T.hasCommonExponentDenominator_ring_operations Ω
  obtain ⟨hmono, hadd, hmon, hcongr⟩ := GlobalTheory.T.hasQExpansionSumAbove_basic_properties Ω ε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro f f' h h' ⟨hd, C, hC⟩ ⟨hd', C', hC'⟩
    obtain ⟨d1, d2, d3⟩ := hden h h' hd hd'
    have e1 : HS ε (max C C') (up f) h := hmono _ _ _ _ (le_max_left _ _) hC
    have e2 : HS ε (max C C') (up f') h' := hmono _ _ _ _ (le_max_right _ _) hC'
    obtain ⟨s1, s2⟩ := hadd _ _ _ _ _ e1 e2
    refine ⟨⟨d1, max C C', ?_⟩, ⟨d2, max C C', ?_⟩, ⟨d3, max C C', ?_⟩⟩
    · rw [up_add]; exact s1
    · rw [up_sub]; exact s2
    · rw [up_mul]; exact GlobalTheory.T.hasQExpansionSumAbove_mul Ω ε _ _ _ _ _ e1 e2
  · rintro f h h' ⟨hd, C, hC⟩ ⟨hd', C', hC'⟩
    exact GlobalTheory.T.hahnSeries_eq_of_qExpansionSumAbove_eventually_eq Ω ε C C' 0 (up f) (up f) h h' hd hd' hC hC' (fun _ _ => rfl)
  · intro c
    have hC : HahnSeries.C c = (HahnSeries.single (0 : ℚ) c : HahnSeries ℚ Ω) := HahnSeries.C_apply c
    rw [hC]
    refine ⟨hsing 0 c, 0, ?_⟩
    refine hcongr 0 _ _ _ ?_ (hmon 0 0 c)
    intro z _
    simp [up]
  · rintro f hf ⟨_, C, hC⟩
    apply GlobalTheory.T.upperHalfPlane_eq_zero_of_vanish_above_im f C hf
    intro τ hτ
    have hz := hC (τ : ℂ) (by simpa using hτ)
    have h0 : (fun r : ℚ => ε ((0 : HahnSeries ℚ Ω).coeff r) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (τ : ℂ))) = fun _ => 0 := by
      funext r; simp
    rw [h0] at hz
    have := hz.unique hasSum_zero
    simpa [up, UpperHalfPlane.ofComplex_apply] using this
  · rintro f h hne ⟨hd, C, hC⟩
    obtain ⟨d, C', hC'⟩ := GlobalTheory.T.den_inv_and_hs_inv_of_hs Ω ε C (up f) h hd hne hC
    exact ⟨d, C', by rw [up_inv]; exact hC'⟩
end GlobalTheory.FNExp
