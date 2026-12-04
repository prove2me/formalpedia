-- Prove2me | solution 1 for UpperTheory.moderateGrowth_totallyRealModel_of_moderateGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:57.307921+00:00
-- url     : https://prove2.me/submissions/3f571150-08e2-4160-87e0-25c1c48bb44f

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_e7.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightGeArchOpNorm
import Definitions.hex_d3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetInterTranslateFinite
import Definitions.hex_f8.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_39.hex_40.Thm_UpperTheory_adelicHeight_ge_archOpNorm
import Theorems.hex_8a.hex_78.Thm_UpperTheory_siegelSet_height_bound
import Theorems.hex_48.hex_c1.Thm_UpperTheory_siegelSet_inter_translate_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
private theorem one_le_ht {E : Type} [Field E] [NumberField E] {a : ℕ} (y : GL (Fin a) (TR.Rinf E)) :
    1 ≤ TR.height y := by
  unfold TR.height
  have h1 := norm_nonneg (TR.toL y.val)
  have h2 := norm_nonneg (TR.toL (y⁻¹).val)
  linarith
private theorem unif {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ} (φ : TR.Sm E a)
    (hU : IsOpen {k | TR.finRep E a k φ = φ})
    (hg : ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖φ.1 (g * TR.infGL E a y)‖ ≤ C * TR.height y ^ N)
    {Ω : Set (AdelicGLn.FiniteAdelicGL E a)} (hΩ : IsCompact Ω) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ l ∈ Ω, ∀ y, ‖φ.1 (finGL E a l * TR.infGL E a y)‖ ≤ C * TR.height y ^ N := by
  refine hΩ.induction_on (p := fun S => ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ l ∈ S, ∀ y,
    ‖φ.1 (finGL E a l * TR.infGL E a y)‖ ≤ C * TR.height y ^ N) ⟨0, 0, le_rfl, fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro S T hST ⟨C, N, h0, h⟩
    exact ⟨C, N, h0, fun l hl => h l (hST hl)⟩
  · rintro S T ⟨C, N, h0, h⟩ ⟨D, M, h1, h'⟩
    refine ⟨max C D, max N M, le_max_of_le_left h0, fun l hl y => ?_⟩
    have hy := one_le_ht y
    rcases hl with hl | hl
    · exact (h l hl y).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hy (le_max_left _ _))
        (pow_nonneg (zero_le_one.trans hy) _) (le_max_of_le_left h0))
    · exact (h' l hl y).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hy (le_max_right _ _))
        (pow_nonneg (zero_le_one.trans hy) _) (le_max_of_le_left h0))
  · intro k _
    obtain ⟨C, N, h⟩ := hg (finGL E a k)
    have ho : IsOpen ((fun l : AdelicGLn.FiniteAdelicGL E a => k⁻¹ * l) ⁻¹' {k | TR.finRep E a k φ = φ}) :=
      hU.preimage (continuous_const.mul continuous_id)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ?_), |C|, N, abs_nonneg C, fun l hl y => ?_⟩
    · change TR.finRep E a (k⁻¹ * k) φ = φ
      rw [inv_mul_cancel, map_one]
      rfl
    · have e : φ.1 (finGL E a k * TR.infGL E a y * finGL E a (k⁻¹ * l)) = φ.1 (finGL E a k * TR.infGL E a y) :=
        congrFun (congrArg Subtype.val hl) _
      rw [mul_assoc, TR.infGL_comm, ← mul_assoc, ← map_mul, mul_inv_cancel_left] at e
      rw [e]
      exact (h y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (zero_le_one.trans (one_le_ht y)) _))
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
namespace UpperTheory
theorem _root_.solution :
    UpperTheory.V.Fb.GrowthTo := by
  intro E _ _ _ a φ hl hU hg
  obtain ⟨ω, hω, hB, t, ht, hred⟩ := Reduction.exists_siegelSet (K := E) a
  obtain ⟨Ω, hΩ, hfin⟩ := UpperTheory.siegelSet_inter_translate_finite E a ω hω t
  obtain ⟨D, M, hD⟩ := UpperTheory.siegelSet_height_bound E a ω hω hB t ht
  obtain ⟨C, N, h0, hC⟩ := unif φ hU hg hΩ
  refine ⟨C * (3 * D) ^ N, M * N, fun g => ?_⟩
  obtain ⟨γ, hγ⟩ := hred g
  have h1 := hC _ (hfin _ hγ) (GeneralLinearGroup.map (TR.pInf E) (AdelicGLn.diagonal E a γ * g))
  have h2 := UpperTheory.adelicHeight_ge_archOpNorm E a (AdelicGLn.diagonal E a γ * g)
  have h3 := hD g γ hγ
  have e : finGL E a (finPart (AdelicGLn.diagonal E a γ * g)) *
      TR.infGL E a (GeneralLinearGroup.map (TR.pInf E) (AdelicGLn.diagonal E a γ * g)) = ratGL E a γ * g :=
    (TR.infGL_comm _ _).symm.trans (TR.infGL_mul_finGL (AdelicGLn.diagonal E a γ * g))
  rw [e, hl] at h1
  refine h1.trans ?_
  rw [mul_assoc C, pow_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_ht _)) ?_ N) h0
  rw [mul_assoc]
  linarith
end UpperTheory
