-- Prove2me | solution 1 for GlobalTheory.CountBox.count_ideal_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:33.281384+00:00
-- url     : https://prove2.me/submissions/d0c8cd46-889a-4ff4-aff0-0531c54c02e0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormIdealElementsFiniteCount
import Theorems.hex_79.hex_36.Thm_GlobalTheory_CountBox_exists_emb_place_norm
import Theorems.hex_98.hex_23.Thm_GlobalTheory_CountBox_count_sep
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_CountBox_prod_norm_rel
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_Doubling_norm_inclR
import Theorems.hex_2c.hex_97.Thm_GlobalTheory_FrobDense_norm_inf
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a2.hex_08.Thm_GlobalTheory_absNorm_le_abs_norm_of_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CountBox
namespace GlobalTheory.CountBox
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∃ C : ℝ, ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E, 𝔞 ≠ 0 →
      ∀ T : InfinitePlace F → ℝ, (∀ w, 0 ≤ T w) →
        {c : E | c ∈ 𝔞 ∧ ∀ w, ‖Algebra.norm w.Completion (inclR (F := F) w.Completion c)‖ ≤ T w}.Finite ∧
        ({c : E | c ∈ 𝔞 ∧ ∀ w, ‖Algebra.norm w.Completion (inclR (F := F) w.Completion c)‖ ≤ T w}.ncard : ℝ) ≤
          1 + C * (∏ w, T w) / (FractionalIdeal.absNorm 𝔞 : ℝ) := by
  intro F E _ _ _ _ _ σ hcm
  refine ⟨32 ^ Fintype.card (InfinitePlace F), ?_⟩
  intro 𝔞 h𝔞 T hT
  choose τ hτ using exists_emb_place_norm F E σ hcm
  have hNw : ∀ w c, ‖Algebra.norm w.Completion (inclR (F := F) w.Completion c)‖ = ‖τ w c‖ ^ 2 := by
    intro w c
    rw [GlobalTheory.Doubling.norm_inclR, GlobalTheory.FrobDense.norm_inf, hτ]
  have hN0 : (0 : ℝ) < FractionalIdeal.absNorm 𝔞 := by
    have : FractionalIdeal.absNorm 𝔞 ≠ 0 := by
      rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
    have h0 : (0 : ℚ) ≤ FractionalIdeal.absNorm 𝔞 := FractionalIdeal.absNorm_nonneg 𝔞
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm this)
  simp_rw [hNw]
  refine count_sep E (InfinitePlace F) _ (fun c w => τ w c) T _ hN0 hT (fun x hx i => hx.2 i) ?_
  intro x hx y hy hxy
  have hsub : x - y ∈ 𝔞 := Submodule.sub_mem (𝔞 : Submodule (𝓞 E) E) hx.1 hy.1
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have e : ∏ i, ‖τ i x - τ i y‖ ^ 2 = ((|Algebra.norm ℚ (x - y)| : ℚ) : ℝ) := by
    rw [← prod_norm_rel F E hcm.1 (x - y)]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hτ, map_sub]
  rw [e]
  exact_mod_cast GlobalTheory.absNorm_le_abs_norm_of_mem hsub hne
end GlobalTheory.CountBox
