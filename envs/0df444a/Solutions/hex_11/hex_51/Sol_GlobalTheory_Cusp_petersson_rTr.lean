-- Prove2me | solution 1 for GlobalTheory.Cusp.petersson_rTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:45.369019+00:00
-- url     : https://prove2.me/submissions/db74dc1d-8a5e-493d-aa50-cc86f5cc6427

import Mathlib
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9f.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsCuspFunOnePlane_54a59303c9798c82
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_AutFunCompare_repr_vecOf
import Theorems.hex_39.hex_d7.Thm_GlobalTheory_AutomorphicL2Unitary_MemL2Quotient_inner_toL2_eq_theta_pairing
import Theorems.hex_56.hex_48.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_RG
import Theorems.hex_43.hex_24.Thm_GlobalTheory_AutomorphicL2Unitary_right_translate_toL2
import Theorems.hex_f2.hex_0a.Thm_GlobalTheory_OpTrace_IsUnitaryRep_inner_apply_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable (θ : InfF D) (V : HSp D)
variable (K : Subgroup (GA D V))
variable {θ V K} {A : CptF V} {φ ψ : GA D V → ℂ} {μ : Measure (GA D V)}
namespace GlobalTheory.Cusp
theorem _root_.solution [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (h : MemL2Quotient (GQ V) μ φ) (h' : MemL2Quotient (GQ V) μ ψ)
    (g : GA D V) : petersson V μ (rTr V g φ) (rTr V g ψ) = petersson V μ φ ψ := by
  refine ((h.mul_right g).inner_toL2_eq_theta_pairing (h'.mul_right g)).symm.trans (Eq.trans ?_ (h.inner_toL2_eq_theta_pairing h'))
  rw [← right_translate_toL2, ← right_translate_toL2, (isUnitaryRep_RG V μ).inner_apply_left, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel, map_one, one_apply_eq_self]
end GlobalTheory.Cusp
