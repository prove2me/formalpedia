-- Prove2me | solution 1 for GlobalTheory.Cusp.petersson_inner_eq_integral_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:24.652073+00:00
-- url     : https://prove2.me/submissions/a9ef214c-d21f-4380-8047-396491065d7b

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
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_AutFunCompare_repr_vecOf
import Theorems.hex_39.hex_d7.Thm_GlobalTheory_AutomorphicL2Unitary_MemL2Quotient_inner_toL2_eq_theta_pairing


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
theorem _root_.solution (hP : Published.CuspRapidDecay) (hθ : IsInfFam θ) [μ.IsHaarMeasure] (φ ψ : cuspForms θ V K) :
    ⟪cuspToL2 K μ hP hθ ψ, cuspToL2 K μ hP hθ φ⟫_ℂ = petersson V μ φ ψ :=
  (Submodule.coe_inner _ _ _).trans ((memL2_of_cusp_form hP hθ (mem_cuspForms.1 φ.2).1).inner_toL2_eq_theta_pairing
    (memL2_of_cusp_form hP hθ (mem_cuspForms.1 ψ.2).1))
end GlobalTheory.Cusp
