-- Prove2me | solution 1 for GlobalTheory.ConjGen.cf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:57.691271+00:00
-- url     : https://prove2.me/submissions/07cc50bc-b021-4b30-8947-6a206947b7e9

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateThetaSeriesFlatDatumRootOfUnityStatement
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_03.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateThetaLiftsIsConjugateCuspExpansion
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOneMapBaseTupleOfCharacterisationExtremalStatement
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_70.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureTensorOTransSumLin
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Theorems.hex_e0.hex_26.Thm_GlobalTheory_ConjGen_cf_one_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_cf.hex_10.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_sum_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_85.hex_19.Thm_GlobalTheory_ConjCombine_conj_comb
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_16.hex_cd.Thm_GlobalTheory_OneBasis_ShortSum_sum_comp
import Theorems.hex_84.hex_07.Thm_GlobalTheory_OneBasis_UnifLoc_sum_comp
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_ParamLabel_Labels_series
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ExportSeries (Base Twist PairRep detChar twistBy series)
noncomputable section
open GlobalTheory GlobalTheory.ConjGen
open GlobalTheory.ConjCombine
variable {X Bt : Type} {φ : Bt → X → ℂ} {τ : ℂ ≃+* ℂ}
namespace GlobalTheory.ConjGen
theorem _root_.solution {ζ : ℂ} (hζ : ζ ≠ 0) {Ψ Ψ' : X → ℂ} (h0 : CF φ τ ζ Ψ Ψ') {ι : Type} [Fintype ι] (β : ι → ℂ)
    (Φs Φs' : ι → X → ℂ) (h : ∀ p, CF φ τ ζ (Φs p) (Φs' p)) :
    CF φ τ ζ (fun g => ∑ p, β p * Φs p g) (fun g => ∑ p, τ (β p) * Φs' p g) := by
  let e := (Fintype.equivFin ι).symm
  have hc := conj_comb (cf_one_of hζ h0) (fun j => β (e j)) (fun j => Φs (e j)) (fun j g => ζ⁻¹ * Φs' (e j) g)
    (fun j => cf_one_of hζ (h (e j))) ζ
  have e1 : (fun g => ∑ j, β (e j) * Φs (e j) g) = fun g => ∑ p, β p * Φs p g :=
    funext fun g => Equiv.sum_comp e (fun p => β p * Φs p g)
  have e2 : (fun g => ζ * ∑ j, τ (β (e j)) * (ζ⁻¹ * Φs' (e j) g)) = fun g => ∑ p, τ (β p) * Φs' p g := by
    funext g
    rw [Equiv.sum_comp e (fun p => τ (β p) * (ζ⁻¹ * Φs' p g)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm, ← mul_assoc ζ, mul_inv_cancel₀ hζ, one_mul]
  rw [e1, e2] at hc
  exact hc
end GlobalTheory.ConjGen
