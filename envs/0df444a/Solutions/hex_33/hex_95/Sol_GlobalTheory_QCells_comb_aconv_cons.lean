-- Prove2me | solution 1 for GlobalTheory.QCells.comb_aconv_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:54:41.128071+00:00
-- url     : https://prove2.me/submissions/28461235-1a29-4a16-a0b2-681484bfdf54

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepFinitelyManyCellsUniformProoStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySupportedSplitPlacesEqProdLocalParts
import Definitions.hex_ef.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitone
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeStabilizerTwistAndLevelAway
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_a5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaStepIntegrandFiniteDoubleCosets
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_84.hex_fb.Thm_GlobalTheory_HeisComb_comb_comb
import Theorems.hex_cd.hex_15.Thm_GlobalTheory_HeisComb_comb_eq_sum
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_52.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_comb_comb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QCells
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
namespace GlobalTheory.QCells
theorem _root_.solution (c : WO S T →₀ ℂ) (l : List (WO S T →₀ ℂ))
    (h : ∀ x ∈ c.support, ∀ y ∈ (aconv l).support, symplO S T x y = 0) (f : WO S T → ℂ) :
    comb ψ S T (aconv (c :: l)) f = comb ψ S T c (comb ψ S T (aconv l) f) := by
  classical
  have e : aconv (c :: l) = ∑ x ∈ c.support, ∑ y ∈ (aconv l).support, Finsupp.single (x + y) (c x * aconv l y) := rfl
  rw [e, GlobalTheory.HeisComb.comb_comb, GlobalTheory.HeisComb.comb_eq_sum]
  rw [← Finsupp.sum_finset_sum_index (fun u => zero_smul ℂ (heisO ψ S T u f)) (fun u a b => add_smul a b (heisO ψ S T u f))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finsupp.sum_finset_sum_index (fun u => zero_smul ℂ (heisO ψ S T u f)) (fun u a b => add_smul a b (heisO ψ S T u f))]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h0 : symplOH S T x y = 0 := by
    unfold symplOH
    rw [h x hx y hy, mul_zero]
  rw [Finsupp.sum_single_index (zero_smul ℂ (heisO ψ S T (x + y) f)), GlobalTheory.WeilVacMove.heisO_heisO, h0,
    AddChar.map_zero_eq_one, one_smul]
end GlobalTheory.QCells
