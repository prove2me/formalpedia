-- Prove2me | solution 1 for GlobalTheory.VacFixInert.vacFix_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:41.188468+00:00
-- url     : https://prove2.me/submissions/f3a00005-de86-4eb7-86b5-a8723f7ce83c

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_VacFixInert_inert_data
import Theorems.hex_5c.hex_cc.Thm_GlobalTheory_VacFixInert_split_mul_eq_zero
import Theorems.hex_20.hex_73.Thm_GlobalTheory_VacFixInert_two_not_mem
import Theorems.hex_ca.hex_82.Thm_GlobalTheory_VacFixInert_unrAtV_of
import Theorems.hex_12.hex_32.Thm_P2M_GlobalTheory_VacFixInert_isHalf_of_mem__d68a05c1ca56
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_exists_frame
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_3e.hex_85.Thm_GlobalTheory_LevSplit_ksph_iff
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_PlaceModel_coe_latFrame
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_e2.hex_da.Thm_GlobalTheory_latticeFrame_exists_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacFixInert
open GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.VacFixInert
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (P : Pl D.host.E)
    (hI : Formalism.IndefR.WeilFull.SphInertAtO ψ S T χS χT om) (hrk : S.rank ≠ T.rank) (hev : Even S.rank ∨ Even T.rank)
    (hP : Formalism.DivisionValues.conjPl P = P) (uS : UnrPl P χS) (uT : UnrPl P χT) : VacFix ψ om P := by
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  obtain ⟨ε, hε, hns, hc, hpi⟩ := inert_data hP
  obtain ⟨e0, f0, h0⟩ := exists_isPrimeIdem hΦ P
  have eS : GlobalTheory.PlaceModel.latFrame S = GlobalTheory.LevSplit.L0sub S := SetLike.coe_injective (GlobalTheory.PlaceModel.coe_latFrame S)
  have eT : GlobalTheory.PlaceModel.latFrame T = GlobalTheory.LevSplit.L0sub T := SetLike.coe_injective (GlobalTheory.PlaceModel.coe_latFrame T)
  have hsS : IsSelfDualC S (GlobalTheory.LevSplit.L0sub S) := eS ▸ GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have hsT : IsSelfDualC T (GlobalTheory.LevSplit.L0sub T) := eT ▸ GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  obtain ⟨βS, hβS⟩ := GlobalTheory.latticeFrame.exists_frame D.host.F D.host.E _ _ hsS.1
  obtain ⟨βT, hβT⟩ := GlobalTheory.latticeFrame.exists_frame D.host.F D.host.E _ _ hsT.1
  rintro f hf k ⟨hk, a, a', ha, sk⟩ k' ⟨hk', b, b', hb, sk'⟩
  rw [(hpi a a' ha).2] at sk
  rw [(hpi b b' hb).2] at sk'
  have key : ∀ u ∈ latO S T (GlobalTheory.LevSplit.L0sub S : Set (Fin S.rank → D.host.E))
      (GlobalTheory.LevSplit.L0sub T : Set (Fin T.rank → D.host.E)) (fun w => w = P.under (𝓞 D.host.F)),
      heisO ψ S T u f = f := fun u hu =>
    hf.2 e0 f0 h0 u (GlobalTheory.PlaceModel.latO_le_top _ hu) (Or.inl (by rw [(hpi e0 f0 h0).1]; exact isHalf_of_mem' hε hu))
  refine hI hrk hev _ _ hsS hsT βS βT hβS hβT _ ε hε (two_not_mem hc) (split_mul_eq_zero hε hns)
    (unrAtV_of h0 (hpi e0 f0 h0).2 uS) (unrAtV_of h0 (hpi e0 f0 h0).2 uT) k k' sk sk' ?_ ?_ f hf.1
    ⟨fun u hu => key _ (AddSubgroup.nsmul_mem _ hu 2), fun e _ u hu _ => key u hu⟩
  · exact (GlobalTheory.LevSplit.mem_St_iff βS _ hβS _).2 ((GlobalTheory.LevSplit.ksph_iff S k).1 hk).2
  · exact (GlobalTheory.LevSplit.mem_St_iff βT _ hβT _).2 ((GlobalTheory.LevSplit.ksph_iff T k').1 hk').2
end GlobalTheory.VacFixInert
