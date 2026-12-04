-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.guard_of_isLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:47:53.855178+00:00
-- url     : https://prove2.me/submissions/bf166cae-8cfa-4852-a9f9-1a714572b99e

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_75.hex_f2.Thm_GlobalTheory_LevelCoverDatum_half_mul_conj
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverPinCompare
theorem _root_.solution {d : DeltaDat Xo c n} (h : d.IsLev) (hA : d.l₂.A = l.A) :
    IsHalf H d.pd d.I ∧ Nat.Coprime d.pd l.M ∧ zeta (Nat.lcm (l.M * d.pd) l.A) ∈ c.F := by
  refine ⟨⟨le_antisymm ?_ (Ideal.span_le.2 fun a ha => ha.1), GlobalTheory.LevelCoverDatum.half_mul_conj d h, h.2.2.2.2.1⟩,
    h.2.2.1, ?_⟩
  · have e := GlobalTheory.LevelCoverCompare.half_eq h.2.1 h.2.2.1 h.2.2.2.1
    refine e.ge.trans (sup_le (d.l₂.fromK.le.trans (Ideal.span_mono fun a ha => ⟨e.le (Ideal.mem_sup_left ha.1), ha.2⟩))
      (Ideal.span_mono ?_))
    rintro _ rfl
    exact ⟨e.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), Subalgebra.natCast_mem _ _⟩
  · have := d.c₂.zeta_mem
    rwa [Level.M', h.2.1, hA, d.hF] at this
end GlobalTheory.CoverPinCompare
