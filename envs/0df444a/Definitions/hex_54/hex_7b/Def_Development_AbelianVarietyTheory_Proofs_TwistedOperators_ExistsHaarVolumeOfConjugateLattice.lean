-- Prove2me | Definitions.hex_54.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHaarVolumeOfConjugateLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHaarVolumeOfConjugateLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:04:32.141238+00:00
-- url     : https://prove2.me/theorems/547bab26-6ba8-5994-823b-726305189400
-- title:
--   Exists Haar Volume Of Conjugate Lattice
-- statement:
--   Definitions and structural lemmas for Exists Haar Volume Of Conjugate Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHaarVolumeOfConjugateLattice.lean

import Mathlib
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowGrpEq
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_9f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowPeriodGroupsSplitRealFiniteLargeDepth
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestMemLatticeStabilizerOfLocalMatrices
import Definitions.hex_52.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFinitePointsOfHasLocalLatticeMatrices
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_e8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiMeasureUnitriangularCoordinates
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_a1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexEqOfMap
import Definitions.hex_cc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellVolumeMulCoef
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_09.hex_ea.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_inv_mul
import Theorems.hex_b2.hex_23.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_mul
import Theorems.hex_79.hex_1f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_mul_inv
import Theorems.hex_15.hex_38.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_one
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_27.hex_50.Thm_GlobalTheory_AdelicU_Model_suppAt_iff
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_AdjLawPf_mt_inv_mul
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_AdjLawPf_mt_mul
import Theorems.hex_a8.hex_d5.Thm_GlobalTheory_AdjLawPf_mt_mul_inv
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_AdjLawPf_mt_one
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_d5.hex_04.Thm_GlobalTheory_FinPlLoc_mt_mul
import Theorems.hex_7e.hex_bb.Thm_GlobalTheory_FinPlLoc_mt_one
import Theorems.hex_86.hex_5a.Thm_GlobalTheory_FinWeilO_mt_mul_inv
import Theorems.hex_90.hex_85.Thm_GlobalTheory_FrameAt_mt_mul
import Theorems.hex_9a.hex_d2.Thm_GlobalTheory_FrameAt_mt_one
import Theorems.hex_46.hex_09.Thm_GlobalTheory_FrameCont_mt_inv_mul
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_1c.hex_77.Thm_GlobalTheory_LocGrp_suppAt_iff
import Theorems.hex_90.hex_81.Thm_GlobalTheory_LocGrp_suppAt_mul
import Theorems.hex_67.hex_ea.Thm_GlobalTheory_LocGrp_suppAt_of_sandwich
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_02.hex_e5.Thm_GlobalTheory_OrientedSmall_mt_mul_inv
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_c3.hex_86.Thm_GlobalTheory_SplitCut_mt_mul
import Theorems.hex_b7.hex_52.Thm_GlobalTheory_SplitCut_mt_one
import Theorems.hex_50.hex_aa.Thm_GlobalTheory_SplitLinear_suppAt_mul
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_d2.hex_f4.Thm_GlobalTheory_SplitPlace_suppAt_iff
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_SplitPlace_suppAt_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_2b.hex_6b.Thm_GlobalTheory_UnitSplit_mt_mul
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_UnitSplit_mt_one
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_WeilTieCompare_suppAt_iff
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one


set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped NNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.CellMass
noncomputable section
namespace GlobalTheory.CellIdx
section Abstract
variable {G : Type} [Group G] (M N K : Subgroup G)
def cellGrp (x : G) : Subgroup (N.subgroupOf M) :=
  (K.comap (MulAut.conj x⁻¹).toMonoidHom).comap (M.subtype.comp (N.subgroupOf M).subtype)
variable {M N K}
variable [TopologicalSpace G] [IsTopologicalGroup G]
end Abstract
end GlobalTheory.CellIdx
namespace GlobalTheory.CellIdx
open GlobalTheory.RootEx GlobalTheory.LocGrp GlobalTheory.LocGrpIff GlobalTheory.RowRep
section Flag
variable {D : D7} {K : Type} [Field K] (π : AE D →+* K) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
def CompanionTheory (N : Matrix (Fin S.rank) (Fin S.rank) K) : Prop :=
  (adj d.jX ⬝ gA S).map π * N * d.jX.map π = 0 ∧ (adj d.j0 ⬝ gA S).map π * N * d.jX.map π = 0 ∧
  (adj d.jX ⬝ gA S).map π * N * d.j0.map π = 0 ∧ (adj d.j0 ⬝ gA S).map π * N * d.j0.map π = 0 ∧
  (∀ i j : Fin ρ, i ≤ j → ((adj d.jY ⬝ gA S).map π * N * d.jX.map π) j i = 0) ∧
  ∀ i j : Fin ρ, i ≤ j → ((adj d.jX ⬝ gA S).map π * N * d.jY.map π) i j = 0
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] (b : Matrix (Fin S₀.rank) Y₀ K) (b' : Matrix Y₀ (Fin S₀.rank) K)
def Fr {H : Type} [Group H] (Φ : GA D S →* H) (Nn : Subgroup H) : Prop :=
  (∀ g ∈ flagN d, Φ g ∈ Nn) ∧ ∀ g, Φ g ∈ Nn → CompanionTheory π d ((mt S g).map π - 1)
end Flag
variable {D : D7}
end GlobalTheory.CellIdx
namespace GlobalTheory.CellIdx
open GlobalTheory.RootEx GlobalTheory.LocGrp GlobalTheory.RowRep GlobalTheory.SplitWeil
def suppGrp {D : D7} (e : AE D) (V : HSp D) : Subgroup (GA D V) where
  carrier := {g | SuppAt e V g}
  one_mem' := suppAt_iff.2 (by rw [GlobalTheory.MixModel.mt_one, sub_self, smul_zero])
  mul_mem' := GlobalTheory.LocGrp.suppAt_mul
  inv_mem' := fun {g} hg => suppAt_of_sandwich hg (-mt V g⁻¹) 1 (by
    rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_sub, GlobalTheory.MixModel.mt_inv_mul, Matrix.mul_one, neg_sub])
instance {D : D7} (e : AE D) (V : HSp D) : (suppGrp e V).Normal :=
  ⟨fun g hg t => suppAt_of_sandwich hg (mt V t) (mt V t⁻¹) (by
    rw [GlobalTheory.MixModel.mt_mul, GlobalTheory.MixModel.mt_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, GlobalTheory.MixModel.mt_mul_inv])⟩
section Local
variable {k : Type} [Field k]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
def locFr (B : Frames G) (t : T) (w : Pl D.host.E) {j : ℕ} (hj : j < D.R.m) :
    GA D (G.V (.grid D.R.m j)) →* GL (Fin (topRank (locGrid G t w) j) ⊕ Fin (D.R.m - 1 - j)) (Kw w) :=
  (toFrame (G := locGrid G t w) one_le_sLen hj).toMonoidHom.comp (locAt B t w j hj.le)
end GlobalTheory.CellIdx
end


