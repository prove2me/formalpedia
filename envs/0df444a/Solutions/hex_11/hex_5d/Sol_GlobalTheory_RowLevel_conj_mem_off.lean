-- Prove2me | solution 1 for GlobalTheory.RowLevel.conj_mem_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:51.71321+00:00
-- url     : https://prove2.me/submissions/beab1fe2-079c-4091-ac52-48805329f1a5

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevOfMem
import Definitions.hex_c9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftLaws
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_33.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFixedLevelElementEqProdLocalParts
import Definitions.hex_9e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateCompactMemLevel
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeReductionEqOneOfLocalComponentOne
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSuppVecLocEq
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_ba.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevel
import Definitions.hex_5a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointHeckeComponentTameAndResidual
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdLocalParts
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticFamilyLevelIdentity
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_b2.hex_a1.Thm_GlobalTheory_ChainOnto_LStab_finE_mem_St_iff_stabLoc
import Theorems.hex_87.hex_6e.Thm_GlobalTheory_ChainOnto_RedOne_redFn_eq_one
import Theorems.hex_d6.hex_92.Thm_GlobalTheory_FinPlLoc_mem_grpAt_iff
import Theorems.hex_da.hex_84.Thm_GlobalTheory_FinPl_KOpen_mem_grpAt_iff
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_91.hex_ef.Thm_GlobalTheory_LevConj_moves_at_of_moves
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_0d.hex_0d.Thm_GlobalTheory_LevSplit_levFn_eq_one
import Theorems.hex_37.hex_6b.Thm_GlobalTheory_LevSplit_mem_lev_of_red
import Theorems.hex_b7.hex_7a.Thm_GlobalTheory_LevSplit_redFn_eq_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_92.hex_e8.Thm_GlobalTheory_StMoves_moves_conj_iff
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_StMoves_moves_iff_stabLoc
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
open GlobalTheory GlobalTheory.RowLevel
namespace GlobalTheory.RowLevel
theorem _root_.solution {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ N : GlobalTheory.FinPl.Lat V} {M : ℕ}
    (hβ : IsSDFrame V β Λ M) (hN : IsSelfDualC V N) (L : LevDat D.host.E ℂ V.rank) {P : GlobalTheory.FinPl.Pl D → Prop}
    (hP : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → ¬ P (PP.under (𝓞 D.host.F))) {b κ : GA D V} (hb : b ∈ GfC V)
    (hmv : ∀ p, P p → GlobalTheory.FinPl.Moves V b Λ N (· = p)) (hκ : GlobalTheory.FinPl.InK V N P κ) :
    b⁻¹ * κ * b ∈ levS V β L ∧ levChi V β L (b⁻¹ * κ * b) = 1 := by
  have hΛ := GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D V β Λ M hβ
  obtain ⟨c, hfr, -⟩ := hβ
  obtain ⟨hκf, hκS⟩ := (GlobalTheory.FinPl.KOpen.mem_grpAt_iff V _ κ).1 hκ.1
  have h1 : ∀ p, ¬ P p → GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram p (b⁻¹ * κ * b) = 1 := fun p hp => by
    rw [map_mul, map_mul, hκS p hp, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have hSt : Lev.finE V (b⁻¹ * κ * b) ∈ St β := by
    refine (GlobalTheory.ChainOnto.LStab.finE_mem_St_iff_stabLoc D V β Λ hfr _).2 fun p => ?_
    by_cases hp : P p
    · rw [← GlobalTheory.StMoves.moves_iff_stabLoc V Λ hΛ.1.fg p, GlobalTheory.StMoves.moves_conj_iff κ (hmv p hp)]
      exact GlobalTheory.LevConj.moves_at_of_moves hN.1 hp hκ.2
    · rw [h1 p hp]; exact one_mem _
  have h' : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → redFn β PP (Lev.finE V (b⁻¹ * κ * b)) = 1 := fun PP h =>
    GlobalTheory.ChainOnto.RedOne.redFn_eq_one D V β _ PP hSt (h1 _ (hP PP h))
  refine ⟨⟨(GfC V).mul_mem ((GfC V).mul_mem ((GfC V).inv_mem hb) hκf) hb,
    GlobalTheory.LevSplit.mem_lev_of_red D.sp.cm V.gram β L _ (GlobalTheory.LevSplit.finE_mem_UA V _) hSt h'⟩, ?_⟩
  unfold Lev.levChi
  rw [GlobalTheory.LevSplit.levFn_eq_one β L _ h', Units.val_one]
end GlobalTheory.RowLevel
