-- Prove2me | solution 1 for GlobalTheory.ShFam.exists_srcFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:34.628662+00:00
-- url     : https://prove2.me/submissions/9897e286-fe49-40f4-89d2-afbca7e90a6c

import Mathlib
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_0b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfFamily
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignature
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_ShFam_nonempty_unfFam
import Theorems.hex_c0.hex_da.Thm_GlobalTheory_ShFam_Amb_eq_ambD
import Theorems.hex_27.hex_4a.Thm_GlobalTheory_ShFam_Amb_nonempty_unfFam
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_ShFam_exists_lv_iff
import Theorems.hex_0d.hex_6c.Thm_GlobalTheory_ShFam_exists_sig
import Theorems.hex_13.hex_c7.Thm_GlobalTheory_ShFam_nonempty_src_of_sig
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_1a.hex_00.Thm_GlobalTheory_ShFam_exists_datum_tied
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N
import Theorems.hex_5e.hex_eb.Thm_Formalism_L2_Geo_datW_j
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7d.hex_32.Thm_Formalism_L2_Pj_eOf_spec
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Pj_levelPb_exists
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_4f.hex_94.Thm_GlobalTheory_PinNum_goodAt_of_two_primes
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
open Formalism.L2.Geo (datW datW_N datW_j)
namespace GlobalTheory.ShFam
theorem _root_.solution (A : Amb D)
    (hS : ∀ Dw : Datum A.H, 2 ≤ Dw.p + Dw.q → ∀ Xo : ∀ l : Level A.H, Moduli Dw l, SysEx Xo)
    (hF : OFull D) (hz : OZeta D) (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hpb : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) (ex : ℕ) (hex : 0 < ex)
    (hg : IsLargeFor A (D.host.g 0 * D.host.g 1)) (hs : IsLargeFor A (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ ex))) :
    ∃ F : SrcFam A, F.Pinned pb ex := by
  obtain ⟨l, ⟨hM, hA⟩, hMb⟩ : ∃ l : Level A.H, (l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1) ∧
      l.Mb = ∏ k, (pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) := by
    rw [A.eq_ambD]
    exact levelPb_exists D pb hpb
  have good : ∀ l' : Level A.H, l'.M = D.host.g 0 * D.host.g 1 → ∀ p : ℕ, p.Prime → l'.GoodAt p := fun l' h p _ =>
    GlobalTheory.PinNum.goodAt_of_two_primes l' (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne h p
  have hM' : l.M' = D.host.g 0 * D.host.g 1 := by rw [Level.M', hM, hA, Nat.lcm_one_right]
  obtain ⟨κg, rfl⟩ := (exists_lv_iff A l).2 ⟨good l hM, hM' ▸ hg⟩
  obtain ⟨κs, hκs⟩ := (exists_lv_iff A { κg.l with A := 15 ^ ex, A_pos := by positivity }).2
    ⟨good _ hM, by rw [Level.M']; exact hM ▸ hs⟩
  have hsig : ∀ N i : ℕ, 2 ≤ N → i ≤ N → ∃ S : Sig A N i,
      ∀ j, InR D j → N = D.R.r → i = (D.R.sigW j).1 → IsDatW D j S.Dw := by
    intro N i hN hi
    obtain ⟨Dw, h1, h2, h3⟩ := exists_datum_tied A hi
    obtain ⟨S, rfl⟩ := exists_sig A hN Dw h1 h2 (hS Dw (h2 ▸ hN))
    exact ⟨S, h3⟩
  choose sig hsig using hsig
  let cs : Coeff κg.l := coeffOf A κg.l (FO D) inferInstance le_rfl (by
    obtain ⟨y, hy⟩ := hz
    rw [hM', ← hy]
    exact phiO_mem_FO D y)
  exact ⟨{ sig := sig, src := fun N j hN hj κ => (nonempty_src_of_sig _ κ).some
           κg := κg, κg_M := hM, κg_A := hA
           κs := κs, κs_M := by rw [hκs]; exact ⟨rfl, rfl⟩
           κs_A := ⟨ex, hex, by rw [hκs]⟩
           dat := fun j hj => hsig _ _ _ _ j hj (datW_N D κg j) (datW_j D κg hj.1 hj.2)
           cs := cs, eO := eOf D hF, eO_emb := eOf_spec D hF
           Us := fun j => (A.nonempty_unfFam _ cs ((sig _ _ _ _).rank_eq.trans (datW_N D κg j))
             (one_le_two.trans (Formalism.L2.Geo.two_le_r D))).some }, hMb, congrArg Level.A hκs⟩
end GlobalTheory.ShFam
