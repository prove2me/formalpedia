-- Prove2me | solution 1 for GlobalTheory.BigOn.CoreWit.exists_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:16:18.535479+00:00
-- url     : https://prove2.me/submissions/7c68920f-89fe-49c6-b5b0-ba57f6d0f92c

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoreJOfChiOKNoVol
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullRunHoldsOfCore
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSmallIffOpo
import Definitions.hex_41.hex_48.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecordSubFour
import Definitions.hex_17.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHolds
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_f0.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFrameOfRichRec
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_BigOn_CoreWit_coreTies_of_is
import Theorems.hex_5b.hex_73.Thm_GlobalTheory_BigOn_CoreWit_exists_frame_of_richRec
import Theorems.hex_0d.hex_ed.Thm_GlobalTheory_BigOn_CoreWit_exists_runsHold
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b9.hex_40.Thm_Formalism_IndefR_FWT_algTie_algTop
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_14.hex_bc.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_one
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_06.hex_23.Thm_GlobalTheory_FinalJoin2_exists_coreJ_of_chiOK_noVol
import Theorems.hex_b8.hex_99.Thm_GlobalTheory_FinalJoin2_exists_full_runHolds_of_core
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_FinalJoin_chiOK_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_aa.hex_31.Thm_GlobalTheory_FrameGeo_IsExpOf_one
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_LongNoCommonZero_full
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_fe.hex_e1.Thm_GlobalTheory_PlaceInt_TrKappa_IsExp_one
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_e9.Thm_GlobalTheory_exists_heightOneSpectrum_natCast_mem
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num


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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RealIndexBound GlobalTheory.BigOn.Inhab
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.CoreWit
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.BigOn.CoreWit
theorem _root_.solution : ∃ CK x₁ : ℝ, ∀ (D : D7), RecOK D x₁ → RichRec D → ∀ (G : Type) [Group G] [Fintype G],
    ∃ (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (C : Formalism.L2.Host.CharFrame D)
      (J : CoreJ D) (r : TwoRuns J G), LawsJ J ∧ J.pb = C.P.pb ∧ (∀ v, LawsFull (r.used v).full) ∧
      OwnPin r ∧ PageNum Tp x₁ ∧ RunsHold Tp hK EX CK r ∧
      (∃ Lc : LevCh D (Option Bool), Lc.C = C ∧ Lc.Is none ∧ Lc.xiH (some false) = C.del ∧ Lc.xiH (some true) = C.del' ∧
        (∃ PP ∈ Lc.Q (some false), ((D.host.pde : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
        ∃ PP ∈ Lc.Q (some true), ((D.host.pde' : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
      (∃ a : Algebra J.Q.c.F D.what₂.LL, @AlgTie D J a) ∧
      ∀ (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) [Algebra J.Q.c.F D.what₂.LL] (R : RealDat D A J.Q.c.F) (μ0 : T0),
        R.C = C → R.toLevCh.Is μ0 → ∀ (mu : HeightOneSpectrum (𝓞 D.what₂.LL) → T0) (S : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))),
          CoreTies L EX J R ∧ CoreTies L EX J { R with mu := mu, twPl := S } := by
  obtain ⟨CK, x₁, H⟩ := exists_runsHold
  refine ⟨CK, x₁, fun D hD hR G _ _ => ?_⟩
  obtain ⟨x₀, hext⟩ := GlobalTheory.FinalJoin2.exists_full_runHolds_of_core
  obtain ⟨EX⟩ := hD.err
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_frame_of_richRec D EX hR hD.one hD.two
  obtain ⟨J, hJ, hC, hcan, hJpb, hrk, -⟩ :=
    exists_coreJ_of_chiOK_noVol D hD.one.full hD.one.zetaM C.P.pb C.P.pb_over _ (chiOK_one D)
  have hE : HalfEX J.toCore EX := fun i => by
    show barE D (EX.piG i) ∈ (J.pb i).asIdeal.map _
    rw [hJpb]
    exact c1 i
  obtain ⟨T, -, -, hT⟩ := hext D J EX hJ hC hcan hrk hE hD.one.kpsi
  obtain ⟨P₁, hP₁⟩ := GlobalTheory.exists_heightOneSpectrum_natCast_mem D.host.K D.host.pde_prime
  obtain ⟨P₂, hP₂⟩ := GlobalTheory.exists_heightOneSpectrum_natCast_mem D.host.K D.host.pde'_prime
  obtain ⟨xi₁, hxi₁⟩ := hD.xi1
  obtain ⟨xi₂, hxi₂⟩ := hD.xi2
  obtain ⟨_, T₁, h₁, -, hJ₁, -, -, -, hpar₁, -⟩ := hT _ hD.one P₁ hP₁ xi₁ hxi₁
  obtain ⟨_, T₂, h₂, -, hJ₂, -, -, -, hpar₂, -⟩ := hT _ hD.two P₂ hP₂ xi₂ hxi₂
  subst hJ₁
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : RunData T₁.J, r₂.full = T₂ := by
    rw [← hJ₂]; exact ⟨RunData.of T₂, rfl⟩
  obtain ⟨L, Pm, Tp, hK, S, hCnW, hg, hCP, hCZ, hx, hF⟩ := hD.num
  let r : TwoRuns T₁.J G := ⟨RunData.of T₁, r₂, fun _ _ => 1⟩
  have hpar : ∀ v j, InR D j → ParOK (r.used v).full.toTop EX (ownAt D v) j := by
    intro v j hj
    unfold TwoRuns.used ownAt
    split_ifs
    · show ParOK r₂.full.toTop EX _ j
      rw [hr₂]; exact hpar₂ j hj
    · exact hpar₁ j hj
  have hnum : PageNum Tp x₁ := ⟨S, hCnW, hg, hCP, hCZ, hx⟩
  refine ⟨L, Pm, Tp, hK, EX, C, T₁.J, r, hJ, hJpb, fun v => ?_, fun v j n hj => (hpar v j hj).own n, hnum,
    H D G _ r EX L Pm Tp hK hpar hnum hF, c4, ⟨_, algTie_algTop _ hJ.pins.2.2.1⟩, ?_⟩
  · unfold TwoRuns.used
    split_ifs
    · show LawsFull r₂.full
      rw [hr₂]; exact h₂
    · exact h₁
  · rintro Pl0 T0 A _ R μ0 rfl hL mu S
    exact ⟨coreTies_of_is hL hJpb hC hcan hrk hE hD.one hD.two hF c2 c3,
      coreTies_of_is (R := { R with mu := mu, twPl := S }) hL hJpb hC hcan hrk hE hD.one hD.two hF c2 c3⟩
end GlobalTheory.BigOn.CoreWit
