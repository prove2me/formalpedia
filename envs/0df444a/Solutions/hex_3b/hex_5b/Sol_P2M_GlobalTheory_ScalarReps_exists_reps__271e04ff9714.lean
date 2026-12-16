-- Prove2me | solution 1 for P2M_GlobalTheory_ScalarReps_exists_reps__271e04ff9714
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:03.732202+00:00
-- url     : https://prove2.me/submissions/337243a5-f0ea-4ea8-b6b5-f69e76131a1c

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_3f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjHalfCosetRepsScalarDilation
import Theorems.hex_c9.hex_83.Thm_GlobalTheory_ScalarReps_exists_reps
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x4_exists_reps
import Theorems.hex_8c.hex_b7.Thm_Formalism_FourierDecayAlt_P_BudgetLiftBounds_exists_reps
import Theorems.hex_a4.hex_46.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_half
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_9c.hex_5e.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_exists_reps
import Theorems.hex_e1.hex_c7.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefiniteClosure_exists_reps
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_42.hex_23.Thm_GlobalTheory_InertDoubleCoset_exists_reps
import Theorems.hex_1d.hex_c3.Thm_GlobalTheory_SW_Emb_sub_mem
import Theorems.hex_f5.hex_22.Thm_GlobalTheory_SW_HeckeId_exists_reps
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_SW_RecSum_exists_reps
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_SphLabelOps_exists_reps
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_SplitLinear_exists_reps
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_91.hex_a3.Thm_GlobalTheory_TwistIndex_Reads_comap
import Theorems.hex_d5.hex_d6.Thm_GlobalTheory_UnRep_ClassFin_exists_reps
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ScalarReps
namespace GlobalTheory.ScalarReps
theorem _root_.solution {G : Type} [AddCommGroup G] (L half : AddSubgroup G) (f : G →+ G) (N : ℕ) (hN : N ≠ 0)
    (hinj : ∀ x y : G, N • x = N • y → x = y) (hfL : ∀ w ∈ L, w ∈ half → f w ∈ L)
    (hNL : ∀ w ∈ half, f w ∈ L → N • w ∈ L) (R : Finset G)
    (hR : ∀ u ∈ L, u ∈ half → ∃ r ∈ R, ∃ v ∈ L, v ∈ half ∧ u = r + N • v) :
    ∃ Rr : Finset G, (∀ u ∈ Rr, f u ∈ L ∧ u ∈ half) ∧ (∀ w, f w ∈ L → w ∈ half → ∃! v, v ∈ Rr ∧ w - v ∈ L) ∧
      UnitOff N ((Real.sqrt (Rr.card : ℝ) : ℝ) : ℂ) := by
  let H : AddSubgroup G := half ⊓ L.comap f
  let K : AddSubgroup G := half ⊓ L
  have hKH : K ≤ H := fun w hw => ⟨hw.1, hfL w hw.2 hw.1⟩
  have hNH : ∀ w ∈ H, N • w ∈ K := fun w hw => ⟨half.nsmul_mem hw.1 N, hNL w hw.1 hw.2⟩
  have hR' : ∀ u ∈ K, ∃ r ∈ R, ∃ v ∈ K, u = r + N • v := by
    intro u hu
    obtain ⟨r, hr, v, hv, hvh, huv⟩ := hR u hu.2 hu.1
    exact ⟨r, hr, v, ⟨hvh, hv⟩, huv⟩
  obtain ⟨Rr, hRr1, hRr2, hRr3⟩ := exists_reps H K hKH N hN hinj hNH R hR'
  refine ⟨Rr, fun u hu => ⟨(hRr1 u hu).2, (hRr1 u hu).1⟩, fun w hw1 hw2 => ?_, hRr3⟩
  obtain ⟨v, ⟨hv, hwv⟩, huniq⟩ := hRr2 w ⟨hw2, hw1⟩
  refine ⟨v, ⟨hv, hwv.2⟩, fun v' hv' => huniq v' ⟨hv'.1, half.sub_mem hw2 (hRr1 v' hv'.1).1, hv'.2⟩⟩
end GlobalTheory.ScalarReps
