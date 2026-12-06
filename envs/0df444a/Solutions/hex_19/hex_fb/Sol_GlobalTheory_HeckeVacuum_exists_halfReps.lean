-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.exists_halfReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:09:52.034761+00:00
-- url     : https://prove2.me/submissions/9c8a9ed1-d0bf-4d7b-98e3-85d8d55e584c

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_48.hex_06.Thm_GlobalTheory_HeckeVacuum_act_smul
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_HeckeVacuum_inv_act_mem
import Theorems.hex_a2.hex_54.Thm_GlobalTheory_HeckeVacuum_off_conj_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_42.hex_23.Thm_GlobalTheory_InertDoubleCoset_exists_reps
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_SplitLinear_exists_reps
import Theorems.hex_17.hex_14.Thm_GlobalTheory_SplitLinear_finite_enlarge
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_d5.hex_d6.Thm_GlobalTheory_UnRep_ClassFin_exists_reps
import Theorems.hex_ee.hex_61.Thm_P2M_GlobalTheory_SplitLinear_isHalf_smul__c829f634f915


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ} {α : GA D T}
namespace GlobalTheory.HeckeVacuum
theorem _root_.solution (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hL : (ΛT : Set _) = L0c D T)
    (he : IsSplitIdem D e) (hα : IsHeckeElt T e (ϖ : D.host.E) k α) :
    ∃ Δ, IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) α Δ := by
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hle : ∀ w ∈ latO S T ΛS ΛT (fun _ => True), IsHalf (cA D e) w →
      actO S T 1⁻¹ α⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True) := by
    rw [hL, inv_one]; exact inv_act_mem he hα
  have hoff : ∀ w, actO S T 1 α⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True) →
      w - cA D e • w ∈ latO S T ΛS ΛT (fun _ => True) := by
    rw [hL]; exact off_conj_mem he hα
  have hst := @GlobalTheory.SplitScalar.idem_smul_mem D S T (ΛS : Set _) (ΛT : Set _) _ he'.1
  haveI := GlobalTheory.SplitLinear.finite_enlarge hS.1 hT.1 he'.1 hle
  obtain ⟨R, -, r2, r3⟩ := GlobalTheory.SplitLinear.exists_reps
    ((latO S T ΛS ΛT fun _ => True) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
    ((latO S T ΛS ΛT fun _ => True).comap (GlobalTheory.SplitHecke.actAdd S T 1⁻¹ α⁻¹) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
  rw [inv_one] at r2 r3
  generalize latO S T ΛS ΛT (fun _ => True) = Λ at *
  have hR : ∀ u ∈ R, actO S T 1 α⁻¹ u ∈ Λ ∧ IsHalf (cA D e) u := fun u hu =>
    ⟨(r2 u hu).1, (GlobalTheory.PlaceModel.isHalf_iff S T).2 (r2 u hu).2⟩
  refine ⟨R, hR, fun w hw => ?_⟩
  have hh := GlobalTheory.SplitLinear.isHalf_smul' he'.1 w
  refine (existsUnique_congr fun v => and_congr_right fun hv => ⟨fun h => ?_, fun h => ?_⟩).1
    (r3 (cA D e • w) ⟨?_, (GlobalTheory.PlaceModel.isHalf_iff S T).1 hh⟩)
  · have := add_mem (hoff w hw) h.1
    rwa [sub_add_sub_cancel] at this
  · have := sub_mem h (hoff w hw)
    rw [sub_sub_sub_cancel_left] at this
    exact ⟨this, (GlobalTheory.PlaceModel.isHalf_iff S T).1 (GlobalTheory.SplitScalar.isHalf_sub hh (hR v hv).2)⟩
  · change actO S T 1 α⁻¹ (cA D e • w) ∈ Λ
    rw [act_smul]
    exact hst _ hw
end GlobalTheory.HeckeVacuum
