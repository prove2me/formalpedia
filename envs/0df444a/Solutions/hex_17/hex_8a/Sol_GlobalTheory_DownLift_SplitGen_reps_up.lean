-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.reps_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:38.140485+00:00
-- url     : https://prove2.me/submissions/af561e3c-25f1-4a94-bc06-df1539fe3f18

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_lat_facts
import Theorems.hex_cf.hex_52.Thm_GlobalTheory_DownLift_SplitGen_exists_reps
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_DownLift_SplitGen_invNat_nsmul
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_DownLift_SplitGen_mem_latUp
import Theorems.hex_ce.hex_73.Thm_GlobalTheory_DownLift_SplitGen_mem_latDown
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_42.hex_23.Thm_GlobalTheory_InertDoubleCoset_exists_reps
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_SplitLinear_exists_reps
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps
import Theorems.hex_38.hex_5c.Thm_GlobalTheory_SplitScalar_isHalf_nsmul
import Theorems.hex_d5.hex_d6.Thm_GlobalTheory_UnRep_ClassFin_exists_reps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitScalar
namespace GlobalTheory.DownLift.SplitGen
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {k : ℕ} (hk : 0 < k) :
    ∃ R : Finset (WO S T), (∀ u ∈ R, u ∈ latUp S T k ∧ IsHalf (cA D e) u) ∧
      ∀ u ∈ latUp S T k, IsHalf (cA D e) u → ∃! v, v ∈ R ∧ u - v ∈ latDown S T k := by
  classical
  obtain ⟨R₀, h₀⟩ := (lat_facts hψ S T he).2.2.2.2.2 (k * k) (Nat.mul_pos hk hk)
  obtain ⟨R, h1, h2⟩ := exists_reps (latDown S T k) (fun u => u ∈ latUp S T k ∧ IsHalf (cA D e) u)
    (R₀.image fun r => invNat D k • r) fun u hu => by
      obtain ⟨r, hr, w, hw, -, h⟩ := h₀ _ (mem_latUp.1 hu.1) (isHalf_nsmul hu.2 k)
      refine ⟨_, Finset.mem_image_of_mem _ hr, ?_⟩
      have : u - invNat D k • r = k • w := by
        rw [← invNat_nsmul hk u, h, smul_add, add_sub_cancel_left, mul_smul, invNat_nsmul hk]
      rwa [this, mem_latDown, invNat_nsmul hk]
  exact ⟨R, h1, fun u hu hu' => h2 u ⟨hu, hu'⟩⟩
end GlobalTheory.DownLift.SplitGen
