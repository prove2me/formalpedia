-- Prove2me | solution 1 for GlobalTheory.CobEdges.killCompl_formalGroupLawCoboundaryTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:36:36.952633+00:00
-- url     : https://prove2.me/submissions/4b6d627b-7231-493f-9532-cbea4acf8fba

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_bb.hex_43.Thm_GlobalTheory_CobEdges_killCompl_powerSeriesEvalTwoGroups
import Theorems.hex_fc.hex_fe.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_zero_zero
import Theorems.hex_48.hex_03.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_X_zero
import Theorems.hex_de.hex_32.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_zero_X
import Theorems.hex_44.hex_07.Thm_GlobalTheory_CobEdges_op_const
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_CobEdges_killCompl_inl_threeGroupsFirstVariables
import Theorems.hex_cc.hex_e5.Thm_GlobalTheory_CobEdges_killCompl_inl_threeGroupsSecondVariables
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_CobEdges_killCompl_inl_threeGroupsThirdVariables
import Theorems.hex_1c.hex_0b.Thm_GlobalTheory_CobEdges_killCompl_thirdBlock_threeGroupsFirstVariables
import Theorems.hex_d6.hex_da.Thm_GlobalTheory_CobEdges_killCompl_thirdBlock_threeGroupsSecondVariables
import Theorems.hex_36.hex_9d.Thm_GlobalTheory_CobEdges_killCompl_thirdBlock_threeGroupsThirdVariables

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}
namespace GlobalTheory.CobEdges
theorem _root_.solution {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) Q} (h0 : ∀ i, constantCoeff (μ i) = 0)
    (hu : op μ (fun i => (X i : MvPowerSeries (Fin d) Q)) (fun _ => 0) = fun i => X i)
    (hu' : op μ (fun _ => 0) (fun i => (X i : MvPowerSeries (Fin d) Q)) = fun i => X i)
    (c : MvPowerSeries (Fin d ⊕ Fin d) Q) (hc : constantCoeff c = 0) :
    killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d)) (cob2 μ c) =
        -killCompl Function.Embedding.inl c ∧
      killCompl (e3 d) (cob2 μ c) = killCompl Function.Embedding.inr c := by
  have x1c : ∀ i, constantCoeff (x1 (R := Q) (d := d) i) = 0 := fun _ => constantCoeff_X _
  have x2c : ∀ i, constantCoeff (x2 (R := Q) (d := d) i) = 0 := fun _ => constantCoeff_X _
  have x3c : ∀ i, constantCoeff (x3 (R := Q) (d := d) i) = 0 := fun _ => constantCoeff_X _
  have h12 := op_const h0 x1c x2c
  have h23 := op_const h0 x2c x3c
  have opz : op μ (fun _ => (0 : MvPowerSeries (Fin d) Q)) (fun _ => 0) = fun _ => 0 := by
    funext i
    unfold op
    rw [powerSeriesEvalTwoGroups_zero_zero, h0, map_zero]
  refine ⟨?_, ?_⟩
  · have k12 : (fun i => killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d))
        (op μ x1 x2 i)) = fun i => X i := by
      rw [← hu]
      funext i
      unfold op
      rw [killCompl_powerSeriesEvalTwoGroups _ _ x1c x2c, killCompl_inl_threeGroupsFirstVariables, killCompl_inl_threeGroupsSecondVariables]
    have k23 : (fun i => killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d))
        (op μ x2 x3 i)) = fun _ => 0 := by
      rw [← opz]
      funext i
      unfold op
      rw [killCompl_powerSeriesEvalTwoGroups _ _ x2c x3c, killCompl_inl_threeGroupsSecondVariables, killCompl_inl_threeGroupsThirdVariables]
    unfold cob2
    rw [map_sub, map_add, map_sub, killCompl_powerSeriesEvalTwoGroups _ c x2c x3c, killCompl_powerSeriesEvalTwoGroups _ c h12 x3c,
      killCompl_powerSeriesEvalTwoGroups _ c x1c h23, killCompl_powerSeriesEvalTwoGroups _ c x1c x2c, killCompl_inl_threeGroupsFirstVariables, killCompl_inl_threeGroupsSecondVariables, killCompl_inl_threeGroupsThirdVariables, k12, k23,
      powerSeriesEvalTwoGroups_zero_zero, hc, map_zero, powerSeriesEvalTwoGroups_X_zero]
    abel
  · have k12 : (fun i => killCompl (e3 d) (op μ x1 x2 i)) = fun _ => 0 := by
      rw [← opz]
      funext i
      unfold op
      rw [killCompl_powerSeriesEvalTwoGroups _ _ x1c x2c, killCompl_thirdBlock_threeGroupsFirstVariables, killCompl_thirdBlock_threeGroupsSecondVariables]
    have k23 : (fun i => killCompl (e3 d) (op μ x2 x3 i)) = fun i => X i := by
      rw [← hu']
      funext i
      unfold op
      rw [killCompl_powerSeriesEvalTwoGroups _ _ x2c x3c, killCompl_thirdBlock_threeGroupsSecondVariables, killCompl_thirdBlock_threeGroupsThirdVariables]
    unfold cob2
    rw [map_sub, map_add, map_sub, killCompl_powerSeriesEvalTwoGroups _ c x2c x3c, killCompl_powerSeriesEvalTwoGroups _ c h12 x3c,
      killCompl_powerSeriesEvalTwoGroups _ c x1c h23, killCompl_powerSeriesEvalTwoGroups _ c x1c x2c, killCompl_thirdBlock_threeGroupsFirstVariables, killCompl_thirdBlock_threeGroupsSecondVariables, killCompl_thirdBlock_threeGroupsThirdVariables, k12, k23,
      powerSeriesEvalTwoGroups_zero_zero, hc, map_zero, powerSeriesEvalTwoGroups_zero_X]
    abel
end GlobalTheory.CobEdges
