-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_side_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:38:59.457127+00:00
-- url     : https://prove2.me/submissions/518dce48-4380-4988-a50d-29b7c4f9aa76

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Theorems.hex_f5.hex_5c.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_vertex
import Theorems.hex_4b.hex_b1.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_timePoint_lower
import Theorems.hex_6d.hex_5e.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_timePoint_upper
import Theorems.hex_07.hex_ef.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_timePoint_side
import Theorems.hex_7f.hex_14.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_lower_coord
import Theorems.hex_72.hex_90.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_upper_coord
import Theorems.hex_f8.hex_28.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_side_missing_coord
import Theorems.hex_da.hex_90.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_succ_eq_zero_of_zero_eq_one
import Theorems.hex_b4.hex_57.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_coneTail_apply
import Theorems.hex_c4.hex_5c.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_sidePoint_time
import Theorems.hex_1c.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_side_succAbove_decompose
import Theorems.hex_34.hex_cd.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_timePoint_side_decompose
import Theorems.hex_fc.hex_fd.Thm_NRR_AffineSubdivisionDeterminant_iterVertexMatrix_zero
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] NRR.AffineSubdivisionDeterminant.iterVertexMatrix_zero
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_vertex
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.timePoint_lower
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.timePoint_upper
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.timePoint_side
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_lower_coord
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_upper_coord
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_side_missing_coord
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.coneTail_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.sidePoint_time

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
theorem _root_.solution
    (d : Nat) (k : Fin (d + 2)) (q : Cell d)
    (hq : Function.Injective (chart d q)) :
    Function.Injective (chart (d + 1) (sideCell d k q)) := by
  intro x y hxy
  have h0 : x 0 = y 0 := by
    have hc := congrArg (fun z : Delta (d + 1) × Set.Icc (0 : Real) 1 => z.1 k) hxy
    dsimp [chart] at hc
    rw [spatialPoint_side_missing_coord, spatialPoint_side_missing_coord] at hc
    dsimp [deltaBarycenter, stdSimplex.barycenter] at hc
    have h_pos : (Fintype.card (Fin (d + 2)) : Real)⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr (by positivity))
    exact mul_right_cancel₀ h_pos hc
  by_cases hx : x 0 = 1
  · have hy : y 0 = 1 := by rw [← h0, hx]
    apply Subtype.ext
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    have hx_zero := succ_eq_zero_of_zero_eq_one (d + 1) x hx j
    have hy_zero := succ_eq_zero_of_zero_eq_one (d + 1) y hy j
    change x j.succ = y j.succ
    rw [hx_zero, hy_zero]
  · have hy : y 0 ≠ 1 := by rw [← h0]; exact hx
    have h_tail : chart d q (coneTail x) = chart d q (coneTail y) := by
      apply Prod.ext
      · ext c
        have hc := congrArg (fun z : Delta (d + 1) × Set.Icc (0 : Real) 1 => z.1 (k.succAbove c)) hxy
        dsimp [chart] at hc
        rw [spatialPoint_side_succAbove_decompose _ _ _ _ hx,
            spatialPoint_side_succAbove_decompose _ _ _ _ hy] at hc
        rw [h0] at hc
        have h_sub := add_left_cancel hc
        have h1 : 1 - y 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        exact mul_left_cancel₀ h1 h_sub
      · apply Subtype.ext
        have ht := congrArg (fun z : Delta (d + 1) × Set.Icc (0 : Real) 1 => z.2.1) hxy
        dsimp [chart] at ht
        rw [timePoint_side_decompose _ _ _ _ hx,
            timePoint_side_decompose _ _ _ _ hy] at ht
        rw [h0] at ht
        have h_sub := add_left_cancel ht
        have h1 : 1 - y 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        exact mul_left_cancel₀ h1 h_sub
    have h_eq := hq h_tail
    have h_tail_val := congr_arg Subtype.val h_eq
    have h_tail_fun := congr_fun h_tail_val
    apply Subtype.ext
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    have hj := h_tail_fun j
    have hx_c : (coneTail x) j = x j.succ / (1 - x 0) := coneTail_apply x hx j
    have hy_c : (coneTail y) j = y j.succ / (1 - y 0) := coneTail_apply y hy j
    change (coneTail x) j = (coneTail y) j at hj
    rw [hx_c, hy_c] at hj
    rw [h0] at hj
    have hy_sub : 1 - y 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    exact (div_left_inj' hy_sub).mp hj
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
