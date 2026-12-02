-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.defectLeft_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:01.348016+00:00
-- url     : https://prove2.me/submissions/619a6435-c3ee-48c9-8ed3-a53c9d7f044b

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Theorems.hex_64.hex_57.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_selfAdjoint
import Theorems.hex_ee.hex_43.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_sq
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero


section
namespace HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
open scoped ComplexOrder
section DefectOperators
@[fun_prop] private lemma sqrtOneSub_continuousOn_unit :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t)) (Set.Icc (0 : ℝ) 1) := by
  simpa [sub_eq_add_neg] using (continuousOn_const.sub continuousOn_id).sqrt
end DefectOperators
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen
end

set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    ‖defectLeft C‖ ≤ 1 := by
  have hsq_le : defectLeft C * defectLeft C ≤ (1 : L K) := by
    calc
      defectLeft C * defectLeft C = (1 : L K) - C * star C :=
        defectLeft_sq (K := K) hC
      _ ≤ (1 : L K) := sub_le_self _ (mul_star_self_nonneg C)
  have hsq_norm : ‖defectLeft C * defectLeft C‖ ≤ 1 := by
    have hnonneg : (0 : L K) ≤ defectLeft C * defectLeft C := by
      simpa [(defectLeft_selfAdjoint (K := K) C).star_eq] using
        star_mul_self_nonneg (defectLeft C)
    simpa [one_smul] using
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnonneg).2 hsq_le
  have hnorm_mul : ‖defectLeft C * defectLeft C‖ = ‖defectLeft C‖ * ‖defectLeft C‖ := by
    simpa [(defectLeft_selfAdjoint (K := K) C).star_eq] using
      (CStarRing.norm_star_mul_self (x := defectLeft C))
  rw [hnorm_mul] at hsq_norm
  nlinarith [norm_nonneg (defectLeft C)]
end HansenPedersen.ConvexityCharacterization
