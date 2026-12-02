-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.diagMapCLM_fst_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:24.277154+00:00
-- url     : https://prove2.me/submissions/5d4f82fe-86e5-449f-bfdd-517d281b4c97

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_80.hex_74.Thm_HansenPedersen_Internal_diagMapCLM_sub
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero



set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type u}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
omit [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {a b c d : L K}
    (ha : IsSelfAdjoint a) (hc : IsSelfAdjoint c)
    (h : HansenPedersen.Internal.diagMapCLM a b ≤ HansenPedersen.Internal.diagMapCLM c d) :
    a ≤ c := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  rw [ContinuousLinearMap.isPositive_iff']
  constructor
  · exact hc.sub ha
  · intro x
    have hx := h.inner_nonneg_left (WithLp.toLp 2 (x, 0))
    simpa [HansenPedersen.Internal.diagMapCLM_sub,
      HansenPedersen.Internal.diagMapCLM_apply, WithLp.prod_inner_apply] using hx
end HansenPedersen.ConvexityCharacterization
