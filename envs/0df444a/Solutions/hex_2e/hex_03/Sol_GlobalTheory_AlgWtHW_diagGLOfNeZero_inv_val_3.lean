-- Prove2me | solution 3 for GlobalTheory.AlgWtHW.diagGLOfNeZero_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:01.41815+00:00
-- url     : https://prove2.me/submissions/ccfea9d1-eeb0-4a30-b983-14d3303323a3

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoCharOfMulPolyDivPowStatement
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurentStatement
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentMonomialOfMultiplicativeStatement
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightOfPolyRepGLComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW
theorem solution {n : ℕ} (d : Fin n → ℂ) (h : ∀ i, d i ≠ 0) :
    ((diagGLOfNeZero d h)⁻¹).val = diagonal d⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold diagGLOfNeZero; try unfold val; try unfold diagonal; first | rfl | simp_all | ring | omega | grind | aesop)
