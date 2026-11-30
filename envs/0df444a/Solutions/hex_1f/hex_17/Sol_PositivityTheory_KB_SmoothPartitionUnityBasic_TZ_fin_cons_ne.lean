-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.fin_cons_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:19.565162+00:00
-- url     : https://prove2.me/submissions/4bdf2593-c810-4979-8a26-4498f3e9f0ed

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution {y0 : ℝ} {y : Fin d → ℝ} (hy : y ≠ 0) : (Fin.cons y0 y : Fin (d + 1) → ℝ) ≠ 0 := by
  intro h
  apply hy
  funext j
  simpa using congrFun h j.succ
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
