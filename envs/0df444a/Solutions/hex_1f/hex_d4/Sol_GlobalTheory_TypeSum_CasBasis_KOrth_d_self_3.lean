-- Prove2me | solution 3 for GlobalTheory.TypeSum.CasBasis.KOrth.d_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:22.371485+00:00
-- url     : https://prove2.me/submissions/033d2e11-03af-458b-adbd-95d7dd7e55e2

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth
variable {n : ℕ}
theorem solution (a : Fin n) : trace ((Complex.I • unitE a a) * (Complex.I • unitE a a)) = -1 := by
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
  | (try unfold trace; try unfold Complex.I; try unfold unitE; first | rfl | simp_all | ring | omega | grind | aesop)
