-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:45.2166+00:00
-- url     : https://prove2.me/submissions/6cf5b2cf-b31c-4e8c-956a-cf14777131bd

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)
theorem solution : hypOne A 0 1 = 1 := by 
  first | rfl | exact map_one _
