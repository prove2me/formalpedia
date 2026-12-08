-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.InertHeis.cornerOf_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:15.353688+00:00
-- url     : https://prove2.me/submissions/0c2fecbf-9ef1-4592-97a8-7a30fd1abb13

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_c1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertHeis
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}
theorem solution : cornerOf (1 : GU σ (N + 2)) = 0 := by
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
