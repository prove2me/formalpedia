-- Prove2me | solution 2 for GlobalTheory.tupleContraction_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:36.334316+00:00
-- url     : https://prove2.me/submissions/db69266c-f665-40b0-96b1-1249989bfd6b

import Mathlib
import Definitions.hex_4b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TupleDifferentialTupleDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finsupp
open GlobalTheory
variable {X : Type*}
variable (R : Type*) [Ring R] (N : Type*) [AddCommGroup N] [Module R N]
variable {R N}
theorem solution (a : X) (n : ℕ) (f : (Fin (n + 1) → X) →₀ N)
    (x : Fin n → X) : tupleContraction R N a n f x = f (Fin.cons a x) := by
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
  | (try unfold tupleContraction; try unfold Fin.cons; first | rfl | simp_all | ring | omega | grind | aesop)
