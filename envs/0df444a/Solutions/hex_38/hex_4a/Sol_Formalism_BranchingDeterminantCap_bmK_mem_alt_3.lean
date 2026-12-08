-- Prove2me | solution 3 for Formalism.BranchingDeterminantCap.bmK_mem_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:39.430428+00:00
-- url     : https://prove2.me/submissions/b1a2cd9c-a631-471c-86b9-b969b95b3366

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
theorem solution {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → ℕ} {d : ℕ} {G : BP R n} :
    G ∈ bmW R n lam d ↔ G ∈ dualWeyl R (n + 1) n lam ∧ IsWeightedHomogeneous (lastW n) G d := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold bmW; try unfold lam; try unfold dualWeyl; first | tauto | simp_all | grind | aesop)
