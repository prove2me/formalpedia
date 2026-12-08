-- Prove2me | solution 3 for QEC.Coding.BDL26UniformTopOwnerIsolation.markedAdjacent_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:08:41.615558+00:00
-- url     : https://prove2.me/submissions/bfd9ff9d-6cd3-4eb7-8f02-08196368ef57

import Definitions.hex_7e.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_TopOwnerIsolation
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Theorems.hex_48.hex_16.Thm_QEC_Coding_BDL26TopOwnerIsolation_markedAdjacent_iff
attribute [local simp] QEC.Coding.BDL26TopOwnerIsolation.markedAdjacent_iff


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformTopOwnerIsolation
open BDL26FiniteTannerSquare BDL26DecodingGraph MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (M : Finset (Node S n))
    (u v : {w : Node S n // w ∈ M}) :
    markedAdjacent S n M u v ↔ (graph S n).adjacent u.val v.val := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold markedAdjacent; try unfold graph; try unfold adjacent; first | tauto | simp_all | grind | aesop)
