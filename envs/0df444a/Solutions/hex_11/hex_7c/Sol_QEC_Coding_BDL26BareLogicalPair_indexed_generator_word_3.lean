-- Prove2me | solution 3 for QEC.Coding.BDL26BareLogicalPair.indexed_generator_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:40:55.272669+00:00
-- url     : https://prove2.me/submissions/f315ca48-e028-4ef6-a921-8f4a616c5af9

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_a5.hex_0c.Def_QEC_Coding_Stabilizer_DecoderDressedLogical
import Definitions.hex_56.hex_28.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BareLogicalPair
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BareLogicalPair
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian
open scoped BigOperators
variable (S : OddScale) (m : Nat)
theorem solution (depth : Nat) (i : MultiscaleDecoder.LevelIndex depth) :
    (indexedLogicalX S depth i).vector.xPart = (BDL26FiniteCohomology.generator S i.val (1 : ZMod 2)).val := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ZMod; try unfold val; first | rfl | ring | abel | norm_num | simp_all | grind)
