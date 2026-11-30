-- Prove2me | solution 1 for DenseTriangleFree.sig_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T22:55:08.386395+00:00
-- url     : https://prove2.me/submissions/9662a66e-2e00-461a-9863-935b79a3349d

module
public import Mathlib
public import Definitions.hex_b8.hex_96.Def_JinLib_Patterns
public import Definitions.hex_4f.hex_80.Def_JinLib_KeyLemma

set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
open SimpleGraph
namespace DenseTriangleFree
theorem _root_.solution : ∀ (r : Fin 5) (s : Bool) (i : Fin 5),
    (sig r s (i - 1) = sig r s i - 1 ∧ sig r s (i + 1) = sig r s i + 1) ∨
      (sig r s (i - 1) = sig r s i + 1 ∧ sig r s (i + 1) = sig r s i - 1) := by decide
end DenseTriangleFree
