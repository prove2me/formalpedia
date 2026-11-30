-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:53:39.30154+00:00
-- url     : https://prove2.me/submissions/08244fa9-2308-4b0c-8787-dd19a7d06818

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_13.hex_94.Thm_Nikodym_LowerBound_affineHilbertPoly_eq
import Theorems.hex_97.hex_10.Thm_Nikodym_LowerBound_hilbert_lineIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b : Fin d → K) {v : Fin d → K} (hv : v ≠ 0) :
    affineHilbertPoly (lineIdeal b v) = X + C 1 :=
  affineHilbertPoly_eq _ <| Eventually.of_forall fun t ↦ by
    rw [hilbert_lineIdeal b hv, eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
end Nikodym.LowerBound
