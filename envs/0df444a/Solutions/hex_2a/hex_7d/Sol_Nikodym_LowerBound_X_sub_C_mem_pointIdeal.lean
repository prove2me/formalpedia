-- Prove2me | solution 1 for Nikodym.LowerBound.X_sub_C_mem_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:12:17.459955+00:00
-- url     : https://prove2.me/submissions/f391d438-5681-4d05-8c6e-b0d34a302026

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) (i : Fin d) :
    (X i - C (x i) : MvPolynomial (Fin d) K) ∈ pointIdeal x := by
  simp [mem_pointIdeal]
end Nikodym.LowerBound
