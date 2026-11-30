-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_le_lineIdeal_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:24.835535+00:00
-- url     : https://prove2.me/submissions/72d9d60b-5863-41b9-a0b2-6a2773170ba8

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal
import Theorems.hex_16.hex_21.Thm_Nikodym_LowerBound_lineRes_reparam

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (a c : K) :
    lineIdeal b v ≤ lineIdeal (b + a • v) (c • v) := by
  intro f hf
  rw [mem_lineIdeal, lineRes_reparam, mem_lineIdeal.mp hf, Polynomial.zero_comp]
end Nikodym.LowerBound
