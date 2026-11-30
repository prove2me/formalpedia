-- Prove2me | solution 1 for Nikodym.LowerBound.lineForm_mem_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:13.501287+00:00
-- url     : https://prove2.me/submissions/1efeb9f3-1def-4226-9398-1c5afadf3f86

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (i j : Fin d) :
    C (v i) * (X j - C (b j)) - C (v j) * (X i - C (b i)) ∈ lineIdeal b v := by
  rw [mem_lineIdeal]
  simp only [map_sub, map_mul, lineRes_C, lineRes_X, add_sub_cancel_left]
  ring
end Nikodym.LowerBound
