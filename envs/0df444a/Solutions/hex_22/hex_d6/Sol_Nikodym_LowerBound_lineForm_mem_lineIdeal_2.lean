-- Prove2me | solution 2 for Nikodym.LowerBound.lineForm_mem_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:05:16.463322+00:00
-- url     : https://prove2.me/submissions/b8570e04-5524-4abc-98f5-2ebd9d8cefab

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (i j : Fin d) :
    C (v i) * (X j - C (b j)) - C (v j) * (X i - C (b i)) ∈ lineIdeal b v := by
  rw [lineIdeal, RingHom.mem_ker]
  simp [lineRes]
  ring

