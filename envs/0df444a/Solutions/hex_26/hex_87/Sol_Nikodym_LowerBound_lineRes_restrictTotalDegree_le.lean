-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_restrictTotalDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:17.477888+00:00
-- url     : https://prove2.me/submissions/462205be-6f34-48d7-9835-eeeb414da347

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_f1.hex_7c.Thm_Nikodym_LowerBound_lineRes_mem_degreeLT

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    (restrictTotalDegree (Fin d) K t).map (lineRes b v).toLinearMap ≤
      Polynomial.degreeLT K (t + 1) := by
  rw [Submodule.map_le_iff_le_comap]
  intro f hf
  exact lineRes_mem_degreeLT b v hf
end Nikodym.LowerBound
