-- Prove2me | solution 1 for Nikodym.LowerBound.X_mem_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:58.527298+00:00
-- url     : https://prove2.me/submissions/636f20dc-0007-4c90-97cb-0ddfa3b4c39e

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    (X i : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by
  rw [mem_restrictTotalDegree_iff, totalDegree_X]
  exact ht
end Nikodym.LowerBound
