-- Prove2me | solution 1 for Nikodym.LowerBound.C_mem_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:23.496782+00:00
-- url     : https://prove2.me/submissions/14a03737-ff27-47d8-9de4-6b313567ec7c

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) (a : K) :
    (C a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by
  rw [mem_restrictTotalDegree_iff, totalDegree_C]
  exact Nat.zero_le _
end Nikodym.LowerBound
