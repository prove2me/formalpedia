-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.lineIdeal_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:46.156848+00:00
-- url     : https://prove2.me/submissions/15f4080d-8506-4a64-aea5-9fc4c08e9182

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_8a.hex_5b.Thm_Nikodym_LowerBound_lineIdeal_isPrime


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E) : (P.lineIdeal (K := K) e).IsPrime :=
  LowerBound.lineIdeal_isPrime _ _
end Nikodym.LowerBound.PrivateFamily
