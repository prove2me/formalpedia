-- Prove2me | solution 2 for Nikodym.LowerBound.r_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:11.037968+00:00
-- url     : https://prove2.me/submissions/b29e0cbf-0985-46a9-99c3-1d07ddad52b2

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem solution (a M L q : ℕ) (hL : 0 < L) (hM : 0 < M)
    (hq : (a + 1) * M ≤ q * L) :
    a * M / L + 1 ≤ q := by
  have h1 : a * M < q * L := by
    have : a * M < (a + 1) * M := by nlinarith
    omega
  have h2 : a * M / L < q := (Nat.div_lt_iff_lt_mul hL).2 h1
  omega

