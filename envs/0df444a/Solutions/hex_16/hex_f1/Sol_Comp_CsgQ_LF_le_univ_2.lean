-- Prove2me | solution 2 for Comp.CsgQ.LF_le_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:08.674318+00:00
-- url     : https://prove2.me/submissions/e7f1e470-fee3-4384-96f9-6c7c850933b6

import Mathlib
import Definitions.hex_88.hex_41.Def_Comp_QualitativeLimitFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
set_option autoImplicit true
open Comp
open Csg
open Comp.CsgQ
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq S] [DecidableEq A1] [DecidableEq A2]
theorem solution (G : CsgQ S A1 A2) (h : G.WellFormed) (b : Finset S) :
    (G.toCSG h).LF ↑b ≤ (↑(Finset.univ : Finset S) : Set S) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
