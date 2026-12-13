-- Prove2me | solution 2 for BKAR.orderedSimplexIntegralAux_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:56.245992+00:00
-- url     : https://prove2.me/submissions/d9f13a02-5202-41bb-822b-6c2c46f90322

import Mathlib
import Definitions.hex_ba.hex_ca.Def_BKAR_OrderedForest
import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
set_option autoImplicit false
noncomputable section
open BKAR
variable {V : Type*} [DecidableEq V]
theorem solution (top : ℝ) (f : List ℝ → ℝ) :
    orderedSimplexIntegralAux top ([] : List (Edge V)) f = f [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Edge; first | rfl | simp_all | ring | omega | grind | aesop)
