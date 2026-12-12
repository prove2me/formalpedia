-- Prove2me | solution 1 for CernyMarkovCore.master_formula_monotone_quotient_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:38:17.923761+00:00
-- url     : https://prove2.me/submissions/fe661c5f-e32a-4bf7-aecd-6f25fa8e3103

import Mathlib.Tactic.Ring
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (m d p Q : Int) :
    masterPoly6 m d p Q - masterPoly6 (m - 1) (d + 1) p Q
    = 3 * (Q - p) * monotoneQuot2 m d p Q := by
  intros
  simp only [binom3x6, binom2x2, cernyFullNum6, cernyWrapPsi6, masterPoly6, monotoneQuot2]
  ring
