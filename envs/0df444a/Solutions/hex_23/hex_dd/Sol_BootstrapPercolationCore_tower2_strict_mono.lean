-- Prove2me | solution 1 for BootstrapPercolationCore.tower2_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:42:47.015209+00:00
-- url     : https://prove2.me/submissions/77f30aa5-98e8-49fa-83fa-42c30ffe9c99

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V
import Theorems.hex_bb.hex_65.Thm_BootstrapPercolationCore_lt_two_pow

open BootstrapPercolationCore

theorem solution (k : Nat) : tower2 k < tower2 (k + 1) := by
  change tower2 k < 2 ^ tower2 k
  exact lt_two_pow (tower2 k)
