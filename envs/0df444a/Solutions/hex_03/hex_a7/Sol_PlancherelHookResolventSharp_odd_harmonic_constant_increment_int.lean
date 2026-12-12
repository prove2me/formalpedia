-- Prove2me | solution 1 for PlancherelHookResolventSharp.odd_harmonic_constant_increment_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:12:11.417063+00:00
-- url     : https://prove2.me/submissions/89fc1246-99f5-476c-a883-87ba6a538a3d

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (k : Int) :
    2 * (2 * k) = (2 * k + 1) + (2 * k - 1) := by
  omega
