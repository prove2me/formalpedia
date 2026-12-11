-- Prove2me | solution 2 for DiamondRigidity.pillar_b_case1_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:45:29.292787+00:00
-- url     : https://prove2.me/submissions/92966f2d-5f42-49f9-a4b5-20db5d1a2038

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (n maxA minX fsize : Nat)
    (hXle : minX ≤ n)
    (hsep : maxA ≥ minX + 1 → fsize ≥ (maxA + 1) + (n - minX + 1))
    (hcomp : minX ≥ maxA → fsize ≥ n + 2 + minX - maxA) :
    fsize ≥ n + 2 := by
  by_cases h : maxA ≥ minX + 1
  · have := hsep h; omega
  · have h2 : minX ≥ maxA := by omega
    have := hcomp h2; omega
