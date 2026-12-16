-- Prove2me | Definitions.hex_71.hex_6d.Def_ZhangMellinKernel_v1
-- name    : ZhangMellinKernel_v1
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-16T09:43:40.225488+00:00
-- url     : https://prove2.me/theorems/716d899b-22f7-59fd-a0fb-493312c8f375
-- title:
--   High-order Perron kernel zhKernel for Lemma 2 Mellin inversion
-- statement:
--   Defines the high-order Perron kernel
--   $g_m(t)=(-\log t)^m/m!$ on $(0,1]$ and $0$ elsewhere (`zhKernel m`).  This is
--   the kernel whose Mellin transform is $1/s^{m+1}$ (Zhang 2014, section 3 Lemma
--   2, equation (3.3)).  Contains a definition only and no theorem or mathematical
--   claim.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators

set_option autoImplicit false
set_option maxRecDepth 10000

namespace BoundedPrimeGap

/-- The high-order Perron kernel g_m(t) = (-log t)^m / m! on (0,1], 0 elsewhere.
    This is the kernel whose Mellin transform is 1/s^(m+1), used in Zhang (2014)
    section 3 Lemma 2 for the Mellin/Perron inversion of the arithmetic sum
    A_1(d).  Contains a definition only, no theorem or mathematical claim. -/
noncomputable def zhKernel (m : ℕ) (t : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator
    (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) t

end BoundedPrimeGap


