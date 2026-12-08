-- Prove2me | Definitions.hex_3e.hex_e9.Def_Prove2MeLineSizeAsymptotic
-- name    : Prove2MeLineSizeAsymptotic
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:33.691007+00:00
-- url     : https://prove2.me/theorems/3ee92844-a1a6-58b6-9955-fb2323d8b2cc
-- title:
--   Kotesovec’s sharp asymptotic for the number of planar line-size records — definitions
-- statement:
--   Each pair of distinct members determines a line. The record is the set of counts of members on those lines. Each realizable record contributes once.
-- source:
--   Václav Kotesovec, OEIS A401948 comment dated November 13, 2026, https://oeis.org/A401948

import Mathlib

namespace Prove2MeLineSizeAsymptotic

abbrev Point := ℝ × ℝ

def Collinear (p q x : Point) : Prop :=
  (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1)

def profile (V : Finset Point) : Set ℕ :=
  {k | ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧
    k = Nat.card {x : Point // x ∈ V ∧ Collinear p q x}}

noncomputable def profileCount (n : ℕ) : ℕ :=
  Nat.card {sizes : Set ℕ // ∃ V : Finset Point, V.card = n ∧ sizes = profile V}

noncomputable def asymptoticMain (n : ℕ) : ℝ :=
  let A := Real.pi^2 / 12 + (Real.log 2)^2 / 2
  3 / (16 * Real.sqrt (6 * Real.pi) * A^((1 : ℝ) / 4)) *
    (n : ℝ)^(-(1 : ℝ) / 4) * Real.exp (2 * Real.sqrt (A * n))

end Prove2MeLineSizeAsymptotic


