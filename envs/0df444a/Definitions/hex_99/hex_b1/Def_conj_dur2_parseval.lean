-- Prove2me | Definitions.hex_99.hex_b1.Def_conj_dur2_parseval
-- name    : conj_dur2_parseval
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T07:07:26.975455+00:00
-- url     : https://prove2.me/theorems/99b195c4-3102-5340-a552-704d59bd4223
-- title:
--   Finite Fourier transform on ZMod n
-- statement:
--   Finite Fourier transform on ZMod n — model definitions for the mission 'CONJECTURA hard target 2: Parseval identity for the finite Fourier transform'. See the mission description for context.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

namespace ConjDurParseval

noncomputable def zeta (n : Nat) : ℂ :=
  Complex.exp ((2 * Real.pi / n : ℂ) * Complex.I)

/-- Finite Fourier coefficient: `fhat j = ∑ t, (zeta n)^(j * t) * f t`,
    with representatives `0, ..., n - 1` of `ZMod n`. -/
noncomputable def dft (n : Nat) [NeZero n] (f : ZMod n → ℂ) (j : Nat) : ℂ :=
  ∑ t : ZMod n, (zeta n) ^ (j * t.val) * f t
end ConjDurParseval


