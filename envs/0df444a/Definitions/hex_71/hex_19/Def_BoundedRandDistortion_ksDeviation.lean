-- Prove2me | Definitions.hex_71.hex_19.Def_BoundedRandDistortion_ksDeviation
-- name    : BoundedRandDistortion_ksDeviation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:52.130002+00:00
-- url     : https://prove2.me/theorems/7119e3ef-30e9-5ee8-b939-a81e63375380
-- title:
--   Expected Kolmogorov-Smirnov deviation $d(q)$ of $q$ uniform samples
-- statement:
--   For $s\in[0,1]^q$, $\hat F(r)=\frac1q\sum_i\mathbf 1[s_i\le r]$, and $d(q)=\mathbb E_{s\sim\mathrm{Unif}[0,1]^q}\big[\sup_{r\in[0,1]}|\hat F(r)-r|\big]$, written as the (lower) Lebesgue integral of this nonnegative quantity over the unit cube, which has volume $1$.
-- source:
--   arXiv:2602.08871v2, Corollary 3.6, PDF p. 16-17

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators ENNReal

namespace BoundedRandDistortion

/-- The empirical CDF `F̂(r) = (1/q) ∑_i 1[s_i ≤ r]` of the samples `s_1, …, s_q`
(Section 3.2, PDF p. 16). -/
def empiricalCDF {q : ℕ} (s : Fin q → ℝ) (r : ℝ) : ℝ :=
  ((Finset.univ.filter fun i => s i ≤ r).card : ℝ) / (q : ℝ)

/-- `d(q) = E_{s_1, …, s_q ∼ [0,1]} [sup_{r ∈ [0,1]} |F̂(r) − r|]` (Corollary 3.6, PDF p. 17):
the expectation over `q` independent uniform samples on `[0,1]`, i.e. Lebesgue measure on the
unit cube `[0,1]^q` (which has volume `1`), of a nonnegative quantity, written as a lower
Lebesgue integral. -/
def ksDeviation (q : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Set.univ.pi (fun _ : Fin q => Set.Icc (0 : ℝ) 1),
    ENNReal.ofReal (sSup ((fun r => |empiricalCDF s r - r|) '' Set.Icc (0 : ℝ) 1))

end BoundedRandDistortion


