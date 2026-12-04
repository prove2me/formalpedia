-- Prove2me | Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
-- name    : PiPower_DigitChanges
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:33:27.116834+00:00
-- url     : https://prove2.me/theorems/aa7ea1ae-c353-55b0-8228-47a7c9fbc127
-- title:
--   Digits, digit changes and the scaled approximation bound
-- statement:
--   In base $b$, the fractional digit at index $k\ge0$ is $d_k=\lfloor b^{k+1}x\rfloor-b\lfloor b^kx\rfloor$. We count the indices $0\le k<N$ with $d_k\ne d_{k+1}$ and those with $d_k\ne d$ for a fixed digit $d$. The approximation hypothesis requires $|x-p/((b-1)b^n)|>b^{-vn}$ for every $v>1$, all sufficiently large $n$, and all integers $p$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean

import Mathlib
namespace PiPower
open Filter

/-- Digit in position k+1, expressed through two successive base-b truncations. -/
noncomputable def fractionalDigit (x : ℝ) (b k : ℕ) : ℤ :=
  ⌊(b : ℝ)^(k+1) * x⌋ - (b : ℤ) * ⌊(b : ℝ)^k * x⌋

/-- Bound on denominators (b-1)b^n, in the scale b^n. -/
def ScaledBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ v : ℝ, 1 < v → ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
    (b : ℝ)^(-v * n) < |x - (p : ℝ)/(((b : ℝ)-1)*(b : ℝ)^n)|

/-- Number of adjacent unequal pairs starting among the first N fractional digits. -/
noncomputable def changeCount (x : ℝ) (b N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => fractionalDigit x b k ≠ fractionalDigit x b (k+1)).card

noncomputable def otherDigitCount (x : ℝ) (b : ℕ) (d : ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => fractionalDigit x b k ≠ d).card
end PiPower


