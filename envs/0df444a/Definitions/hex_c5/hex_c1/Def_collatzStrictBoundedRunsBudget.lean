-- Prove2me | Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget
-- name    : collatzStrictBoundedRunsBudget
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:12:29.678679+00:00
-- url     : https://prove2.me/theorems/c5c15c21-0f66-5480-9f4e-01bc781417e9
-- title:
--   Repeated words, A-run counts, run budgets and the macroscopic A-clock
-- statement:
--   Extends `collatzStrictBoundedRunsPhase` and, through it, the earlier bundles (letters $A,B$, guards, `step`, `walk`, `Successful`, `wordClock`, `aRuns`, `logTwo`, `wordNumerator`, `stammeringDenominator`). All names live in `StrictBoundedRuns`.
--
--   * `repeatWord k a` is the word $a^k$ ($k$ copies of the letter $a$); `repeatBlock w n` is the word $w^n$ ($n$ copies of the word $w$, concatenated).
--   * Constants: `shift` $=189/139$, `alpha` $=862/100000$, `beta` $=937/100000$ (real numbers).
--   * `gammaA` $=1+\log_2(2187/2048)/11$ and `countARuns w` $=$ `aRuns w`, the number of maximal runs of consecutive letters $A$ in $w$.
--   * `effectiveRunH x` $=6487\,(x+\text{shift})$ and `effectiveRunHeight x` $=\log_2$ of it (`logTwo`).
--   * `effectiveRunBudget r` $=E_r$ with $E_0=1$ and, writing $T=1+(1+\alpha)E_j$, $E_{j+1}=\max\big(T,\ 1+(1-\beta)T\big)$; `effectiveRunABudget r` $=0$ for $r=0$ and $1+(1+\alpha)E_{j}$ for $r=j+1$.
--   * `periodicWindowDefect z x` $=D(z)\,x-N(z)\in\mathbb Z$ with $D(z)=2^{K(z)}-3^{P(z)}$ (`stammeringDenominator`) and $N(z)$ = `wordNumerator z`.
--   * `macroscopicAClock w` $=11\cdot\#\{$letters $A$ in $w\}$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

noncomputable section

namespace StrictBoundedRuns

def repeatWord : ℕ → Letter → List Letter
  | 0, _ => []
  | n + 1, a => a :: repeatWord n a

def shift : ℝ := 189 / 139
def alpha : ℝ := 862 / 100000
def beta : ℝ := 937 / 100000

def repeatBlock (w : List Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => w ++ repeatBlock w n

def _root_.StrictBoundedRuns.gammaA : ℝ :=
  1 + Real.logb 2 (2187 / 2048) / 11

def _root_.StrictBoundedRuns.countARuns (w : List Letter) : ℕ :=
  aRuns w

def _root_.StrictBoundedRuns.effectiveRunH (x : ℝ) : ℝ :=
  6487 * (x + shift)

def _root_.StrictBoundedRuns.effectiveRunHeight (x : ℝ) : ℝ :=
  logTwo (effectiveRunH x)

def _root_.StrictBoundedRuns.effectiveRunBudget : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      let T := 1 + (1 + alpha) * effectiveRunBudget j
      max T (1 + (1 - beta) * T)

def _root_.StrictBoundedRuns.effectiveRunABudget : ℕ → ℝ
  | 0 => 0
  | j + 1 => 1 + (1 + alpha) * effectiveRunBudget j

def _root_.StrictBoundedRuns.periodicWindowDefect
    (z : List Letter) (x : ℕ) : ℤ :=
  stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ)

def _root_.StrictBoundedRuns.macroscopicAClock (w : List Letter) : ℕ :=
  11 * w.count Letter.A

end StrictBoundedRuns

end


