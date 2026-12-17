-- Prove2me | Definitions.hex_a2.hex_3b.Def_MounirSy_HannaRows
-- name    : MounirSy_HannaRows
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:20:58.342084+00:00
-- url     : https://prove2.me/theorems/a23bc7a6-1758-531d-891d-2bb76a475507
-- title:
--   Hanna’s array, recurrence coefficients and row-two generating series
-- statement:
--   The entries are $a_{r,n}=\sum_{k=0}^n\binom{2k+r}k\binom{2k+r}{n-k}$. The coefficient functions define two six-term operators and a differential operator on the row-two series.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/006-hanna-rows/HannaRows.lean#L21-L357

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/006-hanna-rows/HannaRows.lean


import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

namespace HannaRows
open Finset PowerSeries
def a (r n : ℕ) : ℚ := ∑ k ∈ range (n+1),
  (Nat.choose (2*k+r) k : ℚ) * Nat.choose (2*k+r) (n-k)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def combine (r n : ℕ) (p q u v y z : ℚ) :=
  p*a r n + q*a r (n-1) + u*a r (n-2) + v*a r (n-3) + y*a r (n-4) + z*a r (n-5)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d0 (h z : ℚ) := -z*(h-1)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d1 (h z : ℚ) := 2*(h^3-3*z*h-1)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d2 (h z : ℚ) := 6*h^3-9*z*h-12*h^2-9*z+10*h+8
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d3 (h : ℚ) := 2*(3*h^3-18*h^2+19*h+26)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d4 (h : ℚ) := 4*(h^3-8*h^2+11*h+17)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def d5 (h : ℚ) := (h-7)*(h-4)*(h+1)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c0 (n : ℚ) := -(n+2)*(73*n-24)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c1 (n : ℚ) := 2*(70*n^2+184*n+211)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c2 (n : ℚ) := 1113*n^2+126*n+604
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c3 (n : ℚ) := 4*(456*n^2-525*n+122)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c4 (n : ℚ) := 4*(310*n^2-696*n+291)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def c5 (n : ℚ) := 2*(79*n-63)*(2*n-5)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def series : PowerSeries ℚ := PowerSeries.mk (a 2)
end HannaRows

namespace HannaRows
open Finset PowerSeries
def theta (f : PowerSeries ℚ) := X * derivative ℚ f
end HannaRows

namespace HannaRows
open Finset PowerSeries
def quad (u v c : ℚ) (f : PowerSeries ℚ) :=
  C u * theta (theta f) + C v * theta f + C c * f
end HannaRows

namespace HannaRows
open Finset PowerSeries
def differential (f : PowerSeries ℚ) :=
  quad (-73) (-122) 48 f + quad 140 368 422 (X^1*f) +
  quad 1113 126 604 (X^2*f) + quad 1824 (-2100) 488 (X^3*f) +
  quad 1240 (-2784) 1164 (X^4*f) + quad 316 (-1042) 630 (X^5*f)
end HannaRows

end


