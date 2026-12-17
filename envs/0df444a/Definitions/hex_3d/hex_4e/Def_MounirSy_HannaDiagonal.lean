-- Prove2me | Definitions.hex_3d.hex_4e.Def_MounirSy_HannaDiagonal
-- name    : MounirSy_HannaDiagonal
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:20:49.544769+00:00
-- url     : https://prove2.me/theorems/3d4e2a7b-d159-5875-861a-6870cbd15aad
-- title:
--   Binomial diagonal and differential operator for A137644
-- statement:
--   For $a_n=\sum_{k=0}^n\binom{n+k}k\binom{n+k}{n-k}$, form the formal power series over the rationals and the polynomial differential operator of order two.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/005-hanna-diagonal/HannaDiagonal.lean#L21-L253

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/005-hanna-diagonal/HannaDiagonal.lean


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

namespace HannaDiagonal
open Finset PowerSeries
/-- The defining sum of Paul D. Hanna, embedded in the rationals. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (Nat.choose (n+k) k : ℚ) * Nat.choose (n+k) (n-k)
end HannaDiagonal

namespace HannaDiagonal
open Finset PowerSeries
def series : PowerSeries ℚ := PowerSeries.mk a
end HannaDiagonal

namespace HannaDiagonal
open Finset PowerSeries
/-- The formal second-order differential equation in Horner form. -/
def operatorOn (F : PowerSeries ℚ) : PowerSeries ℚ :=
  let J := derivative ℚ F
  let H := derivative ℚ J
  C 45 * H + C (-496) * J + C 48 * F +
  X * (C (-314) * H + C 72 * J + C (-90) * F +
  X * (C (-36) * H + C (-146) * J + C (-12) * F +
  X * (C (-28) * H + C (-28) * J +
  X * (C (-8) * H))))
end HannaDiagonal

end


