-- Prove2me | Definitions.hex_d7.hex_33.Def_EH_Vaughan
-- name    : EH_Vaughan
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:31:52.517133+00:00
-- url     : https://prove2.me/theorems/d7337cc7-0404-5980-aa10-a106b0092fe4
-- title:
--   Truncations of arithmetic functions
-- statement:
--   For an arithmetic function $f$ and $U \in \mathbb{N}$ defines $f_{\le U}(n) = f(n)$ for $n \le U$ and $0$ otherwise (`low`), and $f_{>U} = f - f_{\le U}$ (`high`), with their evaluation lemmas. These are the pieces of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Vaughan.lean

import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- `f_{≤U}`: the arithmetic function `f` restricted to `n ≤ U`. -/
def low (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

/-- `f_{>U}`: the arithmetic function `f` restricted to `n > U`. -/
def high (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then 0 else f n, by simp⟩

@[simp] theorem low_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    low f U n = if n ≤ U then f n else 0 := rfl

@[simp] theorem high_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    high f U n = if n ≤ U then 0 else f n := rfl

end ElliottHalberstam


