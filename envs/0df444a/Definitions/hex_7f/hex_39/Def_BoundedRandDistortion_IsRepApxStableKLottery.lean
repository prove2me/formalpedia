-- Prove2me | Definitions.hex_7f.hex_39.Def_BoundedRandDistortion_IsRepApxStableKLottery
-- name    : BoundedRandDistortion_IsRepApxStableKLottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:38.458717+00:00
-- url     : https://prove2.me/theorems/7f39eb77-2534-565d-9721-c7c1d17d80f7
-- title:
--   $\varepsilon$-RepApx Stable $k$-Lotteries
-- statement:
--   A lottery $D$ is an $\varepsilon$-RepApx Stable $k$-Lottery if $\mathrm{Supp}(D)\subseteq\mathrm{Supp}(D_{k\text{-SL}})$ for some Stable $k$-Lottery and $\Pr_{v\sim V}[a\succ_v D^k]\le\frac1{k+1}+\varepsilon$ for every candidate $a$ (Definition 3.2).
-- source:
--   arXiv:2602.08871v2, Definition 3.2, PDF p. 15

import Definitions.hex_0f.hex_14.Def_BoundedRandDistortion_IsStableKLottery

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Definition 3.2 (PDF p. 15): `D` is an `ε`-RepApx Stable `k`-Lottery if it is a lottery whose
support lies in the support of some Stable `k`-Lottery and `Pr_{v}[a ≻_v D^k] ≤ 1/(k+1) + ε` for
every candidate `a`. -/
def IsRepApxStableKLottery (E : Election V C) (k : ℕ) (ε : ℝ) (D : C → ℝ) : Prop :=
  IsLottery D ∧ (∃ DSL, IsStableKLottery E k DSL ∧ ∀ c, D c ≠ 0 → DSL c ≠ 0) ∧
    ∀ a, probBeatsDraws E k a D ≤ 1 / ((k : ℝ) + 1) + ε

end BoundedRandDistortion


