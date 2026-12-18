-- Prove2me | Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
-- name    : BoundedRandDistortion_IsRepApxMaximalLottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:33.993749+00:00
-- url     : https://prove2.me/theorems/0b674f84-214b-54b0-a38c-2603628d6e4e
-- title:
--   $\varepsilon$-RepApx Maximal Lotteries
-- statement:
--   A lottery $D$ is an $\varepsilon$-RepApx Maximal Lottery if $\mathrm{Supp}(D)\subseteq\mathrm{Supp}(D_{ML})$ for some Maximal Lottery $D_{ML}$ and $s_{a\succ D}\le\frac12+\varepsilon$ for every candidate $a$ (Definition 3.1).
-- source:
--   arXiv:2602.08871v2, Definition 3.1, PDF p. 14

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Definition 3.1 (PDF p. 14): `D` is an `ε`-RepApx Maximal Lottery if it is a lottery whose
support lies in the support of some Maximal Lottery and `s_{a ≻ D} ≤ 1/2 + ε` for every `a`. -/
def IsRepApxMaximalLottery (E : Election V C) (ε : ℝ) (D : C → ℝ) : Prop :=
  IsLottery D ∧ (∃ DML, IsMaximalLottery E DML ∧ ∀ c, D c ≠ 0 → DML c ≠ 0) ∧
    ∀ a, sCandLot E a D ≤ 1 / 2 + ε

end BoundedRandDistortion


