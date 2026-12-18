-- Prove2me | Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery
-- name    : BoundedRandDistortion_IsMaximalLottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:56.721522+00:00
-- url     : https://prove2.me/theorems/c5626e83-f668-52b8-b686-c5db66c23868
-- title:
--   The Condorcet game and Maximal Lotteries
-- statement:
--   In the Condorcet game (Definition 2.10) Alice and Bob pick lotteries $D_A$, $D_B$ with payoffs $s_{D_A\succ D_B}$ and $s_{D_B\succ D_A}$. A Maximal Lottery is a lottery $D$ such that $(D,D)$ is a symmetric pure-strategy Nash equilibrium (Definition 2.11).
-- source:
--   arXiv:2602.08871v2, Definitions 2.10 and 2.11, PDF p. 12-13

import Definitions.hex_7c.hex_6e.Def_BoundedRandDistortion_Election
import Definitions.hex_a6.hex_31.Def_BoundedRandDistortion_IsPureNashEquilibrium

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The strategies of the Condorcet game: lotteries over the candidates. -/
abbrev LotteryStrategy (C : Type*) [Fintype C] := {D : C → ℝ // IsLottery D}

/-- Definition 2.10 (PDF p. 12): in the Condorcet game Alice's payoff is `s_{D_A ≻ D_B}`. -/
def condorcetPayoffA (E : Election V C) (DA DB : LotteryStrategy C) : ℝ :=
  sLot E DA.1 DB.1

/-- Definition 2.10: Bob's payoff is `s_{D_B ≻ D_A}`. -/
def condorcetPayoffB (E : Election V C) (DA DB : LotteryStrategy C) : ℝ :=
  sLot E DB.1 DA.1

/-- Definition 2.11 (PDF p. 13): `D` is a Maximal Lottery when `(D, D)` is a symmetric
pure-strategy Nash equilibrium of the Condorcet game. -/
def IsMaximalLottery (E : Election V C) (D : C → ℝ) : Prop :=
  ∃ h : IsLottery D,
    IsPureNashEquilibrium (condorcetPayoffA E) (condorcetPayoffB E) ⟨D, h⟩ ⟨D, h⟩

end BoundedRandDistortion


