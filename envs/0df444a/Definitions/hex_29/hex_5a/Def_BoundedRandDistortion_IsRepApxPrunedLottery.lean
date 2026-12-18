-- Prove2me | Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
-- name    : BoundedRandDistortion_IsRepApxPrunedLottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:05.53483+00:00
-- url     : https://prove2.me/theorems/295ae4d2-a7da-5794-9d9f-cf8be6ab13aa
-- title:
--   $\theta$-Quasi-Kernel Pruning, regular profiles and $(\varepsilon,k,\theta)$-RepApx Pruned Lotteries
-- statement:
--   The $\theta$-majority digraph on $C$ has an edge $a\to b$ for distinct $a,b$ with $s_{a\succ b}\ge\theta$. $\theta$-Quasi-Kernel Pruning keeps any quasi-kernel $S$ of it. The restricted election keeps every voter's order on $S$. A lottery $D$ on $C$ is an outcome of $(\varepsilon,k,\theta)$-RepApx Pruned Lotteries if, for some quasi-kernel $S$, $D$ is (the extension by zero of) an $\varepsilon$-RepApx Stable $k$-Lottery of the restricted election. A profile is $\theta$-regular if $s_{i\succ j}<\theta$ for all $i,j$ (Definition 6.2).
-- source:
--   arXiv:2602.08871v2, Section 6, PDF p. 30

import Definitions.hex_7f.hex_39.Def_BoundedRandDistortion_IsRepApxStableKLottery
import Definitions.hex_1a.hex_02.Def_BoundedRandDistortion_IsQuasiKernel

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The directed graph of `θ`-Quasi-Kernel Pruning (PDF p. 30): an edge `a → b` for every pair
of distinct candidates with `s_{a≻b} ≥ θ`. -/
def majorityDigraph (E : Election V C) (θ : ℝ) (a b : C) : Prop :=
  a ≠ b ∧ θ ≤ sPair E a b

/-- The election restricted to the candidate set `S`: every voter's order restricted to `S`. -/
def Election.restrict (E : Election V C) (S : Finset C) : Election V S where
  prefers v a b := E.prefers v a.1 b.1
  strictTotal v := by
    let _ := E.strictTotal v
    exact
      { trichotomous := fun a b hab hba => Subtype.ext
          (by
            rcases trichotomous_of (E.prefers v) a.1 b.1 with h | h | h
            · exact absurd h hab
            · exact h
            · exact absurd h hba)
        irrefl := fun a => irrefl_of (E.prefers v) a.1
        trans := fun a b c hab hbc => trans_of (E.prefers v) hab hbc }

/-- A lottery on the candidates of `S`, viewed as a lottery on `C` (zero outside `S`). -/
def pushLottery (S : Finset C) (q : S → ℝ) : C → ℝ :=
  fun c => if h : c ∈ S then q ⟨c, h⟩ else 0

/-- Definition 6.2 (PDF p. 30): the profile is `θ`-regular if `s_{i≻j} < θ` for all
`i, j ∈ C` (with `s_{j≻j} = 1/2`, this forces `θ > 1/2`). -/
def IsRegular (E : Election V C) (θ : ℝ) : Prop :=
  ∀ i j, sPair E i j < θ

/-- `(ε, k, θ)`-RepApx Pruned Lotteries (PDF p. 30): `D` is an outcome of the rule when, for some
quasi-kernel `S` of the `θ`-majority digraph (the candidates kept by `θ`-Quasi-Kernel Pruning),
`D` is an `ε`-RepApx Stable `k`-Lottery of the election restricted to `S`, viewed on `C`.
Every admissible choice of `S` and of the restricted lottery is an outcome. -/
def IsRepApxPrunedLottery (E : Election V C) (ε : ℝ) (k : ℕ) (θ : ℝ) (D : C → ℝ) : Prop :=
  ∃ S : Finset C, IsQuasiKernel (majorityDigraph E θ) S ∧
    ∃ q : S → ℝ, IsRepApxStableKLottery (E.restrict S) k ε q ∧ D = pushLottery S q

end BoundedRandDistortion


