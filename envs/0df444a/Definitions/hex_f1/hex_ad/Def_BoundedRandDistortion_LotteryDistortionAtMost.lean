-- Prove2me | Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
-- name    : BoundedRandDistortion_LotteryDistortionAtMost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:45.100315+00:00
-- url     : https://prove2.me/theorems/f1ad7238-7146-5d6b-b95a-561938e4c7b4
-- title:
--   Pseudometrics, consistency, social cost and the distortion of a lottery
-- statement:
--   A pseudometric on a set $M$ is $d:M\times M\to\mathbb R_{\ge0}$ with $d(x,x)=0$, symmetry and the triangle inequality (Definition 2.3). A distance on $V\sqcup C$ is consistent with the profile if $i\succ_v j$ implies $d(i,v)\le d(j,v)$. $\mathrm{SC}(i)=\frac1n\sum_v d(i,v)$. Selecting a candidate from the lottery $D$ has metric distortion at most $\alpha$ in an election if $\sum_j D(j)\,\mathrm{SC}(j)\le\alpha\,\mathrm{SC}(i)$ for every consistent pseudometric and every candidate $i$ (Definition 2.4: the distortion, the least such $\alpha\ge1$, is at most $\alpha$ exactly when this holds, for $\alpha\ge1$).
-- source:
--   arXiv:2602.08871v2, Definitions 2.3 and 2.4, PDF p. 8-9

import Definitions.hex_7c.hex_6e.Def_BoundedRandDistortion_Election

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Definition 2.3 (PDF p. 8): `d : M × M → ℝ≥0` is a pseudometric (nonnegative, `d(x,x)=0`,
symmetric, triangle inequality). -/
def IsPseudometric {M : Type*} (d : M → M → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x z ≤ d x y + d y z

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Consistency of a distance on `V ⊔ C` with the profile (PDF p. 9):
`i ≻_v j` holds only if `d(i,v) ≤ d(j,v)`. -/
def IsConsistent (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ) : Prop :=
  ∀ v i j, E.prefers v i j → d (Sum.inr i) (Sum.inl v) ≤ d (Sum.inr j) (Sum.inl v)

/-- `SC(i) = (1/n) ∑_v d(i, v)` (PDF p. 8). -/
def socialCost (d : V ⊕ C → V ⊕ C → ℝ) (i : C) : ℝ :=
  (∑ v, d (Sum.inr i) (Sum.inl v)) / (Fintype.card V : ℝ)

/-- Expected social cost `∑_j D(j) SC(j)` of the candidate drawn from the lottery `D`. -/
def expectedCost (d : V ⊕ C → V ⊕ C → ℝ) (D : C → ℝ) : ℝ :=
  ∑ j, D j * socialCost d j

/-- Definition 2.4 (PDF p. 9) for one election: selecting a candidate from the lottery `D`
has metric distortion at most `α`, i.e. for every pseudometric on `V ⊔ C` consistent with the
profile, the expected social cost is at most `α` times the social cost of every candidate. -/
def LotteryDistortionAtMost (E : Election V C) (D : C → ℝ) (α : ℝ) : Prop :=
  ∀ d : V ⊕ C → V ⊕ C → ℝ, IsPseudometric d → IsConsistent E d →
    ∀ i, expectedCost d D ≤ α * socialCost d i

end BoundedRandDistortion


