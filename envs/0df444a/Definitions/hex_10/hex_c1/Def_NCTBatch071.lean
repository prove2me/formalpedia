-- Prove2me | Definitions.hex_10.hex_c1.Def_NCTBatch071
-- name    : NCTBatch071
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:09.933915+00:00
-- url     : https://prove2.me/theorems/10c1ac4c-963d-5474-850c-1ed4f554ebab
-- title:
--   Consistency across players and approximate commutation
-- statement:
--   Low failure probability on the consistency tests bounds the distance between the actions of corresponding measurements on a bipartite state. Comparisons through the other player then control the error in exchanging operators.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Commutation.lean
--   Companion modules in the same revision include MIPRE.Foundations.CrossConsistency.

import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_f7.hex_3b.Def_NCTBatch062
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_f3.hex_79.Def_NCTBatch054

/- MIPRE.Foundations.CrossConsistency -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Cross-party consistency, and what winning a subtest buys

The Pauli appendix's `≃_δ` compares `A ⊗ Id` with `Id ⊗ B`: one player's operator against the
*other* player's. `MIPRE.stateDist` of `def:state-distance` compares two families on the same
side, which is what the orthonormalization step needs; this file is the cross-party form, and
the one lemma that produces it.

## The engine

`xSqNorm ψ A B = ‖(A ⊗ Id - Id ⊗ B)|ψ⟩‖²`, and `xPovmDist` averages its sum over outcomes
against a question distribution. `xSqNorm_sum_le_two_mul` is the only analytic content:

```
∑_c ‖(A_c ⊗ Id - Id ⊗ B_c)|ψ⟩‖² ≤ 2 (1 - ∑_c ⟨ψ| A_c ⊗ B_c |ψ⟩)
```

for any two POVMs indexed by the same outcome set. Expand each square; the two diagonal sums are
at most one because a POVM element `A` has `A† A = A² ≤ A` and the elements sum to the identity,
and the cross term is exactly the agreement probability. **No projectivity is used** --- which
matters, because the strategies this is applied to are arbitrary POVM strategies and the
projectivity only arrives later, through `cor:ortho-from-consistency`.

Paired with `condFail_agree`, which says the right-hand side *is* twice the conditional failure
of a subtest whose decider accepts iff two post-processings of the answers agree, this turns
each item of `lem:qld-win` into an instance: name the two post-processings, check the decider,
and the bound is `2 ε / μ`.

## The weights

`sum_mul_condFail_le` is the other half: the conditional failures of *any* set of question
pairs, weighted by their probabilities, add up to at most `ε`. `condFail_le_div` in
`MIPRE/Foundations/POVMValue.lean` is its one-pair case. The useful corollary is
`sum_condFail_le_of_le`: an auxiliary distribution `ν` on an index set that injects into the
question pairs, with `c · ν i ≤ μ` at each, gives `∑_i ν i · condFail ≤ ε / c`. That is the
blueprint's "each item is the value of the corresponding subtest, divided by the probability
that the subtest is selected", with `c` the selection probability and `ν` the conditional
question distribution.

## In a bipartite model

Everything above is proved once, for a bipartite model (`MIPRE/Foundations/BipartiteModel.lean`)
with the players' POVMs in their ordered algebras (`BipartiteModel.xSqNorm_sum_le_two_mul`,
`BipartiteModel.xSqNorm_sum_le_condFail`, `BipartiteModel.xNorm_mul_le`, ...), and the matrix
statements are its instances in the tensor-product model. The one positivity fact, `t² ≤ t` for
`0 ≤ t ≤ 1`, is used on the represented operator (`Op.mul_self_le_self`), where the functional
calculus of `B(H)` is: a player's algebra need not have one.
-/

noncomputable section

namespace MIPRE

open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder

/-! ## In a bipartite model

The cross-party calculus is stated for any bipartite model (`MIPRE/Foundations/BipartiteModel.lean`):
the first player's operators in `𝒜`, the second player's in `ℬ`, and the deviation
`‖(πA a - πB b) ψ‖` a state norm of the model's algebra. The matrix statements below are its
instances in the tensor-product model (`xNorm_eq_tensor`, `xSqNorm_eq_tensor`,
`xPovmDist_eq_tensor`). The second player's state norm is the first player's in the swapped
model, `M.swap.stateNorm b = ‖πB b ψ‖`, so nothing is stated twice. -/

namespace BipartiteModel

open scoped InnerProductSpace

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- `‖(πA a - πB b) ψ‖`, the unsquared cross-party deviation. -/
def xNorm (a : 𝒜) (b : ℬ) : ℝ := M.snorm (M.πA a - M.πB b)

/-- `‖(πA a - πB b) ψ‖²`, the appendix's `A ⊗ Id ≃ Id ⊗ B` at a single pair of operators. -/
def xSqNorm (a : 𝒜) (b : ℬ) : ℝ := M.xNorm a b ^ 2

theorem xNorm_nonneg (a : 𝒜) (b : ℬ) : 0 ≤ M.xNorm a b := M.snorm_nonneg _

theorem xSqNorm_nonneg (a : 𝒜) (b : ℬ) : 0 ≤ M.xSqNorm a b := sq_nonneg _

theorem xSqNorm_eq_sq (a : 𝒜) (b : ℬ) : M.xSqNorm a b = M.xNorm a b ^ 2 := rfl

/-- **The swap exchanges the two sides of a deviation.** -/
theorem xNorm_swap (a : 𝒜) (b : ℬ) : M.swap.xNorm b a = M.xNorm a b :=
  M.snorm_sub_comm _ _

theorem xSqNorm_swap (a : 𝒜) (b : ℬ) : M.swap.xSqNorm b a = M.xSqNorm a b := by
  rw [xSqNorm, xSqNorm, M.xNorm_swap]

theorem stateNorm_sub_comm (a a' : 𝒜) : M.stateNorm (a - a') = M.stateNorm (a' - a) := by
  rw [stateNorm, stateNorm, map_sub, map_sub, M.snorm_sub_comm]

theorem stateSqNorm_sub_comm (a a' : 𝒜) : M.stateSqNorm (a - a') = M.stateSqNorm (a' - a) := by
  rw [stateSqNorm, stateSqNorm, M.stateNorm_sub_comm]

/-- Pushing a sum inside a deviation costs the number of terms. -/
theorem stateSqNorm_sum_le {κ : Type*} [Fintype κ] (f : κ → 𝒜) :
    M.stateSqNorm (∑ k, f k) ≤ (Fintype.card κ : ℝ) * ∑ k, M.stateSqNorm (f k) := by
  calc M.stateSqNorm (∑ k, f k) = M.stateNorm (∑ k, f k) ^ 2 := rfl
    _ ≤ (∑ k, M.stateNorm (f k)) ^ 2 :=
        pow_le_pow_left₀ (M.stateNorm_nonneg _) (M.stateNorm_sum_le _ _) 2
    _ ≤ (Fintype.card κ : ℝ) * ∑ k, M.stateNorm (f k) ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ fun k => M.stateNorm_nonneg _
    _ = (Fintype.card κ : ℝ) * ∑ k, M.stateSqNorm (f k) := rfl

variable {X : Type*} [Fintype X]

/-- **The cross-party distance** of two families of operators, one on each side. -/
def xStateDist (μ : X → ℝ) (A : X → 𝒜) (B : X → ℬ) : ℝ :=
  ∑ x, μ x * M.xSqNorm (A x) (B x)

section POVMs

variable [PartialOrder 𝒜] [PartialOrder ℬ] {C : Type*} [Fintype C]

/-- **The cross-party distance** of two families of POVMs, one on each side, relative to a
question distribution: the appendix's `M^x_a ⊗ Id ≃_δ Id ⊗ N^x_a`. -/
def xPovmDist (μ : X → ℝ) (MA : X → POVMIn C 𝒜) (MB : X → POVMIn C ℬ) : ℝ :=
  ∑ x, μ x * ∑ c, M.xSqNorm ((MA x).op c) ((MB x).op c)

/-- **From POVM elements to generalized observables, across the two parties**: the triangle
inequality, then Cauchy--Schwarz over the outcome set, at the factor `|𝒜|`. -/
theorem xStateDist_obsOf_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (MA : X → POVMIn C 𝒜)
    (MB : X → POVMIn C ℬ) (α : C → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) :
    M.xStateDist μ (fun x => pvmObs (MA x).op α) (fun x => pvmObs (MB x).op α)
      ≤ (Fintype.card C : ℝ) * M.xPovmDist μ MA MB := by
  rw [xPovmDist, Finset.mul_sum, xStateDist]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_comm ((Fintype.card C : ℝ)) (μ x), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hμ0 x)
  have hsub : M.πA (pvmObs (MA x).op α) - M.πB (pvmObs (MB x).op α)
      = ∑ c, α c • (M.πA ((MA x).op c) - M.πB ((MB x).op c)) := by
    rw [pvmObs, pvmObs, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, smul_sub]
  have htri : M.xNorm (pvmObs (MA x).op α) (pvmObs (MB x).op α)
      ≤ ∑ c, M.xNorm ((MA x).op c) ((MB x).op c) := by
    rw [xNorm, hsub]
    refine (M.snorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [M.snorm_smul]
    exact mul_le_of_le_one_left (M.snorm_nonneg _) (hα c)
  calc M.xSqNorm (pvmObs (MA x).op α) (pvmObs (MB x).op α)
      ≤ (∑ c, M.xNorm ((MA x).op c) ((MB x).op c)) ^ 2 :=
        pow_le_pow_left₀ (M.xNorm_nonneg _ _) htri 2
    _ ≤ (Fintype.card C : ℝ) * ∑ c, M.xNorm ((MA x).op c) ((MB x).op c) ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ fun c => M.xNorm_nonneg _ _
    _ = (Fintype.card C : ℝ) * ∑ c, M.xSqNorm ((MA x).op c) ((MB x).op c) := rfl

end POVMs

/-! ### Products, and the order reversal -/

/-- **The order-reversal rule.** If `πA a` is `K`-bounded and `πB b'` is `L`-bounded, then
`a b` is close to `b' a'` across the parties: the second player's factors appear in the opposite
order, and each deviation is paid for by the operator norm of the factor in front of it. -/
theorem xNorm_mul_le {K L : ℝ} (a b : 𝒜) (a' b' : ℬ) (hA : M.Bnd (M.πA a) K)
    (hB' : M.Bnd (M.πB b') L) :
    M.xNorm (a * b) (b' * a') ≤ K * M.xNorm b b' + L * M.xNorm a a' := by
  have hsplit : M.πA (a * b) - M.πB (b' * a')
      = M.πA a * (M.πA b - M.πB b') + M.πB b' * (M.πA a - M.πB a') := by
    rw [map_mul, map_mul, mul_sub, mul_sub, (M.commute a b').eq]
    abel
  rw [xNorm, hsplit]
  exact (M.snorm_add_le _ _).trans (add_le_add (M.snorm_mul_le hA _) (M.snorm_mul_le hB' _))

/-- The order reversal for contractions. -/
theorem xNorm_mul_le_one (a b : 𝒜) (a' b' : ℬ) (hA : M.Bnd (M.πA a) 1)
    (hB' : M.Bnd (M.πB b') 1) :
    M.xNorm (a * b) (b' * a') ≤ M.xNorm b b' + M.xNorm a a' := by
  have h := M.xNorm_mul_le a b a' b' hA hB'
  rwa [one_mul, one_mul] at h

/-- The squared form of the order reversal, at the usual cost of a factor two. -/
theorem xSqNorm_mul_le_one (a b : 𝒜) (a' b' : ℬ) (hA : M.Bnd (M.πA a) 1)
    (hB' : M.Bnd (M.πB b') 1) :
    M.xSqNorm (a * b) (b' * a') ≤ 2 * M.xSqNorm b b' + 2 * M.xSqNorm a a' := by
  have h := M.xNorm_mul_le_one a b a' b' hA hB'
  have h0 : 0 ≤ M.xNorm b b' + M.xNorm a a' := add_nonneg (M.xNorm_nonneg _ _) (M.xNorm_nonneg _ _)
  rw [xSqNorm_eq_sq, xSqNorm_eq_sq, xSqNorm_eq_sq]
  nlinarith [sq_nonneg (M.xNorm b b' - M.xNorm a a'), M.xNorm_nonneg (a * b) (b' * a')]

/-- **An anticommutation on the second player's side transfers to the first player's**, at the
cost of the two cross-party deviations counted twice each. The split

`ab + ba = [ab - b'a'] + [a'b' + b'a'] + [ba - a'b']`

is an identity across the two sides, and its summands are an order reversal, the second
player's anticommutator, and the other order reversal. -/
theorem stateNorm_anticomm_le (a b : 𝒜) (a' b' : ℬ) (hA : M.Bnd (M.πA a) 1)
    (hB : M.Bnd (M.πA b) 1) (hA' : M.Bnd (M.πB a') 1) (hB' : M.Bnd (M.πB b') 1) :
    M.stateNorm (a * b + b * a)
      ≤ 2 * M.xNorm a a' + 2 * M.xNorm b b' + M.swap.stateNorm (a' * b' + b' * a') := by
  have hsplit : M.πA (a * b + b * a)
      = (M.πA (a * b) - M.πB (b' * a')) + M.πB (a' * b' + b' * a')
        + (M.πA (b * a) - M.πB (a' * b')) := by
    rw [map_add, map_add]
    abel
  have h1 := M.xNorm_mul_le_one a b a' b' hA hB'
  have h2 := M.xNorm_mul_le_one b a b' a' hB hA'
  have e0 : M.stateNorm (a * b + b * a) = M.snorm (M.πA (a * b) - M.πB (b' * a')
      + M.πB (a' * b' + b' * a') + (M.πA (b * a) - M.πB (a' * b'))) := congrArg M.snorm hsplit
  have e : M.snorm (M.πA (a * b) - M.πB (b' * a') + M.πB (a' * b' + b' * a')
        + (M.πA (b * a) - M.πB (a' * b')))
      ≤ M.xNorm (a * b) (b' * a') + M.swap.stateNorm (a' * b' + b' * a')
        + M.xNorm (b * a) (a' * b') :=
    (M.snorm_add_le _ _).trans (add_le_add (M.snorm_add_le _ _) le_rfl)
  linarith

/-- **The commutator form of the transfer**: the same split, with the middle term a
commutator. -/
theorem stateNorm_comm_le (a b : 𝒜) (a' b' : ℬ) (hA : M.Bnd (M.πA a) 1)
    (hB : M.Bnd (M.πA b) 1) (hA' : M.Bnd (M.πB a') 1) (hB' : M.Bnd (M.πB b') 1) :
    M.stateNorm (a * b - b * a)
      ≤ 2 * M.xNorm a a' + 2 * M.xNorm b b' + M.swap.stateNorm (b' * a' - a' * b') := by
  have hsplit : M.πA (a * b - b * a)
      = (M.πA (a * b) - M.πB (b' * a')) + M.πB (b' * a' - a' * b')
        + (M.πB (a' * b') - M.πA (b * a)) := by
    rw [map_sub, map_sub]
    abel
  have h1 := M.xNorm_mul_le_one a b a' b' hA hB'
  have h2 := M.xNorm_mul_le_one b a b' a' hB hA'
  have e4 : M.snorm (M.πB (a' * b') - M.πA (b * a)) = M.xNorm (b * a) (a' * b') :=
    M.snorm_sub_comm _ _
  have e0 : M.stateNorm (a * b - b * a) = M.snorm (M.πA (a * b) - M.πB (b' * a')
      + M.πB (b' * a' - a' * b') + (M.πB (a' * b') - M.πA (b * a))) := congrArg M.snorm hsplit
  have e : M.snorm (M.πA (a * b) - M.πB (b' * a') + M.πB (b' * a' - a' * b')
        + (M.πB (a' * b') - M.πA (b * a)))
      ≤ M.xNorm (a * b) (b' * a') + M.swap.stateNorm (b' * a' - a' * b')
        + M.snorm (M.πB (a' * b') - M.πA (b * a)) :=
    (M.snorm_add_le _ _).trans (add_le_add (M.snorm_add_le _ _) le_rfl)
  linarith

/-- **The expansion of a cross-party deviation**, for a self-adjoint first operator: the two
players' squared norms, less twice the Born term. -/
theorem xSqNorm_eq {a : 𝒜} (ha : star a = a) (b : ℬ) :
    M.xSqNorm a b = M.stateSqNorm a + M.swap.stateSqNorm b - 2 * M.bornProb a b := by
  have h := M.inner_πA_πB ha b
  show ‖M.π (M.πA a - M.πB b) M.ψ‖ ^ 2
      = ‖M.π (M.πA a) M.ψ‖ ^ 2 + ‖M.π (M.πB b) M.ψ‖ ^ 2
        - 2 * (⟪M.ψ, M.π (M.πA a * M.πB b) M.ψ⟫_ℂ).re
  rw [map_sub]
  show ‖M.π (M.πA a) M.ψ - M.π (M.πB b) M.ψ‖ ^ 2 = _
  rw [@norm_sub_sq ℂ, h, RCLike.re_to_complex]
  ring

/-! ### Measurements are contractions on the state -/

section Order

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- An element with `a* a ≤ 1` is represented by a contraction. -/
theorem bnd_πA_of_star_mul_self_le {a : 𝒜} (h : star a * a ≤ 1) : M.Bnd (M.πA a) 1 := by
  refine Op.bnd_one_of_star_mul_self_le ?_
  have h' := OrderHomClass.mono (M.π.comp M.πA) h
  rwa [map_mul, map_star, map_one] at h'

/-- An element between `0` and `1` is represented by a positive operator at most one. -/
theorem π_πA_le_one {t : 𝒜} (h1 : t ≤ 1) : M.π (M.πA t) ≤ 1 := by
  have h' := OrderHomClass.mono (M.π.comp M.πA) h1
  rwa [map_one] at h'

/-- **The difference of two POVM elements is represented by a contraction**, with no
projectivity: this is what makes a two-outcome coarse-graining a `±1`-observable in every
estimate. -/
theorem bnd_πA_sub {C : Type*} [Fintype C] (P : POVMIn C 𝒜) (p q : C) :
    M.Bnd (M.πA (P.op p - P.op q)) 1 := by
  show Op.Bnd (M.π (M.πA (P.op p - P.op q))) 1
  rw [map_sub, map_sub]
  exact Op.bnd_one_of_sub (M.π_πA_nonneg (P.op_nonneg p)) (M.π_πA_le_one (P.op_le_one p))
    (M.π_πA_nonneg (P.op_nonneg q)) (M.π_πA_le_one (P.op_le_one q))

/-- **A POVM element is a contraction on the state**: `‖πA t ψ‖² ≤ ⟨ψ, πA t ψ⟩` for
`0 ≤ t ≤ 1`, because `t² ≤ t`. -/
theorem stateSqNorm_le_qform {t : 𝒜} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    M.stateSqNorm t ≤ M.qform (M.πA t) := by
  have hP0 := M.π_πA_nonneg h0
  have hsa : star (M.π (M.πA t)) = M.π (M.πA t) := (IsSelfAdjoint.of_nonneg hP0).star_eq
  have hq : 0 ≤ M.qform (M.πA t - star (M.πA t) * M.πA t) := by
    refine M.qform_nonneg ?_
    rw [map_sub, map_mul, map_star, hsa]
    exact sub_nonneg.2 (Op.mul_self_le_self hP0 (M.π_πA_le_one h1))
  rw [M.qform_sub] at hq
  rw [M.stateSqNorm_eq, map_mul, map_star]
  linarith

/-- `∑_a ‖πA(A_a) ψ‖² ≤ 1` for a POVM on a unit vector. -/
theorem sum_stateSqNorm_le_one (hψ : ‖M.ψ‖ = 1) {C : Type*} [Fintype C] (MA : POVMIn C 𝒜) :
    ∑ c, M.stateSqNorm (MA.op c) ≤ 1 := by
  calc ∑ c, M.stateSqNorm (MA.op c) ≤ ∑ c, M.qform (M.πA (MA.op c)) :=
        Finset.sum_le_sum fun c _ => M.stateSqNorm_le_qform (MA.op_nonneg c) (MA.op_le_one c)
    _ = 1 := by rw [← M.qform_sum, ← map_sum, MA.sum_op, map_one, M.qform_one hψ]

end Order

section Order2

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  {C : Type*} [Fintype C]

/-- **From agreement to cross-party closeness.** For any two POVMs with the same outcome set,
the summed cross-party squared deviation is at most twice the disagreement probability. Expand
each square: the two diagonal sums are at most one (`sum_stateSqNorm_le_one`, on each side), and
the cross term is the agreement probability. No projectivity. -/
theorem xSqNorm_sum_le_two_mul (hψ : ‖M.ψ‖ = 1) (MA : POVMIn C 𝒜) (MB : POVMIn C ℬ) :
    ∑ c, M.xSqNorm (MA.op c) (MB.op c)
      ≤ 2 * (1 - ∑ c, M.bornProb (MA.op c) (MB.op c)) := by
  rw [Finset.sum_congr rfl fun c _ => M.xSqNorm_eq (MA.star_op c) (MB.op c),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := M.sum_stateSqNorm_le_one hψ MA
  have h2 := M.swap.sum_stateSqNorm_le_one hψ MB
  linarith

/-! ### The conditional failure of an agreement subtest -/

variable {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
/-- Relabelling the second player's outcomes is data processing: a weighted sum over the
relabelled outcomes is the same weighted sum over the original ones, with the weight pulled
back. -/
theorem sum_bornProb_mapB {B' : Type*} [Fintype B'] [DecidableEq B']
    (a : 𝒜) (NB : POVMIn B ℬ) (φB : B → B') (w : B' → ℝ) :
    ∑ b', w b' * M.bornProb a ((NB.map φB).op b') = ∑ b, w (φB b) * M.bornProb a (NB.op b) := by
  classical
  have hborn : ∀ b', M.bornProb a ((NB.map φB).op b')
      = ∑ b ∈ univ.filter fun b => φB b = b', M.bornProb a (NB.op b) := fun b' => by
    rw [POVMIn.map_op, M.bornProb_sum_right]
  rw [Finset.sum_congr rfl fun b' (_ : b' ∈ univ) => by rw [hborn b', Finset.mul_sum]]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq univ (φB b) _]
  simp only [mem_univ, ite_true]

omit [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- Relabelling the first player's outcomes is data processing. -/
theorem sum_bornProb_mapA {A' : Type*} [Fintype A'] [DecidableEq A'] (NA : POVMIn A 𝒜)
    (φA : A → A') (b : ℬ) (w : A' → ℝ) :
    ∑ a', w a' * M.bornProb ((NA.map φA).op a') b = ∑ a, w (φA a) * M.bornProb (NA.op a) b := by
  classical
  have hborn : ∀ a', M.bornProb ((NA.map φA).op a') b
      = ∑ a ∈ univ.filter fun a => φA a = a', M.bornProb (NA.op a) b := fun a' => by
    rw [POVMIn.map_op, M.bornProb_sum_left]
  rw [Finset.sum_congr rfl fun a' (_ : a' ∈ univ) => by rw [hborn a', Finset.mul_sum]]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq univ (φA a) _]
  simp only [mem_univ, ite_true]

/-- **Relabelling both players' outcomes is data processing on the Born distribution.** A
weighted sum over the relabelled outcome pairs is the same weighted sum over the original pairs,
with the weights pulled back. -/
theorem sum_weight_bornProb_map {A' B' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (NA : POVMIn A 𝒜) (NB : POVMIn B ℬ) (φA : A → A') (φB : B → B')
    (w : A' → B' → ℝ) :
    ∑ a', ∑ b', w a' b' * M.bornProb ((NA.map φA).op a') ((NB.map φB).op b')
      = ∑ a, ∑ b, w (φA a) (φB b) * M.bornProb (NA.op a) (NB.op b) := by
  rw [Finset.sum_congr rfl fun a' (_ : a' ∈ univ) =>
    M.sum_bornProb_mapB ((NA.map φA).op a') NB φB (w a')]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b (_ : b ∈ univ) =>
    M.sum_bornProb_mapA NA φA (NB.op b) fun a' => w a' (φB b)]
  exact Finset.sum_comm

/-- The agreement probability of two coarse-grained POVMs, as a sum over the original outcome
pairs. -/
theorem sum_bornProb_map [DecidableEq C] (NA : POVMIn A 𝒜) (NB : POVMIn B ℬ) (f : A → C)
    (g : B → C) :
    ∑ c, M.bornProb ((NA.map f).op c) ((NB.map g).op c)
      = ∑ a, ∑ b, (if f a = g b then (1 : ℝ) else 0) * M.bornProb (NA.op a) (NB.op b) := by
  have h := M.sum_weight_bornProb_map NA NB f g fun c c' => if c = c' then (1 : ℝ) else 0
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [if_neg (Ne.symm hc'), zero_mul])
    (fun hc => absurd (Finset.mem_univ c) hc), if_pos rfl, one_mul]

variable {G : Game X Y A B} {MA : X → POVMIn A 𝒜} {MB : Y → POVMIn B ℬ}

/-- **Accept implies agree bounds the disagreement of the coarse-grained POVMs by the
conditional failure.** -/
theorem one_sub_sum_bornProb_le_condFail [DecidableEq C] {x : X} {y : Y} (f : A → C)
    (g : B → C) (hD : ∀ a b, G.D x y a b = true → f a = g b) :
    1 - ∑ c, M.bornProb (((MA x).map f).op c) (((MB y).map g).op c)
      ≤ M.condFail G MA MB x y := by
  have hle : M.condWin G MA MB x y
      ≤ ∑ a, ∑ b, (if f a = g b then (1 : ℝ) else 0) * M.bornProb ((MA x).op a) ((MB y).op b) := by
    rw [condWin]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h0 := M.bornProb_nonneg ((MA x).op_nonneg a) ((MB y).op_nonneg b)
    by_cases h : G.D x y a b = true
    · rw [if_pos h, if_pos (hD a b h)]
    · rw [if_neg h, zero_mul]
      exact mul_nonneg (by split_ifs <;> norm_num) h0
  rw [M.sum_bornProb_map, condFail]
  linarith

/-- **The master estimate.** A subtest that accepts only when two post-processings of the answers
agree bounds the cross-party deviation of the coarse-grained POVMs by twice its conditional
failure. -/
theorem xSqNorm_sum_le_condFail [DecidableEq C] (hψ : ‖M.ψ‖ = 1) {x : X} {y : Y} (f : A → C)
    (g : B → C) (hD : ∀ a b, G.D x y a b = true → f a = g b) :
    ∑ c, M.xSqNorm (((MA x).map f).op c) (((MB y).map g).op c) ≤ 2 * M.condFail G MA MB x y :=
  (M.xSqNorm_sum_le_two_mul hψ _ _).trans
    (mul_le_mul_of_nonneg_left (M.one_sub_sum_bornProb_le_condFail f g hD) (by norm_num))

/-! ### The weights of the subtests -/

variable {ε : ℝ}

/-- **The conditional failures of any set of question pairs, weighted by their probabilities,
add up to at most `ε`.** -/
theorem sum_mul_condFail_le (hψ : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue G MA MB ≤ ε)
    (S : Finset (X × Y)) :
    ∑ p ∈ S, G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2 ≤ ε := by
  have heq : ∑ p : X × Y, G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2
      = 1 - M.povmValue G MA MB := by
    rw [Fintype.sum_prod_type, M.one_sub_povmValue_eq]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun p _ _ => mul_nonneg (G.μ_nonneg _ _) (M.condFail_nonneg hψ _ _)) ?_
  rw [heq]
  exact hfail

/-- **The conditional error of a subtest, at the cost of its selection probability**: an
auxiliary weighting `ν` and a map `q` to question pairs whose pushforward stays below `μ / c`
gives `∑_i ν i · condFail (q i) ≤ ε / c`. -/
theorem sum_condFail_le_of_pushforward {ι : Type*} [Fintype ι] [DecidableEq X] [DecidableEq Y]
    (hψ : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue G MA MB ≤ ε) (ν : ι → ℝ) (q : ι → X × Y)
    {c : ℝ} (hc : 0 < c)
    (hpush : ∀ p : X × Y, c * ∑ i ∈ univ.filter fun i => q i = p, ν i ≤ G.μ p.1 p.2) :
    ∑ i, ν i * M.condFail G MA MB (q i).1 (q i).2 ≤ ε / c := by
  have hgroup : ∑ i, ν i * M.condFail G MA MB (q i).1 (q i).2
      = ∑ p : X × Y, (∑ i ∈ univ.filter fun i => q i = p, ν i)
          * M.condFail G MA MB p.1 p.2 := by
    rw [← Finset.sum_fiberwise (g := q)
      (f := fun i => ν i * M.condFail G MA MB (q i).1 (q i).2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hgroup, le_div_iff₀ hc, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum
    (g := fun p : X × Y => G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2) fun p _ => ?_) ?_
  · have h0 := M.condFail_nonneg (G := G) (MA := MA) (MB := MB) hψ p.1 p.2
    calc (∑ i ∈ univ.filter fun i => q i = p, ν i) * M.condFail G MA MB p.1 p.2 * c
        = c * (∑ i ∈ univ.filter fun i => q i = p, ν i) * M.condFail G MA MB p.1 p.2 := by
          ring
      _ ≤ G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2 := mul_le_mul_of_nonneg_right (hpush p) h0
  · exact M.sum_mul_condFail_le hψ hfail _

/-- The injective form: an auxiliary distribution on an index set that injects into the question
pairs, with `c · ν i` below the question probability at each. -/
theorem sum_condFail_le_of_le {ι : Type*} [Fintype ι] (hψ : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue G MA MB ≤ ε) (ν : ι → ℝ) (q : ι → X × Y)
    (hq : Function.Injective q) {c : ℝ} (hc : 0 < c)
    (hνμ : ∀ i, c * ν i ≤ G.μ (q i).1 (q i).2) :
    ∑ i, ν i * M.condFail G MA MB (q i).1 (q i).2 ≤ ε / c := by
  classical
  have himg : ∑ i, G.μ (q i).1 (q i).2 * M.condFail G MA MB (q i).1 (q i).2
      = ∑ p ∈ univ.image q, G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2 :=
    (Finset.sum_image (f := fun p : X × Y => G.μ p.1 p.2 * M.condFail G MA MB p.1 p.2)
      (s := (univ : Finset ι)) (g := q) fun i _ j _ h => hq h).symm
  rw [le_div_iff₀ hc, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum
    (g := fun i => G.μ (q i).1 (q i).2 * M.condFail G MA MB (q i).1 (q i).2) fun i _ => ?_) ?_
  · have h0 := M.condFail_nonneg (G := G) (MA := MA) (MB := MB) hψ (q i).1 (q i).2
    calc ν i * M.condFail G MA MB (q i).1 (q i).2 * c
        = c * ν i * M.condFail G MA MB (q i).1 (q i).2 := by ring
      _ ≤ G.μ (q i).1 (q i).2 * M.condFail G MA MB (q i).1 (q i).2 :=
          mul_le_mul_of_nonneg_right (hνμ i) h0
  · rw [himg]
    exact M.sum_mul_condFail_le hψ hfail _

end Order2

end BipartiteModel

variable {X Y A B C dA dB : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-! ## The cross-party squared deviation -/

/-- `‖(A ⊗ Id - Id ⊗ B)|ψ⟩‖²`, the appendix's `A ⊗ Id ≃ Id ⊗ B` at a single pair of
operators. -/
def xSqNorm (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) : ℝ :=
  ‖stateVec ψ A - stateVecB ψ B‖ ^ 2

/-- `‖(A ⊗ Id - Id ⊗ B)|ψ⟩‖`, the unsquared cross-party deviation. -/
def xNorm (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) : ℝ :=
  ‖stateVec ψ A - stateVecB ψ B‖

theorem xSqNorm_eq_sq (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xSqNorm ψ A B = xNorm ψ A B ^ 2 := rfl

/-- The deviation is the state-norm of the single operator `A ⊗ Id - Id ⊗ B` on the product
space, which is what the operator-norm calculus of `MIPRE/Foundations/OpBound.lean` consumes. -/
theorem xNorm_eq_snorm (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xNorm ψ A B = snorm ψ ((aOp A : Matrix (dA × dB) _ ℂ) - bOp B) := by
  rw [xNorm, snorm, Matrix.sub_mulVec, evec_sub]
  rfl

/-- **The matrix deviation is that of the tensor-product model.** -/
theorem xNorm_eq_tensor (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xNorm ψ A B = (BipartiteModel.tensor ψ).xNorm A B :=
  xNorm_eq_snorm ψ A B

theorem xSqNorm_eq_tensor (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xSqNorm ψ A B = (BipartiteModel.tensor ψ).xSqNorm A B := by
  rw [xSqNorm_eq_sq, xNorm_eq_tensor, BipartiteModel.xSqNorm_eq_sq]

theorem xNorm_nonneg (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    0 ≤ xNorm ψ A B := norm_nonneg _

theorem xSqNorm_nonneg (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    0 ≤ xSqNorm ψ A B := sq_nonneg _

/-- **The cross-party distance** of two families of POVMs, one on each side, relative to a
question distribution: the appendix's `M^x_a ⊗ Id ≃_δ Id ⊗ N^x_a`. -/
def xPovmDist (μ : X → ℝ) (ψ : dA × dB → ℂ) (M : X → POVM C dA) (N : X → POVM C dB) : ℝ :=
  ∑ x, μ x * ∑ c, xSqNorm ψ (((M x).mats c).val) (((N x).mats c).val)

/-- `M^x_a ⊗ Id ≃_δ Id ⊗ N^x_a` on `ψ`, relative to `μ`. -/
def IsXPOVMClose (μ : X → ℝ) (ψ : dA × dB → ℂ) (δ : ℝ) (M : X → POVM C dA)
    (N : X → POVM C dB) : Prop :=
  xPovmDist μ ψ M N ≤ δ

omit [DecidableEq C] in
theorem xPovmDist_eq_tensor (μ : X → ℝ) (ψ : dA × dB → ℂ) (M : X → POVM C dA)
    (N : X → POVM C dB) :
    xPovmDist μ ψ M N =
      (BipartiteModel.tensor ψ).xPovmDist μ (fun x => (M x).toIn) (fun x => (N x).toIn) := by
  simp only [xPovmDist, BipartiteModel.xPovmDist, xSqNorm_eq_tensor, POVM.toIn_op]

/-! ## The cross-party distance of generalized observables

`stateDist_obsOf_le` is the same-side statement (blueprint `lem:qld-povm-to-obs`); the appendix
needs it across the two parties as well, to pass from a two-outcome coarse-graining of a point
measurement to the `±1`-observable it defines. -/

/-- **The cross-party distance** of two families of operators, one on each side. -/
def xStateDist (μ : X → ℝ) (ψ : dA × dB → ℂ) (A : X → Matrix dA dA ℂ)
    (B : X → Matrix dB dB ℂ) : ℝ :=
  ∑ x, μ x * xSqNorm ψ (A x) (B x)

theorem xStateDist_eq_tensor (μ : X → ℝ) (ψ : dA × dB → ℂ) (A : X → Matrix dA dA ℂ)
    (B : X → Matrix dB dB ℂ) :
    xStateDist μ ψ A B = (BipartiteModel.tensor ψ).xStateDist μ A B := by
  simp only [xStateDist, BipartiteModel.xStateDist, xSqNorm_eq_tensor]

omit [DecidableEq C] in
/-- **From POVM elements to generalized observables, across the two parties**: the cross-party
analogue of `stateDist_obsOf_le`, at the same factor `|𝒜|`. -/
theorem xStateDist_obsOf_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (ψ : dA × dB → ℂ)
    (M : X → POVM C dA) (N : X → POVM C dB) (α : C → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) :
    xStateDist μ ψ (obsOf α M) (obsOf α N)
      ≤ (Fintype.card C : ℝ) * xPovmDist μ ψ M N := by
  rw [xStateDist_eq_tensor, xPovmDist_eq_tensor]
  exact (BipartiteModel.tensor ψ).xStateDist_obsOf_le hμ0 (fun x => (M x).toIn)
    (fun x => (N x).toIn) α hα

/-! ## A POVM element is a contraction on the state

`A† A = A² ≤ A` for `0 ≤ A ≤ 1`, so the diagonal terms of the expansion below sum to at most
one. This is the only place positivity of the POVM is used. -/

/-- `A² ≤ A` for a POVM element: `A^{1/2}(1 - A)A^{1/2} ≥ 0`, here through the commuting
product `A * (1 - A)`. -/
theorem POVM.mul_self_le_self (M : POVM A dA) (a : A) :
    ((M.mats a).val) * ((M.mats a).val) ≤ ((M.mats a).val) := by
  set P := ((M.mats a).val) with hP
  have h0 : (0 : Matrix dA dA ℂ) ≤ P := Subtype.coe_le_coe.mpr (M.nonneg a)
  have h1 : (0 : Matrix dA dA ℂ) ≤ 1 - P := sub_nonneg.mpr (M.le_one a)
  have hc : Commute P (1 - P) := by show P * (1 - P) = (1 - P) * P; noncomm_ring
  have hprod : (0 : Matrix dA dA ℂ) ≤ P * (1 - P) := hc.mul_nonneg h0 h1
  have heq : P * ((1 : Matrix dA dA ℂ) - P) = P - P * P := by noncomm_ring
  rw [heq] at hprod
  exact sub_nonneg.mp hprod

omit [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB]
  [DecidableEq dB] in
/-- A difference in the left factor of a Kronecker product splits off. -/
theorem sub_kronecker_right (N P : Matrix dA dA ℂ) (R : Matrix dB dB ℂ) :
    (N - P) ⊗ₖ R = N ⊗ₖ R - P ⊗ₖ R := by
  ext p q
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

/-- `∑_a ‖(A_a ⊗ Id)|ψ⟩‖² ≤ 1` for a POVM on a unit vector. -/
theorem sum_stateSqNorm_le_one {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (M : POVM A dA) :
    ∑ a, stateSqNorm ψ (((M.mats a).val)) ≤ 1 :=
  (BipartiteModel.tensor ψ).sum_stateSqNorm_le_one (norm_evec_eq_one hψ) M.toIn

/-- Bob's version: the first player's in the swapped model. -/
theorem sum_stateSqNormB_le_one {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (N : POVM B dB) :
    ∑ b, ‖stateVecB ψ (((N.mats b).val))‖ ^ 2 ≤ 1 :=
  (BipartiteModel.tensor ψ).swap.sum_stateSqNorm_le_one (norm_evec_eq_one hψ) N.toIn

/-! ## The engine -/

omit [DecidableEq C] in
/-- **From agreement to cross-party closeness.** For any two POVMs with the same outcome set,
the summed cross-party squared deviation is at most twice the disagreement probability
(`BipartiteModel.xSqNorm_sum_le_two_mul` in the tensor-product model). No projectivity, and no
hypothesis beyond `ψ` being a unit vector. -/
theorem xSqNorm_sum_le_two_mul {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (M : POVM C dA) (N : POVM C dB) :
    ∑ c, xSqNorm ψ (((M.mats c).val)) (((N.mats c).val))
      ≤ 2 * (1 - ∑ c, bornProb ψ (((M.mats c).val)) (((N.mats c).val))) := by
  simp only [xSqNorm_eq_tensor, bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).xSqNorm_sum_le_two_mul (norm_evec_eq_one hψ) M.toIn N.toIn

/-! ## The conditional failure of an agreement subtest

The decider of a real test does not *equal* an agreement predicate: it first checks the answer
formats and rejects if they fail, so an ill-formatted pair with agreeing post-processings is
still rejected. What holds, and all that is needed, is the implication **accept implies agree**.
The coarse-grainings are then free to send ill-formatted answers anywhere --- `0` is the usual
choice --- since the test rejects them either way. -/

variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}

omit [Fintype X] [Fintype Y] in
/-- The agreement probability of the coarse-grained POVMs, as a sum over the original outcome
pairs. -/
theorem sum_bornProb_map {x : X} {y : Y} (f : A → C) (g : B → C) :
    ∑ c, bornProb ψ ((((MA x).map f).mats c).val) ((((MB y).map g).mats c).val)
      = ∑ a, ∑ b, (if f a = g b then (1 : ℝ) else 0)
          * bornProb ψ (((MA x).mats a).val) (((MB y).mats b).val) := by
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_bornProb_map (MA x).toIn (MB y).toIn f g

omit [Fintype X] [Fintype Y] [DecidableEq C] [DecidableEq dA] in
/-- Relabelling Bob's outcomes is data processing: a weighted sum over the relabelled outcomes is
the same weighted sum over the original ones, with the weight pulled back. -/
theorem sum_bornProb_mapB {B' : Type*} [Fintype B'] [DecidableEq B'] (EA : Matrix dA dA ℂ)
    (NB : POVM B dB) (φB : B → B') (w : B' → ℝ) :
    ∑ b', w b' * bornProb ψ EA (((NB.map φB).mats b').val)
      = ∑ b, w (φB b) * bornProb ψ EA ((NB.mats b).val) := by
  classical
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_bornProb_mapB EA NB.toIn φB w

omit [Fintype X] [Fintype Y] [DecidableEq C] [DecidableEq dB] in
/-- Relabelling Alice's outcomes is data processing. -/
theorem sum_bornProb_mapA {A' : Type*} [Fintype A'] [DecidableEq A'] (NA : POVM A dA)
    (φA : A → A') (EB : Matrix dB dB ℂ) (w : A' → ℝ) :
    ∑ a', w a' * bornProb ψ (((NA.map φA).mats a').val) EB
      = ∑ a, w (φA a) * bornProb ψ ((NA.mats a).val) EB := by
  classical
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_bornProb_mapA NA.toIn φA EB w

omit [Fintype X] [Fintype Y] [DecidableEq C] in
/-- **Relabelling both players' outcomes is data processing on the Born distribution.** A
weighted sum over the relabelled outcome pairs is the same weighted sum over the original pairs,
with the weights pulled back. This is what says the *value* of a relabelled strategy is at least
the value of the original one whenever the relabelled decider is more permissive. -/
theorem sum_weight_bornProb_map {A' B' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (NA : POVM A dA) (NB : POVM B dB) (φA : A → A') (φB : B → B')
    (w : A' → B' → ℝ) :
    ∑ a', ∑ b', w a' b' * bornProb ψ (((NA.map φA).mats a').val) (((NB.map φB).mats b').val)
      = ∑ a, ∑ b, w (φA a) (φB b) * bornProb ψ ((NA.mats a).val) ((NB.mats b).val) := by
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_weight_bornProb_map NA.toIn NB.toIn φA φB w

/-- **Accept implies agree bounds the disagreement of the coarse-grained POVMs by the
conditional failure.** -/
theorem one_sub_sum_bornProb_le_condFail {x : X} {y : Y} (f : A → C) (g : B → C)
    (hD : ∀ a b, G.D x y a b = true → f a = g b) :
    1 - ∑ c, bornProb ψ ((((MA x).map f).mats c).val) ((((MB y).map g).mats c).val)
      ≤ condFail G ψ MA MB x y := by
  simp only [bornProb_eq_tensor, condFail_eq_tensor]
  exact (BipartiteModel.tensor ψ).one_sub_sum_bornProb_le_condFail
    (MA := fun x => (MA x).toIn) (MB := fun y => (MB y).toIn) f g hD

/-- **The master estimate.** A subtest that accepts only when two post-processings of the answers
agree bounds the cross-party deviation of the coarse-grained POVMs by twice its conditional
failure. Every item of `lem:qld-win` is an instance: name `f` and `g`, check the decider, and
read off the bound. -/
theorem xSqNorm_sum_le_condFail (hψ : star ψ ⬝ᵥ ψ = 1) {x : X} {y : Y} (f : A → C) (g : B → C)
    (hD : ∀ a b, G.D x y a b = true → f a = g b) :
    ∑ c, xSqNorm ψ ((((MA x).map f).mats c).val) ((((MB y).map g).mats c).val)
      ≤ 2 * condFail G ψ MA MB x y := by
  simp only [xSqNorm_eq_tensor, condFail_eq_tensor]
  exact (BipartiteModel.tensor ψ).xSqNorm_sum_le_condFail (MA := fun x => (MA x).toIn)
    (MB := fun y => (MB y).toIn) (norm_evec_eq_one hψ) f g hD

/-! ## The weights of the subtests -/

variable {ε : ℝ}

/-- **The conditional failures of any set of question pairs, weighted by their probabilities,
add up to at most `ε`.** `condFail_le_div` is the one-pair case. -/
theorem sum_mul_condFail_le (hψ : star ψ ⬝ᵥ ψ = 1)
    (hfail : 1 - povmValue G ψ MA MB ≤ ε) (S : Finset (X × Y)) :
    ∑ p ∈ S, G.μ p.1 p.2 * condFail G ψ MA MB p.1 p.2 ≤ ε := by
  simp only [condFail_eq_tensor]
  rw [povmValue_eq_tensor] at hfail
  exact (BipartiteModel.tensor ψ).sum_mul_condFail_le (norm_evec_eq_one hψ) hfail S

/-- **The blueprint's "divided by the probability that the subtest is selected", in the form the
Pauli basis test needs.** An auxiliary weighting `ν` on an index set and a map `q` to question
pairs whose *pushforward* stays below `μ / c` gives `∑_i ν i · condFail (q i) ≤ ε / c`. Unlike
`sum_condFail_le_of_le` this asks nothing of `q`: the subtests of the Pauli basis test are
indexed by the verifier's content, and several contents give the same question pair whenever the
types involved do not read all of it --- a `(Pauli, W)` question reads none of it at all. -/
theorem sum_condFail_le_of_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq X] [DecidableEq Y]
    (hψ : star ψ ⬝ᵥ ψ = 1) (hfail : 1 - povmValue G ψ MA MB ≤ ε) (ν : ι → ℝ)
    (q : ι → X × Y) {c : ℝ} (hc : 0 < c)
    (hpush : ∀ p : X × Y, c * ∑ i ∈ univ.filter fun i => q i = p, ν i ≤ G.μ p.1 p.2) :
    ∑ i, ν i * condFail G ψ MA MB (q i).1 (q i).2 ≤ ε / c := by
  simp only [condFail_eq_tensor]
  rw [povmValue_eq_tensor] at hfail
  exact (BipartiteModel.tensor ψ).sum_condFail_le_of_pushforward (norm_evec_eq_one hψ) hfail ν
    q hc hpush

/-- **The blueprint's "divided by the probability that the subtest is selected".** An auxiliary
distribution `ν` on an index set that injects into the question pairs, with `c · ν i` below the
question probability at each, has `∑_i ν i · condFail ≤ ε / c`: the conditional error of the
subtest, at the cost of its selection probability `c`. -/
theorem sum_condFail_le_of_le {ι : Type*} [Fintype ι]
    (hψ : star ψ ⬝ᵥ ψ = 1) (hfail : 1 - povmValue G ψ MA MB ≤ ε) (ν : ι → ℝ)
    (q : ι → X × Y) (hq : Function.Injective q) {c : ℝ} (hc : 0 < c)
    (hνμ : ∀ i, c * ν i ≤ G.μ (q i).1 (q i).2) :
    ∑ i, ν i * condFail G ψ MA MB (q i).1 (q i).2 ≤ ε / c := by
  simp only [condFail_eq_tensor]
  rw [povmValue_eq_tensor] at hfail
  exact (BipartiteModel.tensor ψ).sum_condFail_le_of_le (norm_evec_eq_one hψ) hfail ν q hq hc
    hνμ

/-! ## Products, and the order reversal

`lem:qld-obs-commutation` needs one algebraic rule on top of the estimate above: if each of two of
Alice's operators is cross-close to one of Bob's, then their *product* is cross-close to the
product of Bob's **in the reverse order**. The reversal is not an accident of bookkeeping; it is
where it comes from. Split

```
AB ⊗ Id - Id ⊗ B'A' = (A ⊗ Id)(B ⊗ Id - Id ⊗ B') + (Id ⊗ B')(A ⊗ Id - Id ⊗ A')
```

--- the second step is legitimate because `A ⊗ Id` and `Id ⊗ B'` commute, and it is that commuting
step that puts `B'` on the *left* of `A'`. Each summand then loses its front factor to a bound on
its operator norm (`BipartiteModel.xNorm_mul_le`, here in the tensor-product model).

This is stated on the unsquared deviation, because the triangle inequality is what the argument
uses; `xSqNorm_mul_le` squares it at the cost of the usual factor two.
-/

section Reversal

variable {ψ : dA × dB → ℂ}

/-- The squared cross-party deviation as a `snorm` on the joint space, which is the form the
chains of the appendix are run in. -/
theorem xSqNorm_eq_snorm_sq (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    xSqNorm ψ A B = snorm ψ ((aOp A : Matrix (dA × dB) (dA × dB) ℂ) - bOp B) ^ 2 := by
  rw [xSqNorm_eq_sq, xNorm_eq_snorm]

/-- The weighted, doubly indexed form of `xSqNorm_eq_snorm_sq`: the shape every item of
`lem:qld-win` is stated in, rewritten for the triangle inequalities on the joint space. -/
theorem sum_weighted_xSqNorm_eq {ι κ : Type*} [Fintype κ] (ψ : dA × dB → ℂ) (w : ι → ℝ)
    (S : Finset ι) (Q : ι → κ → Matrix dA dA ℂ) (R : ι → κ → Matrix dB dB ℂ) :
    ∑ i ∈ S, w i * ∑ o, xSqNorm ψ (Q i o) (R i o)
      = ∑ i ∈ S, w i * ∑ o,
          snorm ψ ((aOp (Q i o) : Matrix (dA × dB) (dA × dB) ℂ) - bOp (R i o)) ^ 2 :=
  Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_congr rfl fun o (_ : o ∈ Finset.univ) => xSqNorm_eq_snorm_sq ψ (Q i o) (R i o)]

/-- The same with the two sides exchanged, for a link the chain traverses backwards. -/
theorem sum_weighted_xSqNorm_eq' {ι κ : Type*} [Fintype κ] (ψ : dA × dB → ℂ) (w : ι → ℝ)
    (S : Finset ι) (Q : ι → κ → Matrix dA dA ℂ) (R : ι → κ → Matrix dB dB ℂ) :
    ∑ i ∈ S, w i * ∑ o, xSqNorm ψ (Q i o) (R i o)
      = ∑ i ∈ S, w i * ∑ o,
          snorm ψ ((bOp (R i o) : Matrix (dA × dB) (dA × dB) ℂ) - aOp (Q i o)) ^ 2 :=
  Finset.sum_congr rfl fun i _ => by
    refine congrArg _ (Finset.sum_congr rfl fun o (_ : o ∈ Finset.univ) => ?_)
    rw [xSqNorm_eq_snorm_sq ψ (Q i o) (R i o), snorm_sub_comm]

omit [DecidableEq dA] in
theorem norm_stateVec_eq_snorm (ψ : dA × dB → ℂ) (A : Matrix dA dA ℂ) :
    ‖stateVec ψ A‖ = snorm ψ (aOp A : Matrix (dA × dB) _ ℂ) := rfl

omit [DecidableEq dB] in
theorem norm_stateVecB_eq_snorm (ψ : dA × dB → ℂ) (B : Matrix dB dB ℂ) :
    ‖stateVecB ψ B‖ = snorm ψ (bOp B : Matrix (dA × dB) _ ℂ) := rfl

/-- **The order-reversal rule.** If `A ⊗ Id` is `K`-boundedly close to `Id ⊗ A'` and `B ⊗ Id` to
`Id ⊗ B'`, then `AB ⊗ Id` is close to `Id ⊗ B'A'`: Bob's factors appear in the opposite order,
and each deviation is paid for by the operator norm of the factor in front of it. -/
theorem xNorm_mul_le {K L : ℝ} (A B : Matrix dA dA ℂ) (A' B' : Matrix dB dB ℂ)
    (hA : Bnd (aOp A : Matrix (dA × dB) _ ℂ) K) (hB' : Bnd (bOp B' : Matrix (dA × dB) _ ℂ) L) :
    xNorm ψ (A * B) (B' * A') ≤ K * xNorm ψ B B' + L * xNorm ψ A A' := by
  simp only [xNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).xNorm_mul_le A B A' B' ((BipartiteModel.bnd_tensor ψ).2 hA)
    ((BipartiteModel.bnd_tensor ψ).2 hB')

/-- The order reversal for contractions, which is how every consumer uses it: POVM elements and
generalized observables are bounded by one on either factor. -/
theorem xNorm_mul_le_one (A B : Matrix dA dA ℂ) (A' B' : Matrix dB dB ℂ)
    (hA : Aᴴ * A ≤ (1 : Matrix dA dA ℂ)) (hB' : B'ᴴ * B' ≤ (1 : Matrix dB dB ℂ)) :
    xNorm ψ (A * B) (B' * A') ≤ xNorm ψ B B' + xNorm ψ A A' := by
  have h := xNorm_mul_le (ψ := ψ) A B A' B' (bnd_aOp hA) (bnd_bOp hB')
  rwa [one_mul, one_mul] at h

/-- The squared form of the order reversal, at the usual cost of a factor two. -/
theorem xSqNorm_mul_le_one (A B : Matrix dA dA ℂ) (A' B' : Matrix dB dB ℂ)
    (hA : Aᴴ * A ≤ (1 : Matrix dA dA ℂ)) (hB' : B'ᴴ * B' ≤ (1 : Matrix dB dB ℂ)) :
    xSqNorm ψ (A * B) (B' * A') ≤ 2 * xSqNorm ψ B B' + 2 * xSqNorm ψ A A' := by
  simp only [xSqNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).xSqNorm_mul_le_one A B A' B'
    ((BipartiteModel.bnd_tensor ψ).2 (bnd_aOp hA)) ((BipartiteModel.bnd_tensor ψ).2 (bnd_bOp hB'))

/-! ### A sum inside a deviation

Pushing a sum inside a deviation costs the number of terms; the appendix's chains need it when a
marginal of a joint measurement replaces the measurement itself. -/

theorem stateSqNorm_sub_comm (ψ : dA × dB → ℂ) (M N : Matrix dA dA ℂ) :
    stateSqNorm ψ (M - N) = stateSqNorm ψ (N - M) :=
  (BipartiteModel.tensor ψ).stateSqNorm_sub_comm M N

theorem norm_stateVecB_sub_comm (ψ : dA × dB → ℂ) (M N : Matrix dB dB ℂ) :
    ‖stateVecB ψ (M - N)‖ = ‖stateVecB ψ (N - M)‖ :=
  (BipartiteModel.tensor ψ).swap.stateNorm_sub_comm M N

omit [DecidableEq dA] in
/-- Pushing a sum inside a deviation costs the number of terms. -/
theorem stateSqNorm_sum_le {κ : Type*} [Fintype κ] (ψ : dA × dB → ℂ) (f : κ → Matrix dA dA ℂ) :
    stateSqNorm ψ (∑ k, f k) ≤ (Fintype.card κ : ℝ) * ∑ k, stateSqNorm ψ (f k) := by
  classical
  exact (BipartiteModel.tensor ψ).stateSqNorm_sum_le f

/-! ### Transferring an anticommutation across the two factors

This is the shape the anticommuting case of `lem:qld-obs-commutation` needs, and it is where the
sign comes from. Suppose `A ⊗ Id ~ Id ⊗ A'` and `B ⊗ Id ~ Id ⊗ B'`. Then

```
AB + BA ⊗ Id = [AB ⊗ Id - Id ⊗ B'A'] + [Id ⊗ (A'B' + B'A')] + [BA ⊗ Id - Id ⊗ A'B']
```

is an identity --- Bob's two products cancel --- and its three summands are, in order: an order
reversal, Bob's own anticommutator, and the other order reversal. So if Bob's two operators
anticommute on the state then Alice's two *anti*commute on it as well: the product picked up a
reversal on the way across and a second one on the way back, and the two reversals do not cancel
because the anticommutator in the middle is a sum, not a difference. -/

/-- **An anticommutation on Bob's side transfers to Alice's**, at the cost of the two cross-party
deviations counted twice each (`BipartiteModel.stateNorm_anticomm_le`). Every operator in sight
is assumed to be a contraction, which is what a `±1`-observable coming from a two-outcome POVM
is. -/
theorem norm_stateVec_anticomm_le (A B : Matrix dA dA ℂ) (A' B' : Matrix dB dB ℂ)
    (hA : Aᴴ * A ≤ (1 : Matrix dA dA ℂ)) (hB : Bᴴ * B ≤ (1 : Matrix dA dA ℂ))
    (hA' : A'ᴴ * A' ≤ (1 : Matrix dB dB ℂ)) (hB' : B'ᴴ * B' ≤ (1 : Matrix dB dB ℂ)) :
    ‖stateVec ψ (A * B + B * A)‖
      ≤ 2 * xNorm ψ A A' + 2 * xNorm ψ B B' + ‖stateVecB ψ (A' * B' + B' * A')‖ := by
  simp only [xNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).stateNorm_anticomm_le A B A' B'
    ((BipartiteModel.tensor ψ).bnd_πA_of_star_mul_self_le hA)
    ((BipartiteModel.tensor ψ).bnd_πA_of_star_mul_self_le hB)
    ((BipartiteModel.tensor ψ).swap.bnd_πA_of_star_mul_self_le hA')
    ((BipartiteModel.tensor ψ).swap.bnd_πA_of_star_mul_self_le hB')

/-! ### Two-outcome observables

A two-outcome POVM's `±1`-observable is the difference of its two elements, which is what
`obsOf sgn` computes; stating it as a difference is what makes the contraction bound of
`POVM.sub_mul_self_le_one` available, and every consumer of the order reversal needs that. -/

/-- The `±1`-observable of a POVM with outcomes in `F_2`. -/
def obs2 {d : Type*} [Fintype d] [DecidableEq d] (P : POVM (ZMod 2) d) : Matrix d d ℂ :=
  ((P.mats 0).val) - ((P.mats 1).val)

omit [Fintype X] in
theorem obsOf_sgn_eq_obs2 (M : X → POVM (ZMod 2) dA) (x : X) :
    obsOf sgn M x = obs2 (M x) := by
  rw [obsOf, obs2, show (univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, sgn_zero, sgn_one]
  module

/-- **The observable of a coarse-grained POVM**, in terms of the original one. -/
theorem obs2_map (P : POVM A dA) (f : A → ZMod 2) :
    obs2 (P.map f) = ∑ x : A, sgn (f x) • ((P.mats x).val) := by
  classical
  have hsplit : ∀ b : ZMod 2, (((P.map f).mats b).val)
      = ∑ x ∈ univ.filter fun x => f x = b, ((P.mats x).val) := fun b =>
    AddSubmonoidClass.coe_finsetSum _ _
  rw [obs2, hsplit, hsplit,
    ← Finset.sum_fiberwise (univ : Finset A) f fun x => sgn (f x) • ((P.mats x).val)]
  rw [show (univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h0 : (∑ x ∈ univ.filter fun x => f x = 0, sgn (f x) • ((P.mats x).val))
      = ∑ x ∈ univ.filter fun x => f x = 0, ((P.mats x).val) :=
    Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2, sgn_zero, one_smul]
  have h1 : (∑ x ∈ univ.filter fun x => f x = 1, sgn (f x) • ((P.mats x).val))
      = -∑ x ∈ univ.filter fun x => f x = 1, ((P.mats x).val) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2, sgn_one, neg_one_smul]
  rw [h0, h1, sub_eq_add_neg]

theorem obs2_conjTranspose {d : Type*} [Fintype d] [DecidableEq d] (P : POVM (ZMod 2) d) :
    (obs2 P)ᴴ = obs2 P := POVM.sub_conjTranspose P 0 1

theorem obs2_mul_self_le_one {d : Type*} [Fintype d] [DecidableEq d] (P : POVM (ZMod 2) d) :
    (obs2 P)ᴴ * obs2 P ≤ (1 : Matrix d d ℂ) := by
  rw [obs2_conjTranspose]
  exact POVM.sub_mul_self_le_one P 0 1

/-! ### The swap, for mixed operators

`norm_stateVecB` says Bob's norm is Alice's norm of the swapped state, but only for an operator
sitting on one factor. The chain below needs it for a *difference* of one operator on each factor,
and the clean statement is at the level of vectors: a Kronecker product applied to the swapped
state is the swap of the exchanged product applied to the state. Everything else follows by
linearity. -/

omit [DecidableEq dA] [DecidableEq dB] in
theorem mulVec_kronecker_swapVec (X : Matrix dB dB ℂ) (Y : Matrix dA dA ℂ)
    (ψ : dA × dB → ℂ) :
    (X ⊗ₖ Y) *ᵥ swapVec ψ = swapVec ((Y ⊗ₖ X) *ᵥ ψ) := by
  classical
  funext p
  obtain ⟨j, i⟩ := p
  show ∑ q : dB × dA, (X ⊗ₖ Y) (j, i) q * swapVec ψ q
      = ∑ q : dA × dB, (Y ⊗ₖ X) (i, j) q * ψ q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  show X j j' * Y i i' * ψ (i', j') = Y i i' * X j j' * ψ (i', j')
  ring

omit [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] in
theorem swapVec_sub (u v : dA × dB → ℂ) :
    swapVec (u - v) = swapVec u - swapVec v := rfl

omit [DecidableEq dA] [DecidableEq dB] in
theorem norm_swapVec (v : dA × dB → ℂ) : ‖evec (swapVec v)‖ = ‖evec v‖ := by
  classical
  rw [evec, evec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm dB dA) _ _ fun _ => rfl

/-- **The swap exchanges the two sides of a cross-party deviation.** -/
theorem snorm_swapVec_aOp_sub_bOp (ψ : dA × dB → ℂ) (X : Matrix dB dB ℂ)
    (Y : Matrix dA dA ℂ) :
    snorm (swapVec ψ) ((aOp X : Matrix (dB × dA) (dB × dA) ℂ) - bOp Y) = xNorm ψ Y X := by
  rw [snorm, Matrix.sub_mulVec, aOp, bOp, mulVec_kronecker_swapVec, mulVec_kronecker_swapVec,
    ← swapVec_sub, norm_swapVec, xNorm_eq_snorm, snorm, Matrix.sub_mulVec, aOp, bOp,
    evec_sub, evec_sub, norm_sub_rev]

omit [DecidableEq dB] in
/-- The same for a single operator on Bob's factor. -/
theorem snorm_swapVec_aOp (ψ : dA × dB → ℂ) (X : Matrix dB dB ℂ) :
    snorm (swapVec ψ) (aOp X : Matrix (dB × dA) (dB × dA) ℂ) = ‖stateVecB ψ X‖ := by
  rw [snorm, aOp, mulVec_kronecker_swapVec, norm_swapVec, norm_stateVecB_eq_snorm, snorm, bOp]

/-! ### The commutator form of the transfer

The same split as `norm_stateVec_anticomm_le`, with the middle term a commutator rather than an
anticommutator: Bob's two products cancel either way. -/

theorem norm_stateVec_comm_le (A B : Matrix dA dA ℂ) (A' B' : Matrix dB dB ℂ)
    (hA : Aᴴ * A ≤ (1 : Matrix dA dA ℂ)) (hB : Bᴴ * B ≤ (1 : Matrix dA dA ℂ))
    (hA' : A'ᴴ * A' ≤ (1 : Matrix dB dB ℂ)) (hB' : B'ᴴ * B' ≤ (1 : Matrix dB dB ℂ)) :
    ‖stateVec ψ (A * B - B * A)‖
      ≤ 2 * xNorm ψ A A' + 2 * xNorm ψ B B' + ‖stateVecB ψ (B' * A' - A' * B')‖ := by
  simp only [xNorm_eq_tensor]
  exact (BipartiteModel.tensor ψ).stateNorm_comm_le A B A' B'
    ((BipartiteModel.tensor ψ).bnd_πA_of_star_mul_self_le hA)
    ((BipartiteModel.tensor ψ).bnd_πA_of_star_mul_self_le hB)
    ((BipartiteModel.tensor ψ).swap.bnd_πA_of_star_mul_self_le hA')
    ((BipartiteModel.tensor ψ).swap.bnd_πA_of_star_mul_self_le hB')

end Reversal

end MIPRE

end

end

/- MIPRE.Foundations.Commutation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The commutation analysis

Blueprint `lem:commutation-analysis` (the paper's, in `games.tex`), and the two facts it runs on.
It is the step that turns *consistency with a joint measurement on the other side* into
*approximate commutation on one side*, and it is the only place in the Pauli appendix where
projectivity of a measurement is genuinely used.

## The shape

Alice has two POVMs `A_b` and `C_c`; Bob has one **projective** measurement `P_{b,c}` whose
outcome is the pair. If each of Alice's is cross-party close to the corresponding marginal of
Bob's, then Alice's two commute on the state:

```
A_b (x) Id ~ Id (x) P_b   and   C_c (x) Id ~ Id (x) P_c    =>    [A_b, C_c] (x) Id ~ 0 .
```

The proof moves both products to the *same* operator on Bob's side, `Id (x) P_{b,c}`, and that is
where projectivity enters: for a projective measurement with a product outcome set the two
marginals commute and multiply to the joint element (`IsPVM.marg_mul_marg`). Nothing else about
`P` is used.

## What the steps need

Each step multiplies a known deviation by an operator *in front*. The fact that lets it is the
paper's `fact:add-a-proj`: if `sum_i F_i^dag F_i <= Id` then `sum_i ||F_i v||^2 <= ||v||^2`, so
putting a family in front of a deviation costs nothing and *adds* its index to the sum. For a
POVM that hypothesis is `A_b^2 <= A_b` and `sum_b A_b = Id`, with no projectivity
(`sum_aOp_conjTranspose_mul_self_le_one`).

The constant is `16 delta`: each side of the commutator reaches `Id (x) P_{b,c}` in two steps
(`4 delta` after one triangle inequality), and the commutator is one more triangle
(`2 * 4 + 2 * 4`). No square root anywhere.

## In a model

The steps are proved for a state model (`StateModel`), with the families in its algebra and the
hypothesis `sum_i F_i^dag F_i <= Id` on the represented operators
(`StateModel.IsColContraction`); the analysis for a bipartite model
(`BipartiteModel.commutation_analysis`), two POVMs in the first player's algebra against a
projective measurement in the second player's. The matrix statements are their instances in the
matrix and tensor-product models.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped ComplexOrder MatrixOrder

-- Every statement here mentions both factors of the joint space, and the two `DecidableEq`s are
-- needed for matrix multiplication on it; omitting them declaration by declaration would be a
-- dozen `omit` lines with no consumer.
set_option linter.unusedSectionVars false

/-! ## The steps in a state model -/

namespace StateModel

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (M : StateModel 𝒞)

/-- **A projective measurement is a column contraction**, with equality. -/
theorem isColContraction_of_isPVMIn {ι : Type*} [Fintype ι] {Q : ι → 𝒞} (h : IsPVMIn Q) :
    M.IsColContraction Q := by
  refine le_of_eq ?_
  have hterm : ∀ i, star (M.π (Q i)) * M.π (Q i) = M.π (Q i) := fun i => by
    rw [← map_star, ← map_mul, h.star_eq, h.idem]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, h.sum_eq_one, map_one]

/-- **A sum of mutually orthogonal projections times arbitrary operators has orthogonal terms.**
The cross terms carry `P i * P j = 0`, so the squared state norm is additive --- exactly, and with
no appeal to the size of the index set. -/
theorem snorm_sq_sum_proj_mul {ι : Type*} [DecidableEq ι] {P : ι → 𝒞}
    (hPsa : ∀ i, star (P i) = P i) (horth : ∀ i j, i ≠ j → P i * P j = 0) (W : ι → 𝒞)
    (s : Finset ι) :
    M.snorm (∑ i ∈ s, P i * W i) ^ 2 = ∑ i ∈ s, M.snorm (P i * W i) ^ 2 := by
  rw [M.snorm_sq_eq_qform, star_sum, Finset.sum_mul, M.qform_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, M.qform_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji => ?_,
    M.snorm_sq_eq_qform]
  rw [star_mul, hPsa,
    show star (W i) * P i * (P j * W j) = star (W i) * (P i * P j) * W j by noncomm_ring,
    horth i j (Ne.symm hji), mul_zero, zero_mul, M.qform_zero]

/-- **`lem:cool-closeness-fact`, in its partition form.** A projective measurement `A` that is
`δ`-close to a family `B` stays `δ`-close to it after multiplying each element by `A`'s own
element and summing over the fibres of an outcome map, simultaneously over all the fibres:
projectivity kills the cross terms inside a fibre (`snorm_sq_sum_proj_mul`), and each `A i` is a
contraction. -/
theorem sum_snorm_sq_cool {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : ι → 𝒞} (hA : IsPVMIn A) (B : ι → 𝒞) (f : ι → κ) :
    ∑ k : κ, M.snorm (∑ i ∈ univ.filter fun i => f i = k, (A i - A i * B i)) ^ 2
      ≤ ∑ i, M.snorm (A i - B i) ^ 2 := by
  have hterm : ∀ i, A i - A i * B i = A i * (A i - B i) := fun i => by
    rw [mul_sub, hA.idem]
  have hfib : ∀ k : κ, M.snorm (∑ i ∈ univ.filter fun i => f i = k, (A i - A i * B i)) ^ 2
      = ∑ i ∈ univ.filter fun i => f i = k, M.snorm (A i * (A i - B i)) ^ 2 := by
    intro k
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ.filter fun i => f i = k) => hterm i]
    exact M.snorm_sq_sum_proj_mul hA.star_eq (fun i j hij => hA.orthogonal hij) _ _
  rw [Finset.sum_congr rfl fun k (_ : k ∈ univ) => hfib k]
  refine le_trans (le_of_eq (Finset.sum_fiberwise (univ : Finset ι) f
    fun i => M.snorm (A i * (A i - B i)) ^ 2)) (Finset.sum_le_sum fun i _ => ?_)
  have h := M.snorm_mul_le (M.bnd_one_of_isStarProjection (hA.isStarProjection i)) (A i - B i)
  rw [one_mul] at h
  exact pow_le_pow_left₀ (M.snorm_nonneg _) h 2

/-- The weighted three-term triangle inequality, over a set of questions: the shape every item
of `lem:qld-win` is stated in. -/
theorem sum_weighted_snorm_sq_triangle3 {ι κ : Type*} [Fintype κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (P Q R T : ι → κ → 𝒞) :
    ∑ i ∈ S, w i * ∑ o, M.snorm (P i o - T i o) ^ 2
      ≤ 3 * ∑ i ∈ S, w i * ∑ o, M.snorm (P i o - Q i o) ^ 2
        + 3 * ∑ i ∈ S, w i * ∑ o, M.snorm (Q i o - R i o) ^ 2
        + 3 * ∑ i ∈ S, w i * ∑ o, M.snorm (R i o - T i o) ^ 2 := by
  have hstep : ∀ i ∈ S, w i * ∑ o, M.snorm (P i o - T i o) ^ 2
      ≤ 3 * (w i * ∑ o, M.snorm (P i o - Q i o) ^ 2)
        + 3 * (w i * ∑ o, M.snorm (Q i o - R i o) ^ 2)
        + 3 * (w i * ∑ o, M.snorm (R i o - T i o) ^ 2) := by
    intro i _
    have h := M.sum_snorm_sq_triangle3 univ (P i) (Q i) (R i) (T i)
    nlinarith [hw i]
  refine le_trans (Finset.sum_le_sum hstep) (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]

section Analysis

variable {B C : Type*} [Fintype B] [Fintype C] {δ : ℝ}

/-- Putting a family in front, with the front index in the first component of the pair. -/
theorem sum_prod_snorm_sq_mul_le_fst (F : B → 𝒞) (hF : M.IsColContraction F) (T : C → 𝒞) :
    ∑ p : B × C, M.snorm (F p.1 * T p.2) ^ 2 ≤ ∑ c, M.snorm (T c) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_le_sum fun c _ => M.sum_snorm_sq_mul_le F hF (T c)

/-- Putting a family in front, with the front index in the second component. -/
theorem sum_prod_snorm_sq_mul_le_snd (F : C → 𝒞) (hF : M.IsColContraction F) (T : B → 𝒞) :
    ∑ p : B × C, M.snorm (F p.2 * T p.1) ^ 2 ≤ ∑ b, M.snorm (T b) ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun b _ => M.sum_snorm_sq_mul_le F hF (T b)

/-- **The commutation analysis, in one algebra.** `alpha` and `gamma` are the two families that
are to commute; `betaB`, `betaC` are what they are respectively close to, and `betaBC` is the
joint operator both products reach. -/
theorem commutation_analysis_abstract (alpha : B → 𝒞) (gamma : C → 𝒞) (betaB : B → 𝒞)
    (betaC : C → 𝒞) (betaBC : B × C → 𝒞)
    (halpha : M.IsColContraction alpha) (hgamma : M.IsColContraction gamma)
    (hbetaB : M.IsColContraction betaB) (hbetaC : M.IsColContraction betaC)
    (hcomm : ∀ b c, alpha b * betaC c = betaC c * alpha b)
    (hcomm' : ∀ b c, gamma c * betaB b = betaB b * gamma c)
    (hmul : ∀ b c, betaC c * betaB b = betaBC (b, c))
    (hmul' : ∀ b c, betaB b * betaC c = betaBC (b, c))
    (hA : ∑ b, M.snorm (alpha b - betaB b) ^ 2 ≤ δ)
    (hC : ∑ c, M.snorm (gamma c - betaC c) ^ 2 ≤ δ) :
    ∑ p : B × C, M.snorm (alpha p.1 * gamma p.2 - gamma p.2 * alpha p.1) ^ 2 ≤ 16 * δ := by
  -- `alpha_b gamma_c` reaches `betaBC` in two steps
  have s1 : ∑ p : B × C, M.snorm (alpha p.1 * gamma p.2 - alpha p.1 * betaC p.2) ^ 2 ≤ δ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      (le_trans (M.sum_prod_snorm_sq_mul_le_fst alpha halpha
        (fun c => gamma c - betaC c)) hC)
    rw [mul_sub]
  have s2 : ∑ p : B × C, M.snorm (alpha p.1 * betaC p.2 - betaBC p) ^ 2 ≤ δ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      (le_trans (M.sum_prod_snorm_sq_mul_le_snd betaC hbetaC
        (fun b => alpha b - betaB b)) hA)
    rw [mul_sub, ← hcomm p.1 p.2, hmul p.1 p.2]
  have h1 : ∑ p : B × C, M.snorm (alpha p.1 * gamma p.2 - betaBC p) ^ 2 ≤ 4 * δ := by
    refine le_trans (M.sum_snorm_sq_triangle univ _ (fun p => alpha p.1 * betaC p.2) _) ?_
    linarith
  -- `gamma_c alpha_b` reaches the same operator
  have s3 : ∑ p : B × C, M.snorm (gamma p.2 * alpha p.1 - gamma p.2 * betaB p.1) ^ 2 ≤ δ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      (le_trans (M.sum_prod_snorm_sq_mul_le_snd gamma hgamma
        (fun b => alpha b - betaB b)) hA)
    rw [mul_sub]
  have s4 : ∑ p : B × C, M.snorm (gamma p.2 * betaB p.1 - betaBC p) ^ 2 ≤ δ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      (le_trans (M.sum_prod_snorm_sq_mul_le_fst betaB hbetaB
        (fun c => gamma c - betaC c)) hC)
    rw [mul_sub, ← hcomm' p.1 p.2, hmul' p.1 p.2]
  have h2 : ∑ p : B × C, M.snorm (gamma p.2 * alpha p.1 - betaBC p) ^ 2 ≤ 4 * δ := by
    refine le_trans (M.sum_snorm_sq_triangle univ _ (fun p => gamma p.2 * betaB p.1) _) ?_
    linarith
  have h2' : ∑ p : B × C, M.snorm (betaBC p - gamma p.2 * alpha p.1) ^ 2 ≤ 4 * δ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h2
    rw [M.snorm_sub_comm]
  refine le_trans (M.sum_snorm_sq_triangle univ _ betaBC _) ?_
  linarith

end Analysis

end StateModel

/-! ## The analysis in a bipartite model -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- **Replacing the first player's operator by a nearby one on its own side**, inside a
cross-party deviation: one triangle inequality, at the usual cost of a factor two. -/
theorem sum_xSqNorm_le_of_two_step {κ : Type*} [Fintype κ] (Q Q' : κ → 𝒜) (R : κ → ℬ)
    {a b : ℝ} (h1 : ∑ o, M.stateSqNorm (Q o - Q' o) ≤ a)
    (h2 : ∑ o, M.xSqNorm (Q' o) (R o) ≤ b) :
    ∑ o, M.xSqNorm (Q o) (R o) ≤ 2 * a + 2 * b := by
  have hkey := M.sum_snorm_sq_triangle univ (fun o => M.πA (Q o)) (fun o => M.πA (Q' o))
    (fun o => M.πB (R o))
  have e2 : ∑ o, M.snorm (M.πA (Q o) - M.πA (Q' o)) ^ 2 = ∑ o, M.stateSqNorm (Q o - Q' o) :=
    Finset.sum_congr rfl fun o _ => by
      show _ = M.snorm (M.πA (Q o - Q' o)) ^ 2
      rw [map_sub]
  have h2' : ∑ o, M.snorm (M.πA (Q' o) - M.πB (R o)) ^ 2 ≤ b := h2
  rw [e2] at hkey
  show ∑ o, M.snorm (M.πA (Q o) - M.πB (R o)) ^ 2 ≤ 2 * a + 2 * b
  linarith

/-- **A POVM of the first player is a column contraction** on the Hilbert space: `t² ≤ t` for
each element, on the represented operator, and the elements sum to one. No projectivity. -/
theorem isColContraction_πA [PartialOrder 𝒜] [StarOrderedRing 𝒜] {ι : Type*} [Fintype ι]
    (P : POVMIn ι 𝒜) : M.IsColContraction fun i => M.πA (P.op i) := by
  have hterm : ∀ i, star (M.π (M.πA (P.op i))) * M.π (M.πA (P.op i)) ≤ M.π (M.πA (P.op i)) :=
    fun i => by
      rw [(IsSelfAdjoint.of_nonneg (M.π_πA_nonneg (P.op_nonneg i))).star_eq]
      exact Op.mul_self_le_self (M.π_πA_nonneg (P.op_nonneg i)) (M.π_πA_le_one (P.op_le_one i))
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [← map_sum, ← map_sum, P.sum_op, map_one, map_one]

/-- **The commutation analysis** (`lem:commutation-analysis`) in a bipartite model: two POVMs of
the first player, each cross-party close to the corresponding marginal of one **projective**
measurement of the second player, commute on the state at `16 δ`. -/
theorem commutation_analysis [PartialOrder 𝒜] [StarOrderedRing 𝒜] {B C : Type*} [Fintype B]
    [Fintype C] {A : POVMIn B 𝒜} {Cm : POVMIn C 𝒜} {P : B × C → ℬ} (hP : IsPVMIn P) {δ : ℝ}
    (hA : ∑ b, M.xSqNorm (A.op b) (∑ c, P (b, c)) ≤ δ)
    (hC : ∑ c, M.xSqNorm (Cm.op c) (∑ b, P (b, c)) ≤ δ) :
    ∑ p : B × C, M.stateSqNorm (A.op p.1 * Cm.op p.2 - Cm.op p.2 * A.op p.1) ≤ 16 * δ := by
  have h := M.commutation_analysis_abstract (fun b => M.πA (A.op b)) (fun c => M.πA (Cm.op c))
    (fun b => M.πB (∑ c, P (b, c))) (fun c => M.πB (∑ b, P (b, c))) (fun p => M.πB (P p))
    (M.isColContraction_πA A) (M.isColContraction_πA Cm)
    (M.isColContraction_of_isPVMIn (hP.marg_left.map M.πB))
    (M.isColContraction_of_isPVMIn (hP.marg_right.map M.πB))
    (fun b c => (M.commute _ _).eq) (fun b c => (M.commute _ _).eq)
    (fun b c => by rw [← map_mul, hP.marg_mul_marg b c])
    (fun b c => by rw [← map_mul, hP.marg_mul_marg' b c])
    hA hC
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h
  show M.snorm (M.πA (A.op p.1 * Cm.op p.2 - Cm.op p.2 * A.op p.1)) ^ 2 = _
  rw [map_sub, map_mul, map_mul]

end BipartiteModel

/-! ## The quadratic form is monotone -/

section Qform

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem qform_nonneg_of_nonneg (v : N → ℂ) {Z : Matrix N N ℂ}
    (hZ : (0 : Matrix N N ℂ) ≤ Z) : 0 ≤ qform v Z := by
  rw [qform_eq_mat]
  exact (StateModel.mat v).qform_nonneg_of_nonneg hZ

theorem qform_le_of_le (v : N → ℂ) {X Y : Matrix N N ℂ} (h : X ≤ Y) :
    qform v X ≤ qform v Y := by
  rw [qform_eq_mat, qform_eq_mat]
  exact (StateModel.mat v).qform_mono h

end Qform

/-! ## Adding an operator in front

`fact:add-a-proj`. Stated on the norm rather than on a distance, because that is the form both
uses need: the family in front contributes its own index to the sum, and the deviation it is
applied to does not change. -/

section AddInFront

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **A family of operators with `sum_i F_i^dag F_i <= Id` costs nothing in front.** -/
theorem sum_snorm_sq_mul_le {ι : Type*} [Fintype ι] (v : N → ℂ)
    (F : ι → Matrix N N ℂ) (hF : ∑ i, (F i)ᴴ * F i ≤ (1 : Matrix N N ℂ))
    (M : Matrix N N ℂ) :
    ∑ i, snorm v (F i * M) ^ 2 ≤ snorm v M ^ 2 :=
  (StateModel.mat v).sum_snorm_sq_mul_le_of_le F hF M

/-- **A contraction in front costs nothing.** The one-operator case of `sum_snorm_sq_mul_le`. -/
theorem snorm_sq_mul_le_of_contraction (v : N → ℂ) {P : Matrix N N ℂ}
    (hP : Pᴴ * P ≤ (1 : Matrix N N ℂ)) (M : Matrix N N ℂ) :
    snorm v (P * M) ^ 2 ≤ snorm v M ^ 2 :=
  (StateModel.mat v).snorm_sq_mul_le_of_contraction hP M

/-- **A sum of mutually orthogonal projections times arbitrary operators has orthogonal terms.**
The cross terms carry `P i * P j = 0`, so the squared state norm is additive --- exactly, and with
no appeal to the size of the index set. -/
theorem snorm_sq_sum_proj_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (v : N → ℂ)
    {P : ι → Matrix N N ℂ} (hPsa : ∀ i, (P i)ᴴ = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (W : ι → Matrix N N ℂ) (s : Finset ι) :
    snorm v (∑ i ∈ s, P i * W i) ^ 2 = ∑ i ∈ s, snorm v (P i * W i) ^ 2 :=
  (StateModel.mat v).snorm_sq_sum_proj_mul hPsa horth W s

/-- **`lem:cool-closeness-fact`, in its partition form.** A projective measurement `A` that is
`delta`-close to a family `B` stays `delta`-close to it after multiplying each element by `A`'s own
element and summing over the fibres of an outcome map --- *simultaneously* over all the fibres,
which is what the consumers need: the single-subset form applied to the `q` fibres of an outcome
map one at a time would cost a factor `q`. -/
theorem sum_snorm_sq_cool {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : N → ℂ) {A : ι → Matrix N N ℂ} (hA : IsPVM A) (B : ι → Matrix N N ℂ) (f : ι → κ) :
    ∑ k : κ, snorm v (∑ i ∈ univ.filter fun i => f i = k, (A i - A i * B i)) ^ 2
      ≤ ∑ i, snorm v (A i - B i) ^ 2 :=
  (StateModel.mat v).sum_snorm_sq_cool hA.toIn B f

/-- The triangle inequality for a family of deviations, at the usual cost of a factor two. -/
theorem sum_snorm_sq_triangle' {ι : Type*} [Fintype ι] (v : N → ℂ)
    (P Q R : ι → Matrix N N ℂ) :
    ∑ i, snorm v (P i - R i) ^ 2
      ≤ 2 * ∑ i, snorm v (P i - Q i) ^ 2 + 2 * ∑ i, snorm v (Q i - R i) ^ 2 :=
  (StateModel.mat v).sum_snorm_sq_triangle univ P Q R

/-- The three-term triangle inequality for a family of deviations. -/
theorem sum_snorm_sq_triangle3 {κ : Type*} [Fintype κ] (v : N → ℂ)
    (P Q R T : κ → Matrix N N ℂ) :
    ∑ o, snorm v (P o - T o) ^ 2
      ≤ 3 * ∑ o, snorm v (P o - Q o) ^ 2 + 3 * ∑ o, snorm v (Q o - R o) ^ 2
        + 3 * ∑ o, snorm v (R o - T o) ^ 2 :=
  (StateModel.mat v).sum_snorm_sq_triangle3 univ P Q R T

/-- The weighted form, over a set of questions: the shape every item of `lem:qld-win` is stated
in. -/
theorem sum_weighted_snorm_sq_triangle3 {ι κ : Type*} [Fintype κ] (v : N → ℂ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (P Q R T : ι → κ → Matrix N N ℂ) :
    ∑ i ∈ S, w i * ∑ o, snorm v (P i o - T i o) ^ 2
      ≤ 3 * ∑ i ∈ S, w i * ∑ o, snorm v (P i o - Q i o) ^ 2
        + 3 * ∑ i ∈ S, w i * ∑ o, snorm v (Q i o - R i o) ^ 2
        + 3 * ∑ i ∈ S, w i * ∑ o, snorm v (R i o - T i o) ^ 2 :=
  (StateModel.mat v).sum_weighted_snorm_sq_triangle3 hw S P Q R T

end AddInFront

/-! ## A projective measurement is a POVM -/

/-- **A projective measurement, as a POVM.** The same bridge as
`ProjectiveMeasurement.toPOVM`, for the bare-family form `IsPVM` that the rigidity arguments
produce. -/
def IsPVM.toPOVM {n Λ : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ]
    {P : Λ → Matrix n n ℂ} (h : IsPVM P) : POVM Λ n where
  mats a := ⟨P a, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, h.isSelfAdjoint]⟩
  nonneg a := Subtype.coe_le_coe.mp (h.nonneg a)
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h.sum_eq_one

@[simp] theorem IsPVM.toPOVM_mats {n Λ : Type*} [Fintype n] [DecidableEq n] [Fintype Λ]
    [DecidableEq Λ] {P : Λ → Matrix n n ℂ} (h : IsPVM P) (a : Λ) :
    ((h.toPOVM.mats a).val) = P a := rfl

/-! ## Replacing one side of a cross-party deviation -/

section TwoStep

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **Replacing Alice's operator by a nearby one on her own factor**, inside a cross-party
deviation: one triangle inequality, at the usual cost of a factor two. -/
theorem sum_xSqNorm_le_of_two_step {κ : Type*} [Fintype κ] {ψ : dA × dB → ℂ}
    (Q Q' : κ → Matrix dA dA ℂ) (R : κ → Matrix dB dB ℂ) {a b : ℝ}
    (h1 : ∑ o, stateSqNorm ψ (Q o - Q' o) ≤ a) (h2 : ∑ o, xSqNorm ψ (Q' o) (R o) ≤ b) :
    ∑ o, xSqNorm ψ (Q o) (R o) ≤ 2 * a + 2 * b := by
  simp only [xSqNorm_eq_tensor] at h2 ⊢
  exact (BipartiteModel.tensor ψ).sum_xSqNorm_le_of_two_step Q Q' R h1 h2

end TwoStep

/-! ## Marginals of a coarse-grained POVM -/

section MapMarginal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **The marginal of a jointly coarse-grained POVM is the coarse-graining of one component.**
`sum_c (M.map (f, g))_{b,c} = (M.map f)_b`: the fibres of `(f, g)` over `{b} x C` partition the
fibre of `f` over `b`. -/
theorem POVM.sum_mats_map_prod {ι B C : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (M : POVM ι d) (f : ι → B) (g : ι → C) (b : B) :
    ∑ c, (((M.map fun a => (f a, g a)).mats (b, c)).val) = (((M.map f).mats b).val) :=
  M.toIn.sum_op_map_prod f g b

/-- The other marginal. -/
theorem POVM.sum_mats_map_prod' {ι B C : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (M : POVM ι d) (f : ι → B) (g : ι → C) (c : C) :
    ∑ b, (((M.map fun a => (f a, g a)).mats (b, c)).val) = (((M.map g).mats c).val) :=
  M.toIn.sum_op_map_prod' f g c

end MapMarginal

/-! ## The two hypotheses of the steps, for the operators they are applied to -/

section Families

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

theorem aOp_mono {X Y : Matrix dA dA ℂ} (h : X ≤ Y) :
    (aOp X : Matrix (dA × dB) _ ℂ) ≤ aOp Y := by
  rw [← sub_nonneg, ← aOp_sub]
  exact aOp_nonneg (sub_nonneg.mpr h)

theorem bOp_mono {X Y : Matrix dB dB ℂ} (h : X ≤ Y) :
    (bOp X : Matrix (dA × dB) _ ℂ) ≤ bOp Y := by
  rw [← sub_nonneg, ← bOp_sub]
  exact bOp_nonneg (sub_nonneg.mpr h)

theorem bOp_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix dB dB ℂ) :
    bOp (∑ i ∈ s, f i) = ∑ i ∈ s, (bOp (f i) : Matrix (dA × dB) _ ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, bOp, Matrix.kronecker_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, bOp_add, ih, Finset.sum_insert hi]

/-- **A POVM on Alice's factor satisfies the hypothesis of `sum_snorm_sq_mul_le`.** No
projectivity: `A^dag A = A^2 <= A` and the elements sum to one. -/
theorem sum_aOp_conjTranspose_mul_self_le_one {ι : Type*} [Fintype ι] (A : POVM ι dA) :
    ∑ i, ((aOp ((A.mats i).val) : Matrix (dA × dB) _ ℂ))ᴴ * aOp ((A.mats i).val)
      ≤ (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  have hterm : ∀ i : ι, ((aOp ((A.mats i).val) : Matrix (dA × dB) _ ℂ))ᴴ
      * aOp ((A.mats i).val) = aOp ((A.mats i).val * (A.mats i).val) := by
    intro i
    rw [aOp_conjTranspose, ← aOp_mul, ← Matrix.star_eq_conjTranspose, (A.mats i).2]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← aOp_sum,
    ← aOp_one (HA := dA) (HB := dB)]
  refine aOp_mono ?_
  rw [← POVM.sum_val A]
  exact Finset.sum_le_sum fun i _ => POVM.mul_self_le_self A i

/-- Bob's version. -/
theorem sum_bOp_conjTranspose_mul_self_le_one {ι : Type*} [Fintype ι] (B : POVM ι dB) :
    ∑ i, ((bOp ((B.mats i).val) : Matrix (dA × dB) _ ℂ))ᴴ * bOp ((B.mats i).val)
      ≤ (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  have hterm : ∀ i : ι, ((bOp ((B.mats i).val) : Matrix (dA × dB) _ ℂ))ᴴ
      * bOp ((B.mats i).val) = bOp ((B.mats i).val * (B.mats i).val) := by
    intro i
    rw [bOp_conjTranspose, ← bOp_mul, ← Matrix.star_eq_conjTranspose, (B.mats i).2]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← bOp_sum,
    ← bOp_one (HA := dA) (HB := dB)]
  refine bOp_mono ?_
  rw [← POVM.sum_val B]
  exact Finset.sum_le_sum fun i _ => POVM.mul_self_le_self B i

/-- A projective family on Bob's factor satisfies the hypothesis of `sum_snorm_sq_mul_le` with
equality. -/
theorem sum_bOp_conjTranspose_mul_self_of_isPVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Matrix dB dB ℂ} (h : IsPVM Q) :
    ∑ i, ((bOp (Q i) : Matrix (dA × dB) (dA × dB) ℂ))ᴴ * bOp (Q i)
      = (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  have hterm : ∀ i : ι, ((bOp (Q i) : Matrix (dA × dB) (dA × dB) ℂ))ᴴ * bOp (Q i)
      = bOp (Q i) := by
    intro i
    rw [bOp_conjTranspose, ← bOp_mul, h.isSelfAdjoint, h.idem]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← bOp_sum, h.sum_eq_one, bOp_one]

end Families

/-! ## The marginals of a projective measurement with a product outcome set -/

section Marginals

variable {N B C : Type*} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- **The two marginals of a projective measurement multiply to the joint element.** This is the
whole use of projectivity in the commutation analysis: the off-diagonal terms of the product
vanish by `IsPVM.orthogonal`, and the surviving one is idempotent. -/
theorem IsPVM.marg_mul_marg {P : B × C → Matrix N N ℂ} (h : IsPVM P) (b : B) (c : C) :
    (∑ b', P (b', c)) * (∑ c', P (b, c')) = P (b, c) :=
  h.toIn.marg_mul_marg b c

/-- The marginal over `C`, as the coarse-graining of `P` that forgets the second outcome. -/
theorem IsPVM.sum_marg_left {P : B × C → Matrix N N ℂ} (h : IsPVM P) :
    ∑ b, (∑ c, P (b, c)) = 1 :=
  h.toIn.sum_marg_left

theorem IsPVM.sum_marg_right {P : B × C → Matrix N N ℂ} (h : IsPVM P) :
    ∑ c, (∑ b, P (b, c)) = 1 :=
  h.toIn.sum_marg_right

/-- The marginal of a projective measurement with a product outcome set is projective. -/
theorem IsPVM.marg_left {P : B × C → Matrix N N ℂ} (h : IsPVM P) :
    IsPVM fun b => ∑ c, P (b, c) :=
  h.toIn.marg_left.toIsPVM

theorem IsPVM.marg_right {P : B × C → Matrix N N ℂ} (h : IsPVM P) :
    IsPVM fun c => ∑ b, P (b, c) :=
  h.toIn.marg_right.toIsPVM

/-- The other order. -/
theorem IsPVM.marg_mul_marg' {P : B × C → Matrix N N ℂ} (h : IsPVM P) (b : B) (c : C) :
    (∑ c', P (b, c')) * (∑ b', P (b', c)) = P (b, c) :=
  h.toIn.marg_mul_marg' b c

end Marginals

/-! ## The analysis

Stated for abstract families in one algebra --- the two parties enter only through the
hypotheses `hcomm`, `hcomm'` (the factors commute) and `hmul`, `hmul'` (Bob's two marginals
multiply to the joint element). That keeps the algebra in a single type, and `commutation_analysis`
below is the instance where the families are `aOp` and `bOp` of a POVM and a projective
measurement, through `BipartiteModel.commutation_analysis` in the tensor-product model. -/

section Analysis

variable {N : Type*} [Fintype N] [DecidableEq N] {B C : Type*} [Fintype B] [Fintype C]
  {v : N → ℂ} {δ : ℝ}

/-- Putting a family in front, with the front index in the first component of the pair. -/
theorem sum_prod_snorm_sq_mul_le_fst (v : N → ℂ)
    (F : B → Matrix N N ℂ) (hF : ∑ b, (F b)ᴴ * F b ≤ (1 : Matrix N N ℂ))
    (M : C → Matrix N N ℂ) :
    ∑ p : B × C, snorm v (F p.1 * M p.2) ^ 2 ≤ ∑ c, snorm v (M c) ^ 2 :=
  (StateModel.mat v).sum_prod_snorm_sq_mul_le_fst F ((StateModel.mat v).isColContraction_of_le hF)
    M

/-- Putting a family in front, with the front index in the second component. -/
theorem sum_prod_snorm_sq_mul_le_snd (v : N → ℂ)
    (F : C → Matrix N N ℂ) (hF : ∑ c, (F c)ᴴ * F c ≤ (1 : Matrix N N ℂ))
    (M : B → Matrix N N ℂ) :
    ∑ p : B × C, snorm v (F p.2 * M p.1) ^ 2 ≤ ∑ b, snorm v (M b) ^ 2 :=
  (StateModel.mat v).sum_prod_snorm_sq_mul_le_snd F ((StateModel.mat v).isColContraction_of_le hF)
    M

/-- **The commutation analysis, in one algebra**: `StateModel.commutation_analysis_abstract` in
the matrix model. -/
theorem commutation_analysis_abstract (v : N → ℂ)
    (alpha : B → Matrix N N ℂ) (gamma : C → Matrix N N ℂ)
    (betaB : B → Matrix N N ℂ) (betaC : C → Matrix N N ℂ)
    (betaBC : B × C → Matrix N N ℂ)
    (halpha : ∑ b, (alpha b)ᴴ * alpha b ≤ (1 : Matrix N N ℂ))
    (hgamma : ∑ c, (gamma c)ᴴ * gamma c ≤ (1 : Matrix N N ℂ))
    (hbetaB : ∑ b, (betaB b)ᴴ * betaB b ≤ (1 : Matrix N N ℂ))
    (hbetaC : ∑ c, (betaC c)ᴴ * betaC c ≤ (1 : Matrix N N ℂ))
    (hcomm : ∀ b c, alpha b * betaC c = betaC c * alpha b)
    (hcomm' : ∀ b c, gamma c * betaB b = betaB b * gamma c)
    (hmul : ∀ b c, betaC c * betaB b = betaBC (b, c))
    (hmul' : ∀ b c, betaB b * betaC c = betaBC (b, c))
    (hA : ∑ b, snorm v (alpha b - betaB b) ^ 2 ≤ δ)
    (hC : ∑ c, snorm v (gamma c - betaC c) ^ 2 ≤ δ) :
    ∑ p : B × C, snorm v (alpha p.1 * gamma p.2 - gamma p.2 * alpha p.1) ^ 2 ≤ 16 * δ :=
  (StateModel.mat v).commutation_analysis_abstract alpha gamma betaB betaC betaBC
    ((StateModel.mat v).isColContraction_of_le halpha)
    ((StateModel.mat v).isColContraction_of_le hgamma)
    ((StateModel.mat v).isColContraction_of_le hbetaB)
    ((StateModel.mat v).isColContraction_of_le hbetaC) hcomm hcomm' hmul hmul' hA hC

end Analysis

/-! ## The instance: a POVM pair on Alice against a projective measurement on Bob -/

section Instance

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- **The commutation analysis** (`lem:commutation-analysis`). Two POVMs on Alice's factor, each
cross-party close to the corresponding marginal of one **projective** measurement on Bob's,
commute on the state at `16 delta`. -/
theorem commutation_analysis {ψ : dA × dB → ℂ} {A : POVM B dA} {Cm : POVM C dA}
    {P : B × C → Matrix dB dB ℂ} (hP : IsPVM P) {δ : ℝ}
    (hA : ∑ b, snorm ψ ((aOp ((A.mats b).val) : Matrix (dA × dB) (dA × dB) ℂ)
        - bOp (∑ c, P (b, c))) ^ 2 ≤ δ)
    (hC : ∑ c, snorm ψ ((aOp ((Cm.mats c).val) : Matrix (dA × dB) (dA × dB) ℂ)
        - bOp (∑ b, P (b, c))) ^ 2 ≤ δ) :
    ∑ p : B × C, snorm ψ ((aOp ((A.mats p.1).val) : Matrix (dA × dB) (dA × dB) ℂ)
          * aOp ((Cm.mats p.2).val)
        - (aOp ((Cm.mats p.2).val) : Matrix (dA × dB) (dA × dB) ℂ)
          * aOp ((A.mats p.1).val)) ^ 2 ≤ 16 * δ := by
  have h := (BipartiteModel.tensor ψ).commutation_analysis (A := A.toIn) (Cm := Cm.toIn)
    hP.toIn hA hC
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h
  show _ = snorm ψ (aOp ((A.mats p.1).val * (Cm.mats p.2).val
    - (Cm.mats p.2).val * (A.mats p.1).val) : Matrix (dA × dB) (dA × dB) ℂ) ^ 2
  rw [aOp_sub, aOp_mul, aOp_mul]

/-- The commutator form, with the difference inside a single `aOp`. -/
theorem commutation_analysis_aOp {ψ : dA × dB → ℂ} {A : POVM B dA} {Cm : POVM C dA}
    {P : B × C → Matrix dB dB ℂ} (hP : IsPVM P) {δ : ℝ}
    (hA : ∑ b, snorm ψ ((aOp ((A.mats b).val) : Matrix (dA × dB) (dA × dB) ℂ)
        - bOp (∑ c, P (b, c))) ^ 2 ≤ δ)
    (hC : ∑ c, snorm ψ ((aOp ((Cm.mats c).val) : Matrix (dA × dB) (dA × dB) ℂ)
        - bOp (∑ b, P (b, c))) ^ 2 ≤ δ) :
    ∑ p : B × C, snorm ψ (aOp ((A.mats p.1).val * (Cm.mats p.2).val
        - (Cm.mats p.2).val * (A.mats p.1).val) : Matrix (dA × dB) (dA × dB) ℂ) ^ 2
      ≤ 16 * δ := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (commutation_analysis hP hA hC)
  rw [aOp_sub, aOp_mul, aOp_mul]

/-! ### From the POVM elements to the observables

The last step of the paper's commuting case: expanding a two-outcome observable as `Id - 2 M_1`,
the commutator of two such observables is **exactly** four times the commutator of the two
`M_1`'s, because the identity commutes with everything. So the transfer costs a factor `16` in the
squared norm and no approximation at all. -/

theorem obs2_commutator_eq {d : Type*} [Fintype d] [DecidableEq d]
    (A : POVM (ZMod 2) d) (Cm : POVM (ZMod 2) d) :
    obs2 A * obs2 Cm - obs2 Cm * obs2 A
      = (4 : ℂ) • (((A.mats 1).val) * ((Cm.mats 1).val)
        - ((Cm.mats 1).val) * ((A.mats 1).val)) := by
  have hA : ((A.mats 0).val) = 1 - ((A.mats 1).val) := by
    have h := POVM.sum_val A
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    linear_combination (norm := module) h
  have hC : ((Cm.mats 0).val) = 1 - ((Cm.mats 1).val) := by
    have h := POVM.sum_val Cm
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    linear_combination (norm := module) h
  rw [obs2, obs2, hA, hC]
  noncomm_ring
  module

end Instance

end MIPRE

end

end


