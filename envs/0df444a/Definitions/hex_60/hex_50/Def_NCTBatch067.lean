-- Prove2me | Definitions.hex_60.hex_50.Def_NCTBatch067
-- name    : NCTBatch067
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:10.070243+00:00
-- url     : https://prove2.me/theorems/605087a4-2153-525c-ab3f-a3388db79c22
-- title:
--   State-dependent distance and register reindexing
-- statement:
--   A bipartite state induces a distance between operators and measurements. Reindexing the finite registers preserves the induced probabilities. The resulting identities relate concrete strategies to the common bipartite model.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CommutingModel.lean
--   Companion modules in the same revision include MIPRE.Foundations.StateDistance, MIPRE.Foundations.RegisterReindex.

import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_f7.hex_3b.Def_NCTBatch062
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_0f.hex_a5.Def_NCTBatch063

/- MIPRE.Foundations.StateDistance -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The state-dependent distance on a bipartite state

Every soundness argument in the Pauli basis test's appendix compares operators in the distance

`A^x ≈_δ B^x` ⟺ `𝔼_{x ∼ μ} ⟨ψ| (A^x - B^x)† (A^x - B^x) |ψ⟩ ≤ δ`,

where the operators act on **Alice's factor** of a bipartite state `|ψ⟩ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. That
is not the distance `MIPRE/Foundations/Distances.lean` defines: `povmDistance` and
`IsPOVMClose` use the normalized Hilbert--Schmidt norm, which is the *tracial* — synchronous —
specialization, and `MIPRE/Foundations/Closeness.lean` says so in its own docstring. This file
is the state-dependent one, and it is what blueprint `def:state-distance` names.

Two deliberate departures from the paper's `qld-prelim.tex`:

* **no `O(·)` inside the definition.** The paper writes `≤ O(δ)`; here the relation is
  `stateDist μ ψ A B ≤ δ` and the constants appear in the lemmas that produce them. That is
  stronger, not weaker: `stateSqNorm_avg_le` preserves `δ` exactly and `povm_to_obs` gives
  exactly `|𝒜| · δ`.
* **answer-indexed families as well.** The paper's `≈_δ` is for operators indexed by questions
  but not answers; the applications also need the form summed over a common outcome set
  (`cor:ortho-from-consistency` concludes `P_a ⊗ Id ≈ Q_a ⊗ Id`). Both are here, the second as
  `povmStateDist`.

## Implementation

`stateVec ψ A = (A ⊗ Id)|ψ⟩`, carried in `EuclideanSpace ℂ (dA × dB)` so that the triangle
inequality and `‖c • v‖ = ‖c‖‖v‖` are Mathlib's rather than rebuilt. The bridge to the
blueprint's quadratic-form spelling is `stateSqNorm_eq`, which is the only place the Kronecker
adjoint is used.

## In a bipartite model

The norm, the distances and the two closeness lemmas are stated for any bipartite model
(`MIPRE/Foundations/BipartiteModel.lean`) with the first player's operators in its algebra, and
the matrix ones are their instances in the tensor-product model (`stateNorm_eq_tensor`,
`stateDist_eq_tensor`, `povmStateDist_eq_tensor`). What stays about matrices is the vector
`stateVec` itself and the factor swap, which a model does not need: its second player's norm is
`‖πB b ψ‖`, by the same definition.
-/

namespace MIPRE

open Finset Matrix Kronecker

/-! ## The state norm and distance in a bipartite model -/

namespace BipartiteModel

open scoped InnerProductSpace

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- `‖πA a ψ‖`: the norm of the first player's operator on the state. -/
noncomputable def stateNorm (a : 𝒜) : ℝ := M.snorm (M.πA a)

/-- `⟨ψ| πA(a† a) |ψ⟩`, the squared state-dependent norm. -/
noncomputable def stateSqNorm (a : 𝒜) : ℝ := M.stateNorm a ^ 2

/-- **The squared norm is the quadratic form of `a† a`.** -/
theorem stateSqNorm_eq (a : 𝒜) : M.stateSqNorm a = M.qform (M.πA (star a * a)) := by
  rw [stateSqNorm, stateNorm, M.snorm_sq_eq_qform, map_mul, map_star]

/-- **The squared norm is the quadratic form of `a† a`, as a complex number**: the inner product
is real. -/
theorem inner_stateSqNorm (a : 𝒜) :
    ⟪M.ψ, M.π (M.πA (star a * a)) M.ψ⟫_ℂ = (M.stateSqNorm a : ℂ) := by
  rw [map_mul, map_star, map_mul, map_star]
  show ⟪M.ψ, (star (M.π (M.πA a))) (M.π (M.πA a) M.ψ)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, stateSqNorm, stateNorm, StateModel.snorm, Op.snorm]
  push_cast
  rfl

theorem stateNorm_nonneg (a : 𝒜) : 0 ≤ M.stateNorm a := M.snorm_nonneg _

theorem stateSqNorm_nonneg (a : 𝒜) : 0 ≤ M.stateSqNorm a := sq_nonneg _

theorem sqrt_stateSqNorm (a : 𝒜) : Real.sqrt (M.stateSqNorm a) = M.stateNorm a :=
  Real.sqrt_sq (M.stateNorm_nonneg a)

theorem stateNorm_smul (c : ℂ) (a : 𝒜) : M.stateNorm (c • a) = ‖c‖ * M.stateNorm a := by
  rw [stateNorm, stateNorm, map_smul]
  exact M.snorm_smul c _

theorem stateNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝒜) :
    M.stateNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, M.stateNorm (f i) := by
  rw [stateNorm, map_sum]
  exact M.snorm_sum_le s _

/-- **The inner product of the two players' vectors** is the quadratic form of their product,
for a self-adjoint first operator. -/
theorem inner_πA_πB {q : 𝒜} (hq : star q = q) (r : ℬ) :
    ⟪M.π (M.πA q) M.ψ, M.π (M.πB r) M.ψ⟫_ℂ = ⟪M.ψ, M.π (M.πA q * M.πB r) M.ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star M.π, ← map_star M.πA, hq, map_mul]
  rfl

variable {X : Type*} [Fintype X]

/-- **The state-dependent distance** of two families of the first player's operators, relative
to a question distribution `μ`: blueprint `def:state-distance`. -/
noncomputable def stateDist (μ : X → ℝ) (A B : X → 𝒜) : ℝ :=
  ∑ x, μ x * M.stateSqNorm (A x - B x)

theorem stateDist_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A B : X → 𝒜) :
    0 ≤ M.stateDist μ A B :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (M.stateSqNorm_nonneg _)

section POVMs

variable [PartialOrder 𝒜] {A : Type*} [Fintype A]

/-- **The same distance for families indexed by answers as well.** -/
noncomputable def povmStateDist (μ : X → ℝ) (MA NA : X → POVMIn A 𝒜) : ℝ :=
  ∑ x, μ x * ∑ a, M.stateSqNorm ((MA x).op a - (NA x).op a)

/-- **From POVM elements to generalized observables**, blueprint `lem:qld-povm-to-obs`: the
weighting costs a factor `|𝒜|`, from Cauchy--Schwarz over the outcome set. -/
theorem stateDist_obsOf_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (MA NA : X → POVMIn A 𝒜)
    (α : A → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) :
    M.stateDist μ (fun x => pvmObs (MA x).op α) (fun x => pvmObs (NA x).op α)
      ≤ (Fintype.card A : ℝ) * M.povmStateDist μ MA NA := by
  classical
  rw [povmStateDist, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_comm ((Fintype.card A : ℝ)) (μ x), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hμ0 x)
  have hsub : pvmObs (MA x).op α - pvmObs (NA x).op α
      = ∑ a, α a • ((MA x).op a - (NA x).op a) := by
    rw [pvmObs, pvmObs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm
  have htri : M.stateNorm (pvmObs (MA x).op α - pvmObs (NA x).op α)
      ≤ ∑ a, M.stateNorm ((MA x).op a - (NA x).op a) := by
    rw [hsub]
    refine (M.stateNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [M.stateNorm_smul]
    calc ‖α a‖ * M.stateNorm _ ≤ 1 * M.stateNorm _ :=
          mul_le_mul_of_nonneg_right (hα a) (M.stateNorm_nonneg _)
      _ = M.stateNorm _ := one_mul _
  calc M.stateSqNorm (pvmObs (MA x).op α - pvmObs (NA x).op α)
      ≤ (∑ a, M.stateNorm ((MA x).op a - (NA x).op a)) ^ 2 :=
        pow_le_pow_left₀ (M.stateNorm_nonneg _) htri 2
    _ ≤ (Fintype.card A : ℝ) * ∑ a, M.stateNorm ((MA x).op a - (NA x).op a) ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ (fun a => M.stateNorm_nonneg _)
    _ = (Fintype.card A : ℝ) * ∑ a, M.stateSqNorm ((MA x).op a - (NA x).op a) := rfl

end POVMs

/-- **Averaging preserves closeness**, blueprint `lem:qld-averaging`. -/
theorem stateSqNorm_avg_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (A B : X → 𝒜) (α : X → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) :
    M.stateSqNorm ((∑ x, ((μ x : ℂ) * α x) • A x) - ∑ x, ((μ x : ℂ) * α x) • B x)
      ≤ M.stateDist μ A B := by
  classical
  have hsub : (∑ x, ((μ x : ℂ) * α x) • A x) - (∑ x, ((μ x : ℂ) * α x) • B x)
      = ∑ x, ((μ x : ℂ) * α x) • (A x - B x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (smul_sub _ _ _).symm
  have htri : M.stateNorm (∑ x, ((μ x : ℂ) * α x) • (A x - B x))
      ≤ ∑ x, μ x * M.stateNorm (A x - B x) := by
    refine (M.stateNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [M.stateNorm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (M.stateNorm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ0 x)]
    calc μ x * ‖α x‖ ≤ μ x * 1 := mul_le_mul_of_nonneg_left (hα x) (hμ0 x)
      _ = μ x := mul_one _
  have hjensen : ∑ x, μ x * M.stateNorm (A x - B x) ≤ Real.sqrt (M.stateDist μ A B) := by
    have h := sum_mul_sqrt_le (Finset.univ : Finset X) μ
      (fun x => M.stateSqNorm (A x - B x)) hμ0 (fun x => M.stateSqNorm_nonneg _)
    rw [hμ1, Real.sqrt_one, one_mul] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
    rw [M.sqrt_stateSqNorm]
  have hd : 0 ≤ M.stateDist μ A B := M.stateDist_nonneg hμ0 A B
  rw [hsub]
  calc M.stateSqNorm (∑ x, ((μ x : ℂ) * α x) • (A x - B x))
      ≤ Real.sqrt (M.stateDist μ A B) ^ 2 :=
        pow_le_pow_left₀ (M.stateNorm_nonneg _) (htri.trans hjensen) 2
    _ = M.stateDist μ A B := Real.sq_sqrt hd

end BipartiteModel

variable {X : Type*} [Fintype X]
variable {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dB]

/-! ## The vector `(A ⊗ Id)|ψ⟩` -/

/-- `(M ⊗ Id)|ψ⟩`, as a vector of `EuclideanSpace ℂ (dA × dB)`. -/
noncomputable def stateVec (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    EuclideanSpace ℂ (dA × dB) :=
  WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix dB dB ℂ)) *ᵥ ψ)

@[simp] theorem stateVec_add (ψ : dA × dB → ℂ) (M N : Matrix dA dA ℂ) :
    stateVec ψ (M + N) = stateVec ψ M + stateVec ψ N := by
  show WithLp.toLp 2 _ = WithLp.toLp 2 _ + WithLp.toLp 2 _
  rw [Matrix.add_kronecker, Matrix.add_mulVec]
  rfl

@[simp] theorem stateVec_smul (ψ : dA × dB → ℂ) (c : ℂ) (M : Matrix dA dA ℂ) :
    stateVec ψ (c • M) = c • stateVec ψ M := by
  show WithLp.toLp 2 _ = c • WithLp.toLp 2 _
  rw [Matrix.smul_kronecker, Matrix.smul_mulVec]
  rfl

@[simp] theorem stateVec_zero (ψ : dA × dB → ℂ) :
    stateVec ψ (0 : Matrix dA dA ℂ) = 0 := by
  show WithLp.toLp 2 _ = 0
  rw [Matrix.zero_kronecker, Matrix.zero_mulVec]
  rfl

@[simp] theorem stateVec_neg (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    stateVec ψ (-M) = -stateVec ψ M := by
  have h : stateVec ψ M + stateVec ψ (-M) = 0 := by
    rw [← stateVec_add, add_neg_cancel, stateVec_zero]
  linear_combination (norm := module) h

@[simp] theorem stateVec_sub (ψ : dA × dB → ℂ) (M N : Matrix dA dA ℂ) :
    stateVec ψ (M - N) = stateVec ψ M - stateVec ψ N := by
  rw [sub_eq_add_neg, stateVec_add, stateVec_neg, sub_eq_add_neg]

theorem stateVec_sum {ι : Type*} (ψ : dA × dB → ℂ) (s : Finset ι) (f : ι → Matrix dA dA ℂ) :
    stateVec ψ (∑ i ∈ s, f i) = ∑ i ∈ s, stateVec ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, stateVec_add, ih, Finset.sum_insert hi]

/-! ## The norm, and the distance -/

/-- `‖(M ⊗ Id)|ψ⟩‖`. -/
noncomputable def stateNorm (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) : ℝ := ‖stateVec ψ M‖

/-- `⟨ψ| M† M ⊗ Id |ψ⟩`, the squared state-dependent norm. -/
noncomputable def stateSqNorm (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) : ℝ := stateNorm ψ M ^ 2

/-- **The matrix state norm is that of the tensor-product model.** -/
theorem stateNorm_eq_tensor [DecidableEq dA] (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    stateNorm ψ M = (BipartiteModel.tensor ψ).stateNorm M :=
  rfl

theorem stateSqNorm_eq_tensor [DecidableEq dA] (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    stateSqNorm ψ M = (BipartiteModel.tensor ψ).stateSqNorm M :=
  rfl

/-- **The squared norm is the blueprint's quadratic form**, as a complex number:
`⟨ψ| M† M ⊗ Id |ψ⟩` is real and equal to `stateSqNorm ψ M`. It is what makes the Lean definition
and `def:state-distance`'s spelling the same object rather than informally the same. The complex
form is what a positivity hypothesis on a linear functional wants. -/
theorem quadForm_eq (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    star ψ ⬝ᵥ ((((Mᴴ * M) ⊗ₖ (1 : Matrix dB dB ℂ))) *ᵥ ψ) = (stateSqNorm ψ M : ℂ) := by
  classical
  rw [stateSqNorm_eq_tensor, ← (BipartiteModel.tensor ψ).inner_stateSqNorm M]
  show _ = (((Mᴴ * M) ⊗ₖ (1 : Matrix dB dB ℂ)) *ᵥ ψ) ⬝ᵥ star ψ
  rw [dotProduct_comm]

/-- The real form of `quadForm_eq`, which is how `def:state-distance` is written. -/
theorem stateSqNorm_eq (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) :
    stateSqNorm ψ M
      = (star ψ ⬝ᵥ ((((Mᴴ * M) ⊗ₖ (1 : Matrix dB dB ℂ))) *ᵥ ψ)).re := by
  rw [quadForm_eq, Complex.ofReal_re]

theorem stateSqNorm_nonneg (ψ : dA × dB → ℂ) (M : Matrix dA dA ℂ) : 0 ≤ stateSqNorm ψ M := by
  classical
  exact (BipartiteModel.tensor ψ).stateSqNorm_nonneg M

/-- **The state-dependent distance** of two families of operators on Alice's factor, relative to
a question distribution `μ` and the state `ψ`: blueprint `def:state-distance`. -/
noncomputable def stateDist (μ : X → ℝ) (ψ : dA × dB → ℂ) (A B : X → Matrix dA dA ℂ) : ℝ :=
  ∑ x, μ x * stateSqNorm ψ (A x - B x)

/-- `A ≈_δ B` on `ψ`, relative to `μ`. -/
def IsStateClose (μ : X → ℝ) (ψ : dA × dB → ℂ) (δ : ℝ) (A B : X → Matrix dA dA ℂ) : Prop :=
  stateDist μ ψ A B ≤ δ

theorem stateDist_eq_tensor [DecidableEq dA] (μ : X → ℝ) (ψ : dA × dB → ℂ)
    (A B : X → Matrix dA dA ℂ) :
    stateDist μ ψ A B = (BipartiteModel.tensor ψ).stateDist μ A B :=
  rfl

section POVMs

open scoped MatrixOrder

variable {A : Type*} [Fintype A] [DecidableEq A] [DecidableEq dA]

/-- **The same distance for families indexed by answers as well**, which is the form the
consistency statements take: the outcome sum is inside the question average. -/
noncomputable def povmStateDist (μ : X → ℝ) (ψ : dA × dB → ℂ) (M N : X → POVM A dA) : ℝ :=
  ∑ x, μ x * ∑ a, stateSqNorm ψ (((M x).mats a).val - ((N x).mats a).val)

/-- `M_a ≈_δ N_a` on `ψ`, relative to `μ`. -/
def IsPOVMStateClose (μ : X → ℝ) (ψ : dA × dB → ℂ) (δ : ℝ) (M N : X → POVM A dA) : Prop :=
  povmStateDist μ ψ M N ≤ δ

omit [DecidableEq A] in
theorem povmStateDist_eq_tensor (μ : X → ℝ) (ψ : dA × dB → ℂ) (M N : X → POVM A dA) :
    povmStateDist μ ψ M N =
      (BipartiteModel.tensor ψ).povmStateDist μ (fun x => (M x).toIn) (fun x => (N x).toIn) :=
  rfl

/-! ## The two closeness lemmas of the appendix's preliminaries -/

/-- The generalized observable of a POVM family and a weighting of the outcomes:
`A^x = ∑_a α_a A^x_a`. -/
noncomputable def obsOf (α : A → ℂ) (M : X → POVM A dA) (x : X) : Matrix dA dA ℂ :=
  ∑ a, α a • ((M x).mats a).val

omit [DecidableEq A] in
/-- **From POVM elements to generalized observables**, blueprint `lem:qld-povm-to-obs`: the
weighting costs a factor `|𝒜|`, from Cauchy--Schwarz over the outcome set. The paper asks the
weights to be of unit modulus; `‖α a‖ ≤ 1` is all the proof uses. -/
theorem stateDist_obsOf_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (ψ : dA × dB → ℂ)
    (M N : X → POVM A dA) (α : A → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) :
    stateDist μ ψ (obsOf α M) (obsOf α N)
      ≤ (Fintype.card A : ℝ) * povmStateDist μ ψ M N :=
  (BipartiteModel.tensor ψ).stateDist_obsOf_le hμ0 (fun x => (M x).toIn) (fun x => (N x).toIn)
    α hα

end POVMs

/-! ## Bob's factor, by the swap

`cor:ortho-from-consistency` compares `(Q_a ⊗ Id)|ψ⟩` against `(Id ⊗ R_a)|ψ⟩`, so it needs the
vectors of the *other* factor too. Rather than duplicate the calculus above, observe that Bob's
factor is Alice's factor of the swapped state: `swapVec` exchanges the two tensor factors, and
`norm_stateVecB` identifies the two norms. Every lemma proved above then applies on Bob's side
with `dA` and `dB` exchanged. -/

section Swap

variable [DecidableEq dA]

/-- `|ψ⟩` with its two tensor factors exchanged. -/
def swapVec (ψ : dA × dB → ℂ) : dB × dA → ℂ := fun p => ψ p.swap

/-- `(Id ⊗ N)|ψ⟩`, as a vector of `EuclideanSpace ℂ (dA × dB)`: the `stateVec` of Bob's
factor. -/
noncomputable def stateVecB (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) :
    EuclideanSpace ℂ (dA × dB) :=
  WithLp.toLp 2 (((1 : Matrix dA dA ℂ) ⊗ₖ N) *ᵥ ψ)

omit [DecidableEq dB] in
theorem stateVecB_entry (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) (i : dA) (j : dB) :
    (((1 : Matrix dA dA ℂ) ⊗ₖ N) *ᵥ ψ) (i, j) = ∑ l, N j l * ψ (i, l) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_eq, mul_comm]

/-- **Bob's norm is the first player's norm in the swapped tensor-product model.** -/
theorem norm_stateVecB_eq_tensor (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) :
    ‖stateVecB ψ N‖ = (BipartiteModel.tensor ψ).swap.stateNorm N :=
  rfl

theorem normSq_stateVecB_eq_tensor (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) :
    ‖stateVecB ψ N‖ ^ 2 = (BipartiteModel.tensor ψ).swap.stateSqNorm N :=
  rfl

omit [DecidableEq dB] in
@[simp] theorem stateVecB_smul (ψ : dA × dB → ℂ) (c : ℂ) (N : Matrix dB dB ℂ) :
    stateVecB ψ (c • N) = c • stateVecB ψ N := by
  show WithLp.toLp 2 _ = c • WithLp.toLp 2 _
  rw [Matrix.kronecker_smul, Matrix.smul_mulVec]
  rfl

omit [DecidableEq dB] in
theorem stateVecB_sum {ι : Type*} (ψ : dA × dB → ℂ) (t : Finset ι) (f : ι → Matrix dB dB ℂ) :
    stateVecB ψ (∑ i ∈ t, f i) = ∑ i ∈ t, stateVecB ψ (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [stateVecB]
  | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, stateVecB, stateVecB, stateVecB,
        Matrix.kronecker_add, Matrix.add_mulVec]
      rfl

omit [DecidableEq dB] in
theorem stateVec_swapVec_entry (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) (i : dA) (j : dB) :
    ((N ⊗ₖ (1 : Matrix dA dA ℂ)) *ᵥ swapVec ψ) (j, i) = ∑ l, N j l * ψ (i, l) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, swapVec, mul_ite,
    Finset.sum_ite_eq]

omit [DecidableEq dB] in
/-- **Bob's norm is Alice's norm of the swapped state.** -/
theorem norm_stateVecB (ψ : dA × dB → ℂ) (N : Matrix dB dB ℂ) :
    ‖stateVecB ψ N‖ = stateNorm (swapVec ψ) N := by
  classical
  rw [stateNorm, stateVecB, stateVec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm dA dB) _ _ fun p => ?_
  obtain ⟨i, j⟩ := p
  show ‖(((1 : Matrix dA dA ℂ) ⊗ₖ N) *ᵥ ψ) (i, j)‖ ^ 2
      = ‖((N ⊗ₖ (1 : Matrix dA dA ℂ)) *ᵥ swapVec ψ) (j, i)‖ ^ 2
  rw [stateVecB_entry, stateVec_swapVec_entry]

/-- The inner product of the two factors' vectors is the blueprint's `⟨ψ| Q ⊗ R |ψ⟩`, for
self-adjoint `Q`: the inner product of the two players' vectors in the tensor-product model. -/
theorem inner_stateVec_stateVecB (ψ : dA × dB → ℂ) {Q : Matrix dA dA ℂ} (hQ : Qᴴ = Q)
    (R : Matrix dB dB ℂ) :
    inner ℂ (stateVec ψ Q) (stateVecB ψ R) = star ψ ⬝ᵥ ((Q ⊗ₖ R) *ᵥ ψ) := by
  have h := (BipartiteModel.tensor ψ).inner_πA_πB (q := Q) hQ R
  refine h.trans ?_
  show ((aOp Q * bOp R) *ᵥ ψ) ⬝ᵥ star ψ = _
  rw [aOp, bOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, dotProduct_comm]

omit [DecidableEq dB] [DecidableEq dA] in
/-- The swap is a reindexing, so it preserves the norm of the state. -/
theorem swapVec_dotProduct (ψ : dA × dB → ℂ) :
    star (swapVec ψ) ⬝ᵥ swapVec ψ = star ψ ⬝ᵥ ψ :=
  (Fintype.sum_equiv (Equiv.prodComm dA dB) _ _ fun _ => rfl).symm

end Swap

/-- **Averaging preserves closeness**, blueprint `lem:qld-averaging`: a weighted average with
weights of modulus at most one is no further apart than the families are. Triangle inequality,
then Jensen for the square root (`sum_mul_sqrt_le`). -/
theorem stateSqNorm_avg_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (ψ : dA × dB → ℂ) (A B : X → Matrix dA dA ℂ) (α : X → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) :
    stateSqNorm ψ ((∑ x, ((μ x : ℂ) * α x) • A x) - ∑ x, ((μ x : ℂ) * α x) • B x)
      ≤ stateDist μ ψ A B := by
  classical
  exact (BipartiteModel.tensor ψ).stateSqNorm_avg_le hμ0 hμ1 A B α hα

end MIPRE

end

/- MIPRE.Foundations.RegisterReindex -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Reindexing the registers of a bipartite strategy

`TensorProductStrategy` (blueprint `def:tensor-strategy`) fixes the two players' registers to be
`Fin dA` and `Fin dB`, and every soundness theorem proved through the vendored developments ---
`MIPRE.LIDT.Adapter.clSoundness_ldc_one_deltaCL` in particular --- takes and returns its
strategies in that form. The rigidity arguments of `MIPRE.QLD`, on the other hand, build their
states and measurements on *structured* registers: a strategy's own space tensored with ancillas
such as `(dA × Anc F m) × (F × F)`, where the block structure is what the proofs compute with. A
strategy in that form has a value (`povmValue`), but it is not a `TensorProductStrategy`, and
nothing in the repository turned one into the other. This file is that bridge.

Everything transports along an equivalence `e : d ≃ d'` of a register:

* `reindexStarAlgEquiv e` is `Matrix.reindex e e` as a star-algebra equivalence, so that
  `ProjectiveMeasurement.map` moves projective measurement families across it;
* `POVM.reindex e` moves POVMs, and commutes with the relabelling `POVM.map`
  (`POVM.map_reindex`) and with `ProjectiveMeasurement.toPOVM`
  (`ProjectiveMeasurement.toPOVM_map_reindex`);
* `reindexVec eA eB` moves a bipartite state, and the Born rule is invariant
  (`quadForm_reindex`, `bornProb_reindex`), hence so are `povmValue` (`povmValue_reindex`) and
  `inconsistency` (`inconsistency_reindex`).

`TensorProductStrategy.ofProjective` then packages a projective strategy on arbitrary finite
registers as a `TensorProductStrategy` on `Fin (card dA) × Fin (card dB)`, with
`TensorProductStrategy.value_ofProjective` identifying its value with the `povmValue` of the
original; `TensorProductStrategy.ofPVM` is the same for measurements given as POVM families with
`IsPVM` proofs, the form the rigidity arguments produce. A consumer applies a soundness theorem to
the packaged strategy and reads the conclusion back through `inconsistency_reindex` and the
`reindex` lemmas: `MIPRE.Background.LIDT.Adapter.Registers` does exactly that for the seeded
low individual degree test.
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder

/-! ## The matrix algebra of a reindexed register -/

section StarAlgEquiv

variable {d d' : Type*} [Fintype d] [Fintype d'] [DecidableEq d] [DecidableEq d']

/-- `Matrix.reindex e e` as a star-algebra equivalence of the two matrix algebras. -/
def reindexStarAlgEquiv (e : d ≃ d') : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d' d' ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) fun M => by
    simp [Matrix.star_eq_conjTranspose]

@[simp] theorem reindexStarAlgEquiv_apply (e : d ≃ d') (M : Matrix d d ℂ) :
    reindexStarAlgEquiv e M = Matrix.reindex e e M := rfl

end StarAlgEquiv

/-! ## Reindexing POVMs and projective measurement families -/

section POVM

variable {A : Type*} [Fintype A]
variable {d d' : Type*} [Fintype d] [Fintype d'] [DecidableEq d] [DecidableEq d']

/-- Reindex a POVM along an equivalence of its register. -/
def POVM.reindex (e : d ≃ d') (M : POVM A d) : POVM A d' where
  mats a := ⟨Matrix.reindex e e (M.mats a).val, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      ← Matrix.star_eq_conjTranspose, selfAdjoint.mem_iff.mp (M.mats a).prop]⟩
  nonneg a := by
    have h : (Matrix.reindex e e (M.mats a).val).PosSemidef := by
      rw [Matrix.reindex_apply]
      exact (M.posSemidef a).submatrix _
    exact Subtype.coe_le_coe.mp (Matrix.nonneg_iff_posSemidef.mpr h)
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ a, Matrix.reindex e e (M.mats a).val = 1
    have h : ∑ a, Matrix.reindex e e (M.mats a).val
        = Matrix.reindex e e (∑ a, (M.mats a).val) :=
      (map_sum (Matrix.reindexLinearEquiv ℂ ℂ e e) _ _).symm
    rw [h, POVM.sum_val, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

@[simp] theorem POVM.reindex_mats (e : d ≃ d') (M : POVM A d) (a : A) :
    ((M.reindex e).mats a).val = Matrix.reindex e e (M.mats a).val := rfl

/-- Reindexing back and forth is the identity, in the other order. -/
theorem POVM.reindex_symm_reindex (e : d ≃ d') (M : POVM A d') :
    (M.reindex e.symm).reindex e = M :=
  POVM.ext' fun a => by
    rw [POVM.reindex_mats, POVM.reindex_mats, ← Matrix.reindex_symm, Equiv.apply_symm_apply]

/-- Reindexing the register commutes with relabelling the outcomes. -/
theorem POVM.map_reindex {B : Type*} [Fintype B] [DecidableEq B] (e : d ≃ d') (f : A → B)
    (M : POVM A d) : (M.map f).reindex e = (M.reindex e).map f :=
  POVM.ext' fun b => by
    rw [POVM.reindex_mats, POVM.map_mats, POVM.map_mats]
    simp only [POVM.reindex_mats]
    exact map_sum (Matrix.reindexLinearEquiv ℂ ℂ e e) _ _

/-- The POVM of a projective measurement family transported along `reindexStarAlgEquiv e`
is the reindexed POVM. -/
theorem ProjectiveMeasurement.toPOVM_map_reindex {X : Type*} [Fintype X] (e : d ≃ d')
    (P : ProjectiveMeasurement X A (Matrix d d ℂ)) (x : X) :
    (P.map (reindexStarAlgEquiv e)).toPOVM x = (P.toPOVM x).reindex e :=
  POVM.ext' fun _ => rfl

/-- A family of POVMs whose elements are projective, as a `ProjectiveMeasurement`. This is the
form the rigidity arguments produce their measurements in (`IsPVM` on the bare matrices), and
`TensorProductStrategy` consumes the bundled form. -/
def ProjectiveMeasurement.ofIsPVM {X : Type*} (M : X → POVM A d)
    (h : ∀ x, IsPVM fun a => ((M x).mats a).val) :
    ProjectiveMeasurement X A (Matrix d d ℂ) where
  M x a := ((M x).mats a).val
  selfAdjoint x a := by rw [Matrix.star_eq_conjTranspose]; exact (h x).isSelfAdjoint a
  projective x a := (h x).idem a
  normalized x := (h x).sum_eq_one

@[simp] theorem ProjectiveMeasurement.toPOVM_ofIsPVM {X : Type*} [Fintype X] (M : X → POVM A d)
    (h : ∀ x, IsPVM fun a => ((M x).mats a).val) (x : X) :
    (ProjectiveMeasurement.ofIsPVM M h).toPOVM x = M x :=
  POVM.ext' fun _ => rfl

end POVM

/-! ## Reindexing a bipartite state, and the invariance of the Born rule -/

section State

variable {dA dB dA' dB' : Type*}

/-- Reindex a bipartite state along equivalences of the two registers. -/
def reindexVec (eA : dA ≃ dA') (eB : dB ≃ dB') (ψ : dA × dB → ℂ) : dA' × dB' → ℂ :=
  ψ ∘ (Equiv.prodCongr eA eB).symm

/-- The Kronecker product of two reindexed matrices is the reindexing of the Kronecker product
along the product equivalence. -/
theorem reindex_kronecker_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (M : Matrix dA dA ℂ)
    (N : Matrix dB dB ℂ) :
    Matrix.reindex eA eA M ⊗ₖ Matrix.reindex eB eB N
      = Matrix.reindex (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) (M ⊗ₖ N) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply]

variable [Fintype dA] [Fintype dB] [Fintype dA'] [Fintype dB']

/-- **The Born rule is invariant under reindexing.** -/
theorem quadForm_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (ψ : dA × dB → ℂ)
    (M : Matrix dA dA ℂ) (N : Matrix dB dB ℂ) :
    star (reindexVec eA eB ψ) ⬝ᵥ
        ((Matrix.reindex eA eA M ⊗ₖ Matrix.reindex eB eB N) *ᵥ reindexVec eA eB ψ)
      = star ψ ⬝ᵥ ((M ⊗ₖ N) *ᵥ ψ) := by
  set E := Equiv.prodCongr eA eB with hE
  rw [reindex_kronecker_reindex, reindexVec, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hcomp : (ψ ∘ E.symm) ∘ E.symm.symm = ψ := by
    rw [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [hcomp]
  show ∑ p, star ψ (E.symm p) * ((M ⊗ₖ N) *ᵥ ψ) (E.symm p)
    = ∑ p, star ψ p * ((M ⊗ₖ N) *ᵥ ψ) p
  exact Equiv.sum_comp E.symm fun p => star ψ p * ((M ⊗ₖ N) *ᵥ ψ) p

/-- A reindexed unit vector is a unit vector. -/
theorem reindexVec_unit (eA : dA ≃ dA') (eB : dB ≃ dB') {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : star (reindexVec eA eB ψ) ⬝ᵥ reindexVec eA eB ψ = 1 := by
  rw [← hψ]
  exact Equiv.sum_comp (Equiv.prodCongr eA eB).symm fun p => star ψ p * ψ p

theorem bornProb_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (ψ : dA × dB → ℂ)
    (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) :
    bornProb (reindexVec eA eB ψ) (Matrix.reindex eA eA EA) (Matrix.reindex eB eB EB)
      = bornProb ψ EA EB := by
  rw [bornProb, bornProb, quadForm_reindex]

variable [DecidableEq dA] [DecidableEq dB] [DecidableEq dA'] [DecidableEq dB']
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The value of a strategy is invariant under reindexing its registers.** -/
theorem povmValue_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (G : Game X Y A B)
    (ψ : dA × dB → ℂ) (MA : X → POVM A dA) (MB : Y → POVM B dB) :
    povmValue G (reindexVec eA eB ψ) (fun x => (MA x).reindex eA) (fun y => (MB y).reindex eB)
      = povmValue G ψ MA MB := by
  unfold povmValue condWin
  simp only [POVM.reindex_mats, bornProb_reindex]

/-- **Inconsistency is invariant under reindexing the registers.** -/
theorem inconsistency_reindex [DecidableEq A] (eA : dA ≃ dA') (eB : dB ≃ dB') (μ : X → ℝ)
    (ψ : dA × dB → ℂ) (M : X → POVM A dA) (N : X → POVM A dB) :
    inconsistency μ (reindexVec eA eB ψ) (fun x => (M x).reindex eA) (fun x => (N x).reindex eB)
      = inconsistency μ ψ M N := by
  unfold inconsistency
  simp only [POVM.reindex_mats, quadForm_reindex]

end State

/-! ## A projective strategy on arbitrary registers, as a `TensorProductStrategy` -/

section Strategy

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **`TensorProductStrategy.value` is the `povmValue` of the strategy's own measurements**, read
as POVMs. -/
theorem TensorProductStrategy.value_eq_povmValue {G : Game X Y A B}
    (S : TensorProductStrategy G) :
    S.value = povmValue G S.ψ (fun x => S.PA.toPOVM x) (fun y => S.PB.toPOVM y) := by
  unfold TensorProductStrategy.value povmValue condWin bornProb
  simp only [Finset.mul_sum, mul_assoc]
  rfl

/-- A projective strategy on arbitrary finite registers `dA`, `dB`, packaged as a
`TensorProductStrategy` on `Fin (card dA) × Fin (card dB)` along `Fintype.equivFin`. -/
noncomputable def TensorProductStrategy.ofProjective (G : Game X Y A B) (ψ : dA × dB → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (PA : ProjectiveMeasurement X A (Matrix dA dA ℂ))
    (PB : ProjectiveMeasurement Y B (Matrix dB dB ℂ)) : TensorProductStrategy G where
  dA := Fintype.card dA
  dB := Fintype.card dB
  ψ := reindexVec (Fintype.equivFin dA) (Fintype.equivFin dB) ψ
  ψ_unit := reindexVec_unit _ _ hψ
  PA := PA.map (reindexStarAlgEquiv (Fintype.equivFin dA))
  PB := PB.map (reindexStarAlgEquiv (Fintype.equivFin dB))

/-- **The packaged strategy has the value of the original.** The two sides agree definitionally
once `TensorProductStrategy.value` is read as a `povmValue`: the packaged state is the reindexed
state and the packaged measurements are the reindexed POVMs. -/
theorem TensorProductStrategy.value_ofProjective (G : Game X Y A B) (ψ : dA × dB → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (PA : ProjectiveMeasurement X A (Matrix dA dA ℂ))
    (PB : ProjectiveMeasurement Y B (Matrix dB dB ℂ)) :
    (TensorProductStrategy.ofProjective G ψ hψ PA PB).value
      = povmValue G ψ (fun x => PA.toPOVM x) (fun y => PB.toPOVM y) := by
  rw [TensorProductStrategy.value_eq_povmValue]
  exact povmValue_reindex (Fintype.equivFin dA) (Fintype.equivFin dB) G ψ
    (fun x => PA.toPOVM x) (fun y => PB.toPOVM y)

/-- A strategy given by POVM families with projective elements, packaged as a
`TensorProductStrategy`. -/
noncomputable def TensorProductStrategy.ofPVM (G : Game X Y A B) (ψ : dA × dB → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (MA : X → POVM A dA) (MB : Y → POVM B dB)
    (hA : ∀ x, IsPVM fun a => ((MA x).mats a).val)
    (hB : ∀ y, IsPVM fun b => ((MB y).mats b).val) : TensorProductStrategy G :=
  TensorProductStrategy.ofProjective G ψ hψ (ProjectiveMeasurement.ofIsPVM MA hA)
    (ProjectiveMeasurement.ofIsPVM MB hB)

end Strategy

end MIPRE

end

/- MIPRE.Foundations.CommutingModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Strategies in a bipartite model, read in `ω_co`

The analyses of the stages are written once, for POVM families in a bipartite model
(`MIPRE/Foundations/BipartiteModel.lean`). This file is how such an analysis becomes a statement
about the commuting-operator value `ω_co`, in both directions:

* **from the model to `ω_co`**: a POVM strategy in a bipartite model on a Hilbert space is a
  commuting-operator strategy with the same value (`BipartiteModel.toCommuting`), so its value is
  at most `ω_co` (`BipartiteModel.povmValue_le_commutingOperatorValue`);
* **from `ω_co` to the model**: `ω_co` is approached by strategies whose measurements are
  projective in the players' algebras of their own model (`exists_isPVMIn_lt_povmValue`), by the
  commutation-preserving dilation of Phase 1(a) (`exists_isProjective_lt_value`) and the
  orthogonality of projections summing to one in a C⋆-algebra (`IsPVMIn.of_isStarProjection`).

So a model-level theorem — projective families of value at least `1 - ε` give families in the same
model of value at least `1 - f(ε)` — bounds `ω_co` of the second game below by `1 - f(ε)` as soon
as `ω_co` of the first exceeds `1 - ε`.
-/

namespace MIPRE

open Finset

/-! ## Projective measurements from projections -/

section PVM

variable {R Λ : Type*} [Ring R] [StarRing R] [Fintype Λ] {P : Λ → R}

/-- **An injective unital `⋆`-ring homomorphism reflects projective measurements.** -/
theorem IsPVMIn.of_map {S F : Type*} [Ring S] [StarRing S] [FunLike F R S] [RingHomClass F R S]
    [StarHomClass F R S] {f : F} (hf : Function.Injective f) (h : IsPVMIn fun a => f (P a)) :
    IsPVMIn P where
  star_eq a := hf (by rw [map_star, h.star_eq])
  idem a := hf (by rw [map_mul, h.idem])
  sum_eq_one := hf (by rw [map_sum, h.sum_eq_one, map_one])
  orthogonal hab := hf (by rw [map_mul, h.orthogonal hab, map_zero])

/-- **Projections summing to one are mutually orthogonal**, in a star-ordered ring in which
`x⋆ x = 0` forces `x = 0` — a C⋆-algebra, for instance. Conjugating `∑_c P_c = 1` by `P_a` makes
the compressions `P_a P_c P_a = (P_c P_a)⋆ (P_c P_a)`, `c ≠ a`, nonnegative elements summing to
zero. -/
theorem IsPVMIn.of_isStarProjection [PartialOrder R] [StarOrderedRing R]
    (hR : ∀ x : R, star x * x = 0 → x = 0) (hP : ∀ a, IsStarProjection (P a))
    (hsum : ∑ a, P a = 1) : IsPVMIn P := by
  classical
  have hstar : ∀ a, star (P a) = P a := fun a => (hP a).isSelfAdjoint.star_eq
  have hidem : ∀ a, P a * P a = P a := fun a => (hP a).isIdempotentElem.eq
  refine ⟨hstar, hidem, hsum, fun {a b} hab => ?_⟩
  have hcomp : ∀ c, P a * P c * P a = star (P c * P a) * (P c * P a) := fun c => by
    rw [star_mul, hstar, hstar, show P a * P c * (P c * P a) = P a * (P c * P c) * P a by
      simp only [mul_assoc], hidem]
  have hpos : ∀ c, 0 ≤ P a * P c * P a := fun c => by
    rw [hcomp]
    exact star_mul_self_nonneg _
  have hrest : ∑ c ∈ univ.erase a, P a * P c * P a = 0 := by
    have hall : ∑ c, P a * P c * P a = P a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, hidem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      show P a * P a * P a = P a by rw [hidem, hidem]] at hall
    exact add_left_cancel (hall.trans (add_zero _).symm)
  have hb : P a * P b * P a = 0 :=
    le_antisymm ((Finset.single_le_sum (fun c _ => hpos c)
      (Finset.mem_erase.mpr ⟨hab.symm, mem_univ b⟩)).trans hrest.le) (hpos b)
  have hba : P b * P a = 0 := hR _ ((hcomp b).symm.trans hb)
  have h := congrArg star hba
  rwa [star_mul, hstar, hstar, star_zero] at h

end PVM

/-! ## A strategy in a model is a commuting-operator strategy -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (M : BipartiteModel.{0} 𝒞 𝒜 ℬ)
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **A POVM strategy in a bipartite model is a commuting-operator strategy**: the represented
operators of the two families, on the model's space and state. -/
noncomputable def toCommuting (hψ : ‖M.ψ‖ = 1) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) :
    CommutingOperatorStrategy X Y A B where
  H := M.H
  ψ := M.ψ
  ψ_norm := hψ
  E x a := M.π (M.πA ((MA x).op a))
  F y b := M.π (M.πB ((MB y).op b))
  E_pos x a := (ContinuousLinearMap.nonneg_iff_isPositive _).1 (M.π_πA_nonneg ((MA x).op_nonneg a))
  F_pos y b := (ContinuousLinearMap.nonneg_iff_isPositive _).1 (M.π_πB_nonneg ((MB y).op_nonneg b))
  E_sum x := by rw [← map_sum, ← map_sum, (MA x).sum_op, map_one, map_one]
  F_sum y := by rw [← map_sum, ← map_sum, (MB y).sum_op, map_one, map_one]
  commutes x y a b := (M.commute _ _).map M.π

theorem correlation_toCommuting (hψ : ‖M.ψ‖ = 1) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    (x : X) (y : Y) (a : A) (b : B) :
    (M.toCommuting hψ MA MB).correlation x y a b = M.bornProb ((MA x).op a) ((MB y).op b) := by
  show _ = Op.qform M.ψ (M.π (M.πA ((MA x).op a) * M.πB ((MB y).op b)))
  rw [map_mul]
  rfl

/-- **The value of the strategy is its value in the model.** -/
theorem value_toCommuting (hψ : ‖M.ψ‖ = 1) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    (G : Game X Y A B) : (M.toCommuting hψ MA MB).value G = M.povmValue G MA MB := by
  unfold CommutingOperatorStrategy.value povmValue condWin
  simp only [correlation_toCommuting, Finset.mul_sum, mul_assoc]

/-- **The value of a POVM strategy in a bipartite model is at most `ω_co`.** -/
theorem povmValue_le_commutingOperatorValue (hψ : ‖M.ψ‖ = 1) (MA : X → POVMIn A 𝒜)
    (MB : Y → POVMIn B ℬ) (G : Game X Y A B) :
    M.povmValue G MA MB ≤ commutingOperatorValue G := by
  rw [← M.value_toCommuting hψ MA MB G]
  exact (M.toCommuting hψ MA MB).value_le_commutingOperatorValue G

end BipartiteModel

/-! ## `ω_co` is approached by projective strategies in their own model -/

namespace CommutingOperatorStrategy

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The first player's measurements of a projective strategy are projective in the first player's
algebra of its model. -/
theorem isPVMIn_aliceMeas {S : CommutingOperatorStrategy X Y A B} (hS : S.IsProjective)
    (x : X) : IsPVMIn (S.aliceMeas x).op := by
  refine IsPVMIn.of_map (f := S.aliceAlg.subtype) Subtype.val_injective ?_
  exact IsPVMIn.of_isStarProjection (fun T h => (CStarRing.star_mul_self_eq_zero_iff T).mp h)
    (fun a => ⟨hS.1 x a, (S.E_pos x a).isSelfAdjoint⟩) (S.E_sum x)

/-- The second player's measurements of a projective strategy are projective in the second
player's algebra of its model. -/
theorem isPVMIn_bobMeas {S : CommutingOperatorStrategy X Y A B} (hS : S.IsProjective)
    (y : Y) : IsPVMIn (S.bobMeas y).op := by
  refine IsPVMIn.of_map (f := S.bobAlg.subtype) Subtype.val_injective ?_
  exact IsPVMIn.of_isStarProjection (fun T h => (CStarRing.star_mul_self_eq_zero_iff T).mp h)
    (fun b => ⟨hS.2 y b, (S.F_pos y b).isSelfAdjoint⟩) (S.F_sum y)

end CommutingOperatorStrategy

/-- **`ω_co` is approached by strategies projective in their own model**: below `ω_co`, some
commuting-operator strategy has model value above the threshold with both players' measurements
projective in their algebras. -/
theorem exists_isPVMIn_lt_povmValue {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] {G : Game X Y A B} {t : ℝ} (ht : 0 ≤ t) (h : t < commutingOperatorValue G) :
    ∃ S : CommutingOperatorStrategy X Y A B, (∀ x, IsPVMIn (S.aliceMeas x).op) ∧
      (∀ y, IsPVMIn (S.bobMeas y).op) ∧ t < S.toModel.povmValue G S.aliceMeas S.bobMeas := by
  obtain ⟨S, hS, hv⟩ := exists_isProjective_lt_value ht h
  exact ⟨S, CommutingOperatorStrategy.isPVMIn_aliceMeas hS,
    CommutingOperatorStrategy.isPVMIn_bobMeas hS, S.value_eq_povmValue G ▸ hv⟩

end MIPRE

end


