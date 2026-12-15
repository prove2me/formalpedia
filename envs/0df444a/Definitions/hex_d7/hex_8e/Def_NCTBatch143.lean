-- Prove2me | Definitions.hex_d7.hex_8e.Def_NCTBatch143
-- name    : NCTBatch143
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:30:19.98694+00:00
-- url     : https://prove2.me/theorems/d78e34b4-4860-5880-a557-67d47491d25c
-- title:
--   Finite bipartite models and comparison of values
-- statement:
--   A finite pair is a bipartite model in which both operator algebras carry faithful tracial states. Its value comparisons allow strategies on concrete finite registers to be considered in a common model.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/HonestFirstHide.lean
--   Companion modules in the same revision include MIPRE.Foundations.GameTransportByQuestion, MIPRE.Foundations.FinitePair, MIPRE.Foundations.Introspection.AnswerRefinement, MIPRE.Foundations.POVMDomination, MIPRE.Foundations.Introspection.RegisterMixing.

import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_00.hex_7f.Def_NCTBatch099
import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_7c.hex_69.Def_NCTBatch111
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_75.hex_97.Def_NCTBatch042
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_f3.hex_79.Def_NCTBatch054

/- MIPRE.Foundations.GameTransportByQuestion -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Merging strategy answers separately at each question

Deterministic answer decoding can depend on the question. Merging the fibers
of these maps preserves projectivity, register dimensions and the shared
state. Acceptance implication gives monotonicity of the resulting value.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): for a projective strategy
of a model (`BipartiteModel.ProjStrat`) the merge is the coarse-graining of each measurement
along its own question's decoder, `fun x => (S'.PA x).map (rA x)`, which is the adapter
`ProjStrat.adapt` along the identity of the questions
(`BipartiteModel.ProjStrat.mergeAnswersByQuestion`). The merged strategy is a strategy of the
same model, so there is no state or register dimension to preserve, and a question whose decoder
is the identity keeps its measurement (`mergeByQuestionPAEq`, `mergeByQuestionPBEq`, equalities of
POVMs). The value bound is `BipartiteModel.povmValue_le_postprocess`; the tensor-product
statements are its instances in the tensor-product model of a strategy
(`TensorProductStrategy.value_mergeAnswersByQuestion`, through
`ProjectiveMeasurement.mergeByQuestion_toIn`).
-/

noncomputable section
namespace MIPRE
open Matrix Kronecker Finset Classical
open scoped ComplexOrder MatrixOrder

namespace ProjectiveMeasurement
variable {X A A' H : Type*} [Fintype A] [Fintype A'] [DecidableEq A]
  [Fintype H] [DecidableEq H]

/-- Merge each question's effects along its own answer map. -/
def mergeByQuestion (P : ProjectiveMeasurement X A' (Matrix H H ℂ)) (r : X → A' → A) :
    ProjectiveMeasurement X A (Matrix H H ℂ) where
  M x a := (P.merge (r x)).M x a
  selfAdjoint x a := (P.merge (r x)).selfAdjoint x a
  projective x a := (P.merge (r x)).projective x a
  normalized x := (P.merge (r x)).normalized x

/-- A merged effect is the sum over the decoding fiber at that question. -/
@[simp] theorem mergeByQuestion_M
    (P : ProjectiveMeasurement X A' (Matrix H H ℂ)) (r : X → A' → A) (x : X) (a : A) :
    (P.mergeByQuestion r).M x a = ∑ a' ∈ univ.filter (fun a' => r x a' = a), P.M x a' := rfl

/-- **The merged measurement is a coarse-graining in the matrix algebra**: at each question, the
fiber sums of the original POVM along that question's decoder (`POVMIn.map`). -/
theorem mergeByQuestion_toIn (P : ProjectiveMeasurement X A' (Matrix H H ℂ)) (r : X → A' → A)
    (x : X) : ((P.mergeByQuestion r).toPOVM x).toIn = (P.toPOVM x).toIn.map (r x) :=
  POVMIn.ext' fun a => by
    rw [POVMIn.map_op]
    rfl
end ProjectiveMeasurement

/-! ## In a bipartite model -/

namespace BipartiteModel.ProjStrat

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {X Y A B A' B' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B]

/-- **Decode answers by a question-dependent function**: at each question, the measurement of
`S'` with its outcomes merged along that question's decoder. It is the adapter along the
identity of the questions, a strategy of the same model. -/
def mergeAnswersByQuestion {G' : Game X Y A' B'} (S' : M.ProjStrat G') (G : Game X Y A B)
    (rA : X → A' → A) (rB : Y → B' → B) : M.ProjStrat G :=
  S'.adapt G (fun x => x) (fun y => y) rA rB

/-- A merged first-player measurement is the coarse-graining along the question's decoder. -/
@[simp] theorem mergeAnswersByQuestion_PA {G' : Game X Y A' B'} (S' : M.ProjStrat G')
    (G : Game X Y A B) (rA : X → A' → A) (rB : Y → B' → B) (x : X) :
    (S'.mergeAnswersByQuestion G rA rB).PA x = (S'.PA x).map (rA x) := rfl

/-- A merged second-player measurement is the coarse-graining along the question's decoder. -/
@[simp] theorem mergeAnswersByQuestion_PB {G' : Game X Y A' B'} (S' : M.ProjStrat G')
    (G : Game X Y A B) (rA : X → A' → A) (rB : Y → B' → B) (y : Y) :
    (S'.mergeAnswersByQuestion G rA rB).PB y = (S'.PB y).map (rB y) := rfl

/-- **Acceptance-preserving answer decoding can only increase the value**, on the same question
law (`BipartiteModel.povmValue_le_postprocess`). -/
theorem value_le_mergeAnswersByQuestion {G' : Game X Y A' B'} (S' : M.ProjStrat G')
    (G : Game X Y A B) (rA : X → A' → A) (rB : Y → B' → B) (hμ : ∀ x y, G.μ x y = G'.μ x y)
    (hD : ∀ x y a' b', G'.D x y a' b' = true → G.D x y (rA x a') (rB y b') = true) :
    S'.value ≤ (S'.mergeAnswersByQuestion G rA rB).value :=
  M.povmValue_le_postprocess G' G S'.PA S'.PB rA rB hμ hD

/-- **Identity decoding at a first-player question keeps its measurement**, under a
same-alphabet answer merge. -/
theorem mergeByQuestionPAEq {G' : Game X Y A B} (S' : M.ProjStrat G') (G : Game X Y A B)
    (rA : X → A → A) (rB : Y → B → B) (x : X) (hr : ∀ a, rA x a = a) :
    (S'.mergeAnswersByQuestion G rA rB).PA x = S'.PA x := by
  rw [mergeAnswersByQuestion_PA, show rA x = fun a => a from funext hr, POVMIn.map_id]

/-- **Identity decoding at a second-player question keeps its measurement**, under a
same-alphabet answer merge. -/
theorem mergeByQuestionPBEq {G' : Game X Y A B} (S' : M.ProjStrat G') (G : Game X Y A B)
    (rA : X → A → A) (rB : Y → B → B) (y : Y) (hr : ∀ b, rB y b = b) :
    (S'.mergeAnswersByQuestion G rA rB).PB y = S'.PB y := by
  rw [mergeAnswersByQuestion_PB, show rB y = fun b => b from funext hr, POVMIn.map_id]

/-- Identity decoding at a first-player question keeps each of its effects. -/
theorem mergeByQuestionPAEq_op {G' : Game X Y A B} (S' : M.ProjStrat G') (G : Game X Y A B)
    (rA : X → A → A) (rB : Y → B → B) (x : X) (a : A) (hr : ∀ a, rA x a = a) :
    ((S'.mergeAnswersByQuestion G rA rB).PA x).op a = (S'.PA x).op a := by
  rw [S'.mergeByQuestionPAEq G rA rB x hr]

/-- Identity decoding at a second-player question keeps each of its effects. -/
theorem mergeByQuestionPBEq_op {G' : Game X Y A B} (S' : M.ProjStrat G') (G : Game X Y A B)
    (rA : X → A → A) (rB : Y → B → B) (y : Y) (b : B) (hr : ∀ b, rB y b = b) :
    ((S'.mergeAnswersByQuestion G rA rB).PB y).op b = (S'.PB y).op b := by
  rw [S'.mergeByQuestionPBEq G rA rB y hr]

end BipartiteModel.ProjStrat

namespace TensorProductStrategy
variable {X Y A B A' B' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B]

/-- Decode answers by a question-dependent function, preserving registers and state. -/
def mergeAnswersByQuestion {G' : Game X Y A' B'} (S' : TensorProductStrategy G')
    (G : Game X Y A B) (rA : X → A' → A) (rB : Y → B' → B) : TensorProductStrategy G :=
  ⟨S'.dA, S'.dB, S'.ψ, S'.ψ_unit, S'.PA.mergeByQuestion rA, S'.PB.mergeByQuestion rB⟩

/-- **The merged strategy is the model's merged strategy**: its value is that of the projective
strategy of `S'` in its tensor-product model (`toModel`), merged question by question. -/
theorem value_mergeAnswersByQuestion {G' : Game X Y A' B'} (S' : TensorProductStrategy G')
    (G : Game X Y A B) (rA : X → A' → A) (rB : Y → B' → B) :
    (S'.mergeAnswersByQuestion G rA rB).value
      = (S'.toModel.mergeAnswersByQuestion G rA rB).value := by
  rw [value_eq_tensor_povmValue]
  exact congrArg₂ ((BipartiteModel.tensor S'.ψ).povmValue G)
    (funext (S'.PA.mergeByQuestion_toIn rA)) (funext (S'.PB.mergeByQuestion_toIn rB))

end TensorProductStrategy

namespace SyncStrategy
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
  {G : SynchronousGame X A}

/-- Relaxing a predicate with the same question law can only increase a copied
synchronous strategy's value. -/
theorem value_le_copy (S : SyncStrategy G) (G' : SynchronousGame X A)
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true) :
    S.value ≤ (S.copy G').value := by
  rw [value_eq_ntr, value_eq_ntr]
  change (∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ntr (S.P.M x a * S.P.M y b)) ≤
    ∑ x, ∑ y, ∑ a, ∑ b, G'.μ x y * (if G'.D x y a b then 1 else 0) *
      ntr (S.P.M x a * S.P.M y b)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [hμ]
  apply mul_le_mul_of_nonneg_right _ (S.ntr_mul_nonneg x y a b)
  apply mul_le_mul_of_nonneg_left _ (G.μ_nonneg x y)
  cases h : G.D x y a b with
  | false => cases G'.D x y a b <;> norm_num
  | true => rw [hD x y a b h]

/-- Copying to a relaxed game preserves perfect success. -/
theorem copy_value_eq_one (S : SyncStrategy G) (G' : SynchronousGame X A)
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true)
    (hS : S.value = 1) : (S.copy G').value = 1 :=
  le_antisymm (S.copy G').value_le_one (hS ▸ S.value_le_copy G' hμ hD)

/-- Copying a synchronous strategy keeps its dimension. -/
@[simp] theorem copy_d (S : SyncStrategy G) (G' : SynchronousGame X A) :
    (S.copy G').d = S.d := rfl
end SyncStrategy
end MIPRE

end
end

/- MIPRE.Foundations.FinitePair -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Finite pairs: bipartite models whose two algebras carry faithful tracial states

Phase 6 of `planning/mipco-track.md` (`reports/lidt-co-audit.md`, §3.4) replaces the hypothesis
`LIDT.Simul.SoundCo` — soundness of the low-individual-degree test in the model of every
commuting-operator strategy, with an arbitrary vector state — by soundness in a smaller class of
models, the **finite pairs**: the two players' algebras are each other's commutants on the model's
space, and both carry a faithful normal tracial state. The state of the model stays arbitrary.
What the smaller class buys is a trace on both algebras, which the finite-dimensional proof's
two non-dimension-free steps (its semidefinite program and its orthonormalization) can be
replaced with; what makes it enough is that `ω_co` is approached by projective strategies in
finite pairs, and that the class is closed under the ancilla extensions the Pauli basis analysis
uses (`IsFinitePair.expand`, `MIPRE/Foundations/FinitePairExpand.lean`). The hypothesis
`LIDT.Simul.SoundFin` asks for soundness only in the narrower class of **dyadic pairs**, the finite
pairs whose two algebras have unital dyadic matrix units (`BipartiteModel.IsDyadicPair` and
`CommutingFinitePairApprox`, `MIPRE/Foundations/DyadicPair.lean`), in which neither algebra has an
abelian projection.

* **`VecTrace s`**: a faithful tracial state on a set `s` of operators, given by finitely many
  vectors, `τ(x) = ∑ₖ ⟪gₖ, x gₖ⟫` with `∑ₖ ‖gₖ‖² = 1`. A finite sum of vector functionals is
  normal (even weak-operator continuous), and the form survives amplification by matrices, which
  a single vector state does not. Faithfulness is stated as separation: an operator of `s`
  vanishing at every `gₖ` vanishes, which is `τ(x⋆ x) = ∑ₖ ‖x gₖ‖² = 0 → x = 0`.
* **`BipartiteModel.IsFinitePair M`** (`def:finite-pair`): the players' represented operators,
  `π (πA a)` and `π (πB b)`, act injectively, each player's operators are exactly the operators
  commuting with the other player's, and each player's operators carry a `VecTrace`. The order
  of each player's algebra is its own. It agrees with the operator order, since a positive
  operator of a commutant has its square root there, but no lemma here states this yet; the
  soundness interface `LIDT.Simul.SoundIn` reads only projections, which are positive in both.

Two features of the class bear on the port of the soundness proof to it (C6b of the plan).
* **Finite coupling.** A `VecTrace` has finitely many vectors, so the class is narrower than that of
  all pairs with faithful normal traces: `ℓ^∞(ℕ)` acting blockwise on `⊕ₙ ℂⁿ`, with commutant
  `⊕ₙ Mₙ`, is excluded. This is deliberate. The standard form needs one vector, and the extensions,
  the doubling `H ⊕ H` and amplification by a tracial algebra in standard form
  (`MIPRE/Background/Repetition/Amplify.lean`) all stay inside the class, while corner
  reductions `p 𝒜 p` do not. The vendored II₁ orthonormalization tier takes families indexed by
  `ℕ` with summable squared norms, of which a `VecTrace` padded with zeros is one.
* **Type I pairs.** The class contains type I pairs with diffuse centre, such as `L^∞[0, 1]` acting
  on `L²[0, 1]`, its own commutant, with the trace vector `1`. Their projections are abelian, and
  the orthonormalization step of the port needs none, so `LIDT.Simul.SoundFin` asks for soundness
  only in dyadic pairs, which exclude them; the value lemma reaches dyadic pairs by amplifying by
  an algebra with unital dyadic matrix units, the twisted Pauli algebra
  (`reports/c6b-paper-proofs.md`, §3).
-/

namespace MIPRE

open scoped InnerProductSpace

/-- **A faithful tracial state given by finitely many vectors** on a set `s` of operators on a
Hilbert space: `τ(x) = ∑ₖ ⟪gₖ, x gₖ⟫`, normalized, tracial on `s`, and faithful on `s` in the form
that the vectors `gₖ` together separate `s`. -/
structure VecTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Set (H →L[ℂ] H)) where
  /-- The number of vectors. -/
  n : ℕ
  /-- The vectors. -/
  g : Fin n → H
  /-- The state is normalized: `τ(1) = ∑ₖ ‖gₖ‖² = 1`. -/
  norm_sq_sum : ∑ k, ‖g k‖ ^ 2 = 1
  /-- The state is tracial on the set. -/
  trace_mul_comm : ∀ x ∈ s, ∀ y ∈ s,
    ∑ k, ⟪g k, (x * y) (g k)⟫_ℂ = ∑ k, ⟪g k, (y * x) (g k)⟫_ℂ
  /-- The vectors separate the set: the state is faithful on it. -/
  separating : ∀ x ∈ s, (∀ k, x (g k) = 0) → x = 0

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The first player's operators on the model's space. -/
def opsA (M : BipartiteModel 𝒞 𝒜 ℬ) : Set (M.H →L[ℂ] M.H) :=
  Set.range fun a : 𝒜 => M.π (M.πA a)

/-- The second player's operators on the model's space. -/
def opsB (M : BipartiteModel 𝒞 𝒜 ℬ) : Set (M.H →L[ℂ] M.H) :=
  Set.range fun b : ℬ => M.π (M.πB b)

/-- **A finite pair** (`def:finite-pair`): the two players' algebras act injectively on the
model's space, each player's operators are exactly the operators commuting with the other
player's (so both are von Neumann algebras, each other's commutants), and both carry a faithful
tracial state given by finitely many vectors. The model's state is arbitrary. -/
structure IsFinitePair (M : BipartiteModel 𝒞 𝒜 ℬ) : Prop where
  /-- The first player's algebra acts injectively. -/
  injA : Function.Injective fun a : 𝒜 => M.π (M.πA a)
  /-- The second player's algebra acts injectively. -/
  injB : Function.Injective fun b : ℬ => M.π (M.πB b)
  /-- Every operator commuting with the second player's is the first player's. -/
  commutantA : ∀ T : M.H →L[ℂ] M.H, (∀ b : ℬ, Commute T (M.π (M.πB b))) → T ∈ M.opsA
  /-- Every operator commuting with the first player's is the second player's. -/
  commutantB : ∀ T : M.H →L[ℂ] M.H, (∀ a : 𝒜, Commute T (M.π (M.πA a))) → T ∈ M.opsB
  /-- The first player's operators carry a faithful tracial state. -/
  traceA : Nonempty (VecTrace M.opsA)
  /-- The second player's operators carry a faithful tracial state. -/
  traceB : Nonempty (VecTrace M.opsB)

end BipartiteModel

end MIPRE

end

/- MIPRE.Foundations.Introspection.AnswerRefinement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Deterministic graph refinement of measurement answers

The old answer is retained verbatim while its deterministic coordinate is
recorded in a first component. Thus every old operator occurs exactly once;
the construction preserves projectivity and all commutator sums exactly.

Stated for families in any ring, POVMs in an ordered `⋆`-ring and a bipartite model (Phase 4
of `planning/mipco-track.md`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Classical
set_option linter.unusedSectionVars false

variable {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

section Ring

variable {R : Type*} [Ring R]

/-- Record a deterministic coordinate without forgetting the original answer. -/
def graphRefinement (M : A → R) (c : A → C) (p : C × A) : R :=
  if p.1 = c p.2 then M p.2 else 0

theorem graphRefinement_sum_coordinate (M : A → R) (c : A → C) (a : A) :
    (∑ z, graphRefinement M c (z, a)) = M a := by simp [graphRefinement]

theorem graphRefinement_sum_fun (M : A → R) (c : A → C) (f : R → ℝ) (hf : f 0 = 0) :
    (∑ p, f (graphRefinement M c p)) = ∑ a, f (M a) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [graphRefinement, apply_ite f, hf]

theorem graphRefinement_isPVM [StarRing R] (M : A → R) (c : A → C) (hM : IsPVMIn M) :
    IsPVMIn (graphRefinement M c) where
  star_eq p := by
    by_cases hp : p.1 = c p.2 <;> simp [graphRefinement, hp, hM.star_eq]
  idem p := by
    by_cases hp : p.1 = c p.2 <;> simp [graphRefinement, hp, hM.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [graphRefinement_sum_coordinate] using hM.sum_eq_one
  orthogonal := by
    intro p q hpq
    by_cases hp : p.1 = c p.2
    · by_cases hq : q.1 = c q.2
      · simp only [graphRefinement, hp, hq, ↓reduceIte]
        refine hM.orthogonal fun h => hpq ?_
        exact Prod.ext (by rw [hp, hq, h]) h
      · simp [graphRefinement, hq]
    · simp [graphRefinement, hp]

theorem graphRefinement_eq_fibSum (M : A → R) (c : A → C) (p : C × A) :
    graphRefinement M c p = fibSumIn M (fun a => (c a, a)) p := by
  rcases p with ⟨z, a⟩
  simp only [fibSumIn, Finset.sum_filter, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp [graphRefinement, eq_comm]
  · intro b _ hba
    simp [hba]
  · simp

theorem graphRefinement_fibSum {B : Type*} [DecidableEq B]
    (M : A → R) (c : A → C) (f : C × A → B) (b : B) :
    fibSumIn (graphRefinement M c) f b = fibSumIn M (fun a => f (c a, a)) b := by
  simp only [fibSumIn, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (c a)]
  · simp [graphRefinement]
  · intro z _ hz
    simp [graphRefinement, hz]
  · simp

end Ring

section POVM

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- The alphabet change is ordinary deterministic POVM postprocessing. -/
def graphRefinementPOVM (M : POVMIn A R) (c : A → C) : POVMIn (C × A) R :=
  M.map (fun a => (c a, a))

theorem graphRefinementPOVM_mats (M : POVMIn A R) (c : A → C) (p : C × A) :
    (graphRefinementPOVM M c).op p = graphRefinement M.op c p := by
  rw [graphRefinement_eq_fibSum]
  exact POVMIn.map_op _ _ _

theorem graphRefinementPOVM_recover (M : POVMIn A R) (c : A → C) :
    (graphRefinementPOVM M c).map Prod.snd = M := by
  rw [graphRefinementPOVM, POVMIn.map_map]
  apply POVMIn.ext'
  intro a
  simp only [POVMIn.map_op, Finset.sum_filter]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem graphRefinementPOVM_isPVM (M : POVMIn A R) (c : A → C) (hM : IsPVMIn M.op) :
    IsPVMIn (graphRefinementPOVM M c).op := by
  have h : (graphRefinementPOVM M c).op = graphRefinement M.op c :=
    funext (graphRefinementPOVM_mats M c)
  rw [h]
  exact graphRefinement_isPVM _ c hM

/-- A decoder may change labels only where the old effect vanishes. -/
theorem graphRefinementPOVM_decode (M : POVMIn A R) (c : A → C) (d : C × A → A)
    (hd : ∀ a, M.op a ≠ 0 → d (c a, a) = a) :
    (graphRefinementPOVM M c).map d = M := by
  rw [graphRefinementPOVM, POVMIn.map_map]
  apply POVMIn.ext'
  intro b
  simp only [POVMIn.map_op, Finset.sum_filter]
  calc
    _ = ∑ a, if a = b then M.op a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : M.op a = 0
      · simp [ha]
      · rw [hd a ha]
    _ = _ := by simp

end POVM

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [Fintype B]

/-- Refinement introduces no commutator loss, for any comparison operators. -/
theorem graphRefinement_commutator_sum (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (M : A → 𝒜)
    (c : A → C) (N : B → 𝒜) :
    (∑ p, ∑ b, Ψ.stateSqNorm
      (graphRefinement M c p * N b - N b * graphRefinement M c p)) =
      ∑ a, ∑ b, Ψ.stateSqNorm (M a * N b - N b * M a) := by
  refine graphRefinement_sum_fun M c
    (fun Q => ∑ b, Ψ.stateSqNorm (Q * N b - N b * Q)) ?_
  simp only [zero_mul, mul_zero, sub_self, BipartiteModel.stateSqNorm,
    BipartiteModel.stateNorm, map_zero, Ψ.snorm_zero]
  simp

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.POVMDomination -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Value models dominating the POVM strategies of a bipartite model

`ValueModel.Dominates ω M` (`MIPRE/Foundations/ModelStrategy.lean`) bounds the projective
strategies of `M` by the value `ω`. A strategy extracted by a rigidity argument need not be
projective: it can be a compression of a projective strategy on an ancilla. So this file bounds
the POVM strategies (`ValueModel.DominatesPOVM`), for the two values:

* **`val*` dominates the POVM strategies of the tensor-product model** of a unit vector on any
  finite registers (`ValueModel.tensor_dominatesPOVM`): the Naimark dilation of each party's
  measurements (`exists_projective_dilation_povm`) makes the strategy projective on the registers
  extended by the answer sets, at the same value (`povmValue_extVec2`), and the reindexing of the
  registers (`TensorProductStrategy.ofProjective`) makes it a `TensorProductStrategy`;
* **`ω_co` dominates the POVM strategies of every model on a Hilbert space** with a unit state
  (`ValueModel.commuting_dominatesPOVM`): such a strategy is a commuting-operator strategy
  (`BipartiteModel.povmValue_le_commutingOperatorValue`).
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder

section Tensor

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **The value of a POVM strategy on a unit vector is at most `val*`.** -/
theorem povmValue_le_quantumValue (G : Game X Y A B) (ψ : dA × dB → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (MA : X → POVM A dA) (MB : Y → POVM B dB) : povmValue G ψ MA MB ≤ quantumValue G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · have h0 : povmValue G ψ MA MB = 0 := by
      simp only [povmValue, condWin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        Finset.sum_const_zero]
    rw [h0]
    exact quantumValue_nonneg G
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have h0 : povmValue G ψ MA MB = 0 := by
      simp only [povmValue, condWin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        Finset.sum_const_zero]
    rw [h0]
    exact quantumValue_nonneg G
  obtain ⟨PA, hPA⟩ := exists_projective_dilation_povm MA a₀
  obtain ⟨PB, hPB⟩ := exists_projective_dilation_povm MB b₀
  have hv : povmValue G (extVec2 ψ a₀ b₀) (fun x => PA.toPOVM x) (fun y => PB.toPOVM y) =
      povmValue G ψ MA MB := by
    rw [povmValue_extVec2]
    simp only [hPA, hPB]
  rw [← hv, ← TensorProductStrategy.value_ofProjective G _ (extVec2_unit hψ a₀ b₀) PA PB]
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) _

end Tensor

namespace ValueModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **The value model dominates the POVM strategies of a bipartite model**: each has value at
most the value of its game. -/
def DominatesPOVM (ω : ValueModel) (M : BipartiteModel 𝒞 𝒜 ℬ) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B)
    (PA : X → POVMIn A 𝒜) (PB : Y → POVMIn B ℬ), M.povmValue G PA PB ≤ ω.val G

/-- Dominating the POVM strategies dominates the projective ones. -/
theorem DominatesPOVM.dominates {ω : ValueModel} {M : BipartiteModel 𝒞 𝒜 ℬ}
    (h : ω.DominatesPOVM M) : ω.Dominates M :=
  fun G S => h G S.PA S.PB

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **`val*` dominates the POVM strategies of the tensor-product model** of a unit vector, on any
finite registers. -/
theorem tensor_dominatesPOVM {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (ψ : dA × dB → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    tensor.DominatesPOVM (BipartiteModel.tensor ψ) := fun G PA PB => by
  rw [tensor_val]
  have h := povmValue_le_quantumValue G ψ hψ (fun x => (PA x).toPOVM) (fun y => (PB y).toPOVM)
  rw [povmValue_eq_tensor] at h
  exact h

/-- **`ω_co` dominates the POVM strategies of every bipartite model on a Hilbert space** with a
unit state. -/
theorem commuting_dominatesPOVM (M : BipartiteModel.{0} 𝒞 𝒜 ℬ) (hψ : ‖M.ψ‖ = 1) :
    commuting.DominatesPOVM M := fun G PA PB => by
  rw [commuting_val]
  exact M.povmValue_le_commutingOperatorValue hψ PA PB G

end ValueModel

end MIPRE

end

/- MIPRE.Foundations.Introspection.RegisterMixing -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Pauli mixing in the original local register

The basis equivalence explicitly splits the retained coordinates from the local
complement. Hypotheses and the conclusion are stated on the original EPR state,
and the output POVMs act only on that local complement and the original ancilla.

In the register model `Ξ.reg I` (Phase 4 of `planning/mipco-track.md`), the split of the register
along `e : I ≃ (Fin n → F) × R` is the local isometry `BipartiteModel.regSplit`, whose
homomorphism `regSplitHom e` reads a block matrix over the coordinates of block matrices over
the complement as a block matrix over `I`, with inverse `regSplitInvHom e`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {I R A : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A] {n : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

/-- Read a Pauli linear map on the selected coordinates of the original register. -/
def registerReadout (e : I ≃ (Fin n → F) × R)
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (y : Fin n → F) : Matrix I I 𝒜 :=
  regSplitHom e (smulKron 1 (synOf w L y))

/-- Express any local operator in split coordinates without changing its state error. -/
theorem stateSqNorm_split_original (e : I ≃ (Fin n → F) × R) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : Matrix I I 𝒜) :
    (Ξ.reg I).stateSqNorm M =
      ((Ξ.reg R).reg (Fin n → F)).stateSqNorm (regSplitInvHom e M) := by
  have h := BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ (Ξ.regSplit_W_ψ e)
    (regSplitInvHom e M)
  rwa [BipartiteModel.regSplit_ΦA_eq, regSplitHom_inv] at h

/-- The first marginal consistency error in the original coordinates. -/
def registerMarginalError (e : I ≃ (Fin n → F) × R)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin n → F) × A → Matrix I I 𝒜) : ℝ :=
  ∑ y, (Ξ.reg I).stateSqNorm ((∑ a, M (y, a)) - registerReadout e wZ L y)

/-- The readout commutation error in the original coordinates. -/
def registerCommutatorError (e : I ≃ (Fin n → F) × R) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin n → F) × A → Matrix I I 𝒜)
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) : ℝ :=
  ∑ p, ∑ y, (Ξ.reg I).stateSqNorm
    (M p * registerReadout e w L y - registerReadout e w L y * M p)

theorem registerMarginalError_eq (e : I ≃ (Fin n → F) × R)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin n → F) × A → Matrix I I 𝒜) :
    registerMarginalError e L Ξ M = readoutMarginalError L
      ((Ξ.reg R).reg (Fin n → F)) (fun p => regSplitInvHom e (M p)) := by
  unfold registerMarginalError readoutMarginalError registerReadout
  simp_rw [stateSqNorm_split_original e Ξ, map_sub, map_sum, regSplitInvHom_hom]

theorem registerCommutatorError_eq (e : I ≃ (Fin n → F) × R) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (Fin n → F) × A → Matrix I I 𝒜)
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) :
    registerCommutatorError e Ξ M w L = readoutCommutatorError
      ((Ξ.reg R).reg (Fin n → F)) (fun p => regSplitInvHom e (M p)) w L := by
  unfold registerCommutatorError readoutCommutatorError registerReadout
  simp_rw [stateSqNorm_split_original e Ξ, map_sub, map_mul, regSplitInvHom_hom]

section Varying

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {X : Type*} [Fintype X] {n : X → ℕ} {I R : X → Type*}
  [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [∀ x, Nonempty (R x)]

/-- Pauli mixing on the original registers, with question-dependent coordinate splits.
The conclusion supplies genuine POVMs on the local complement, with no ambient complement
adjoined to their support and no dimension factor in the error. -/
theorem exists_register_mixing_sqrt
    (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (e : (x : X) → I x ≃ (Fin (n x) → F) × R x)
    (L : (x : X) → (Fin (n x) → F) →ₗ[F] (Fin (n x) → F))
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (M : (x : X) → POVMIn ((Fin (n x) → F) × A) (Matrix (I x) (I x) 𝒜))
    (hM : ∀ x, IsPVMIn (M x).op)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : ∑ x, D x * registerMarginalError (e x) (L x) Ξ (M x).op ≤ ε)
    (hZ : ∑ x, D x * registerCommutatorError (e x) Ξ (M x).op wZ LinearMap.id ≤ ε)
    (hX : ∑ x, D x * registerCommutatorError (e x) Ξ (M x).op wX (CL.lperp (L x)) ≤ ε) :
    ∃ Q : (x : X) → (Fin (n x) → F) → POVMIn A (Matrix (R x) (R x) 𝒜),
      (∑ x, D x * ∑ p : (Fin (n x) → F) × A, (Ξ.reg (I x)).stateSqNorm
        ((M x).op p - regSplitHom (e x)
          (smulKron ((Q x p.1).op p.2) (synOf wZ (L x) p.1)))) ≤ 56 * Real.sqrt ε := by
  let Mc x := (M x).pushforward (regSplitInvHom (e x)) (regSplitInvHom_one (e x))
  have hMc x : IsPVMIn (Mc x).op := POVMIn.isPVMIn_pushforward _ _ (hM x)
  simp_rw [registerMarginalError_eq] at hmarg
  simp_rw [registerCommutatorError_eq] at hZ hX
  obtain ⟨Q, hQ⟩ := exists_pauli_mixing_sqrt D hD0 hD1 L
    (fun x => Ξ.reg (R x)) (fun _ => by rw [Ξ.norm_reg_ψ, hΞ])
    Mc hMc hε0 hε1 hmarg hZ hX
  refine ⟨Q, ?_⟩
  convert hQ using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [stateSqNorm_split_original (e x), map_sub, regSplitInvHom_hom]
  rfl

end Varying

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.FinalExtraction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Extracting the original strategy from introspective readouts

This proves the final game-value calculation in the soundness proof of
`introspection.tex`. Once the induction has produced a question readout tensored
with an auxiliary measurement depending on that question, the original strategy
uses precisely those auxiliary measurements and the auxiliary state. The value
identity below is exact, including the question-distribution normalization.

In the register model `Ξ.reg I` (Phase 4 of `planning/mipco-track.md`): the readout of the
question tensored with an auxiliary operator `P` of the ancilla is `smulKron P (readout f x)`, and
the extracted strategy is a projective strategy of the ancillary model `Ξ` itself.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder

variable {I X Y A B : Type*}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

set_option linter.unusedSectionVars false

/-- Read the question from the EPR seed and then measure the auxiliary system. -/
def conditionalReadout {R : Type*} [Ring R] [Algebra ℂ R] (f : I → X) (P : X → A → R)
    (xa : X × A) : Matrix I I R := smulKron (P xa.1 xa.2) (readout f xa.1)

/-- The question-dependent auxiliary family gives an actual joint PVM. -/
theorem conditionalReadout_isPVM {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (f : I → X) (P : X → A → R) (hP : ∀ x, IsPVMIn (P x)) :
    IsPVMIn (conditionalReadout f P) where
  star_eq xa := by
    rw [conditionalReadout, star_smulKron, (hP xa.1).star_eq, ← star_eq_conjTranspose,
      (readout_isPVM f).toIn.star_eq]
  idem xa := by
    rw [conditionalReadout, smulKron_mul, (readout_isPVM f).idem, (hP xa.1).idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [conditionalReadout]
    simp_rw [← smulKron_sum_left, (hP _).sum_eq_one, ← smulKron_sum_right,
      (readout_isPVM f).sum_eq_one, smulKron_one_one]
  orthogonal {xa xa'} h := by
    rw [conditionalReadout, conditionalReadout, smulKron_mul]
    by_cases hx : xa.1 = xa'.1
    · have ha : xa.2 ≠ xa'.2 := fun ha => h (Prod.ext hx ha)
      rw [← hx, (hP xa.1).orthogonal ha, smulKron_zero_left]
    · rw [(readout_isPVM f).toIn.orthogonal hx, smulKron_zero_right]

/-- The full joint answer probability factors into the original question law and
the auxiliary strategy's conditional answer probability. -/
theorem bornProb_conditionalReadout (f : I → X) (g : I → Y) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (P : X → A → 𝒜) (Q : Y → B → ℬ) (xa : X × A) (yb : Y × B) :
    (Ξ.reg I).bornProb (conditionalReadout f P xa) (conditionalReadout g Q yb) =
      SampledGame.dist f g xa.1 yb.1 * Ξ.bornProb (P xa.1 xa.2) (Q yb.1 yb.2) := by
  rw [conditionalReadout, conditionalReadout,
    BipartiteModel.bornProb_expand_smulKron _ _ _ _ ((readout_isPVM f).posSemidef _)
      ((readout_isPVM g).posSemidef _), bornProb_registerEPR_readout]

/-- Acceptance probability of the introspective test on the terminal measurements. -/
def readoutAcceptance (f : I → X) (g : I → Y) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (P : X → A → 𝒜) (Q : Y → B → ℬ) (D : X → Y → A → B → Bool) : ℝ :=
  ∑ xa : X × A, ∑ yb : Y × B,
    (if D xa.1 yb.1 xa.2 yb.2 then 1 else 0) *
      (Ξ.reg I).bornProb (conditionalReadout f P xa) (conditionalReadout g Q yb)

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- The terminal readout acceptance is the value of the actual auxiliary strategy. -/
theorem readoutAcceptance_eq_value (G : Game X Y A B) (f : I → X) (g : I → Y)
    (hμ : ∀ x y, G.μ x y = SampledGame.dist f g x y) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (S : Ξ.ProjStrat G) :
    readoutAcceptance f g Ξ (fun x a => (S.PA x).op a) (fun y b => (S.PB y).op b) G.D =
      S.value := by
  unfold readoutAcceptance
  simp_rw [bornProb_conditionalReadout f g Ξ]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  unfold BipartiteModel.ProjStrat.value BipartiteModel.povmValue BipartiteModel.condWin
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hμ]
  ring

/-- No further error or dimension factor is lost in the final extraction step: the value of a
value model dominating the auxiliary model is at least the acceptance. -/
theorem val_ge_of_readoutAcceptance {X Y A B : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : Game X Y A B) (f : I → X) (g : I → Y)
    (hμ : ∀ x y, G.μ x y = SampledGame.dist f g x y) {ω : ValueModel}
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hω : ω.Dominates Ξ) (S : Ξ.ProjStrat G) (ε : ℝ)
    (h : 1 - ε ≤ readoutAcceptance f g Ξ (fun x a => (S.PA x).op a)
      (fun y b => (S.PB y).op b) G.D) :
    1 - ε ≤ ω.val G := by
  rw [readoutAcceptance_eq_value G f g hμ Ξ S] at h
  exact h.trans (hω G S)

/-- The extracted strategy keeps the auxiliary model and its question-indexed
measurements, discarding the EPR register used to generate the questions. -/
def extractedStrategy (G : Game X Y A B) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (P : X → A → 𝒜) (Q : Y → B → ℬ) (hP : ∀ x, IsPVMIn (P x)) (hQ : ∀ y, IsPVMIn (Q y)) :
    Ξ.ProjStrat G where
  PA x := (hP x).toPOVMIn
  PB y := (hQ y).toPOVMIn
  projA x := hP x
  projB y := hQ y
  ψ_unit := hΞ

/-- The final introspection test directly certifies an equally good projective strategy
for the original game, in the auxiliary model. -/
theorem exists_strategy_of_readoutAcceptance (G : Game X Y A B)
    (f : I → X) (g : I → Y) (hμ : ∀ x y, G.μ x y = SampledGame.dist f g x y)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1) (P : X → A → 𝒜) (Q : Y → B → ℬ)
    (hP : ∀ x, IsPVMIn (P x)) (hQ : ∀ y, IsPVMIn (Q y)) :
    ∃ S : Ξ.ProjStrat G, S.value = readoutAcceptance f g Ξ P Q G.D :=
  ⟨extractedStrategy G Ξ hΞ P Q hP hQ,
    (readoutAcceptance_eq_value G f g hμ Ξ (extractedStrategy G Ξ hΞ P Q hP hQ)).symm⟩

/-- Specialization to the actual game of a normal-form verifier: there is no
unproved distribution-identification hypothesis at this interface. -/
theorem verifier_readoutAcceptance_eq_value {ℓ : ℕ} (V : Verifier ℓ) (n T : ℕ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (S : Ξ.ProjStrat (V.game n T)) :
    readoutAcceptance (V.sampler.cl n .alice).eval (V.sampler.cl n .bob).eval
      Ξ (fun x a => (S.PA x).op a) (fun y b => (S.PB y).op b) (V.game n T).D = S.value := by
  apply readoutAcceptance_eq_value
  intro x y
  exact (sampled_dist_eq_clDist _ _ x y).symm

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ConditionalConsistency -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Conditional consistency

The paper's `lem:conditional-consistency`, with constant two in the summed
squared state norm. The conditioning index may determine Alice's entire POVM.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`); the submeasurement is
self-adjoint in the joint algebra and positive on the Hilbert space, as the product of two
commuting positive operators of the two players is.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

set_option linter.unusedSectionVars false

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {I : Type*} [Fintype I]

/-- Agreement with a positive submeasurement controls distance to a PVM. -/
theorem submeasurement_agreement_dist (hΨ : ‖Ψ.ψ‖ = 1) (P C : I → 𝒞) (hP : IsPVMIn P)
    (hCsa : ∀ i, star (C i) = C i) (hC0 : ∀ i, 0 ≤ Ψ.π (C i)) (hCsum : ∑ i, Ψ.π (C i) ≤ 1) :
    (∑ i, Ψ.snorm (P i - C i) ^ 2) ≤ 2 * (1 - ∑ i, Ψ.qform (P i * C i)) := by
  classical
  have hC1 i : Ψ.π (C i) ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hC0 j) (mem_univ i)).trans hCsum
  have hexp i : Ψ.snorm (P i - C i) ^ 2 = Ψ.qform (P i) +
      Ψ.qform (C i * C i) - 2 * Ψ.qform (P i * C i) := by
    have hsym : Ψ.qform (C i * P i) = Ψ.qform (P i * C i) := by
      rw [← Ψ.qform_star (P i * C i), star_mul, hP.star_eq, hCsa]
    rw [Ψ.snorm_sq_eq_qform, star_sub, hP.star_eq, hCsa, sub_mul, mul_sub, mul_sub, hP.idem,
      Ψ.qform_sub, Ψ.qform_sub, Ψ.qform_sub, hsym]
    ring
  have hmass : (∑ i, Ψ.qform (C i * C i)) ≤ 1 := by
    calc (∑ i, Ψ.qform (C i * C i)) ≤ ∑ i, Ψ.qform (C i) :=
          Finset.sum_le_sum fun i _ => Ψ.qform_mul_self_le (hC0 i) (hC1 i)
      _ = Op.qform Ψ.ψ (∑ i, Ψ.π (C i)) := by rw [Op.qform_sum]; rfl
      _ ≤ Op.qform Ψ.ψ 1 := Op.qform_mono _ hCsum
      _ = 1 := Op.qform_one _ hΨ
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Ψ.qform_sum, hP.sum_eq_one, Ψ.qform_one hΨ]
  linarith

end State

section Bipartite

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- Conditioning Alice's measurement on Bob's first two reported indices preserves consistency. -/
theorem conditional_consistency (hΨ : ‖Ψ.ψ‖ = 1)
    (A : Y → POVMIn (X × Z) 𝒜) (B : (X × Y) × Z → ℬ) (hB : IsPVMIn B) {δ : ℝ}
    (hagree : 1 - δ ≤ ∑ p : (X × Y) × Z, Ψ.bornProb ((A p.1.2).op (p.1.1, p.2)) (B p)) :
    (∑ p : (X × Y) × Z, Ψ.snorm
      (Ψ.πB (B p) - Ψ.πA ((A p.1.2).op (p.1.1, p.2)) * Ψ.πB (∑ z, B (p.1, z))) ^ 2) ≤
      2 * δ := by
  let R (i : X × Y) := ∑ z, B (i, z)
  let C (p : (X × Y) × Z) := Ψ.πA ((A p.1.2).op (p.1.1, p.2)) * Ψ.πB (R p.1)
  have hR : IsPVMIn R := hB.marg_left
  have hR0 (i : X × Y) : 0 ≤ Ψ.π (Ψ.πB (R i)) := by
    rw [← (hR.idem i), ← congrArg (· * R i) (hR.star_eq i)]
    exact Ψ.π_πB_nonneg (star_mul_self_nonneg _)
  have hCsa p : star (C p) = C p := by
    rw [Ψ.star_πA_mul_πB, (A p.1.2).star_op, hR.star_eq]
  have hC0 p : 0 ≤ Ψ.π (C p) := by
    rw [map_mul]
    exact ((Ψ.commute _ _).map Ψ.π).mul_nonneg (Ψ.π_πA_nonneg ((A p.1.2).op_nonneg _)) (hR0 p.1)
  have hAsum (i : X × Y) : (∑ z, (A i.2).op (i.1, z)) ≤ 1 := by
    calc (∑ z, (A i.2).op (i.1, z)) ≤ ∑ x, ∑ z, (A i.2).op (x, z) :=
          Finset.single_le_sum
            (fun x _ => Finset.sum_nonneg fun z _ => (A i.2).op_nonneg (x, z)) (mem_univ i.1)
      _ = 1 := by rw [← Fintype.sum_prod_type', POVMIn.sum_op]
  have hCsum : ∑ p, Ψ.π (C p) ≤ 1 := by
    have hterm (i : X × Y) : Ψ.π (Ψ.πA (∑ z, (A i.2).op (i.1, z))) * Ψ.π (Ψ.πB (R i)) ≤
        Ψ.π (Ψ.πB (R i)) := by
      have h := ((Ψ.commute (1 - ∑ z, (A i.2).op (i.1, z)) (R i)).map Ψ.π).mul_nonneg
        (Ψ.π_πA_nonneg (sub_nonneg.mpr (hAsum i))) (hR0 i)
      rw [map_sub, map_sub, map_one, map_one, sub_mul, one_mul, sub_nonneg] at h
      exact h
    calc (∑ p, Ψ.π (C p))
        = ∑ i, Ψ.π (Ψ.πA (∑ z, (A i.2).op (i.1, z))) * Ψ.π (Ψ.πB (R i)) := by
          simp only [C, Fintype.sum_prod_type, map_mul, map_sum, Finset.sum_mul]
      _ ≤ ∑ i, Ψ.π (Ψ.πB (R i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = 1 := by rw [← map_sum, ← map_sum, hR.sum_eq_one, map_one, map_one]
  have hprod p : Ψ.πB (B p) * C p = Ψ.πA ((A p.1.2).op (p.1.1, p.2)) * Ψ.πB (B p) := by
    dsimp only [C, R]
    rw [← mul_assoc, ← (Ψ.commute _ _).eq, mul_assoc, ← map_mul, joint_mul_marginal hB]
  have h := submeasurement_agreement_dist Ψ.toStateModel hΨ (fun p => Ψ.πB (B p)) C
    (hB.map Ψ.πB) hCsa hC0 hCsum
  have heq p : Ψ.qform (Ψ.πB (B p) * C p) = Ψ.bornProb ((A p.1.2).op (p.1.1, p.2)) (B p) := by
    rw [hprod]
    rfl
  simp_rw [heq] at h
  exact h.trans (by linarith)

end Bipartite

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.StrategyReplacementValue -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Game-value bounds for actual question-indexed replacements

Acceptance is compared before relabelling the outcomes. This permits a common
answer alphabet without assuming that same-party squared distance contracts
under coarse-graining.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Classical
set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y A B C : Type*}
  [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Relabelling a measurement pulls the acceptance predicate back exactly. -/
theorem testAcceptance_map_left (D : A → B → Bool) (M : POVMIn C 𝒜) (N : POVMIn B ℬ)
    (f : C → A) :
    testAcceptance Ψ D (M.map f).op N.op = testAcceptance Ψ (fun c b => D (f c) b) M.op N.op := by
  unfold testAcceptance
  rw [Finset.sum_comm]
  simp_rw [Ψ.sum_bornProb_mapA M f]
  exact Finset.sum_comm

/-- A projective replacement may be relabelled into a larger answer alphabet
without an answer-cardinality cost in the acceptance estimate. -/
theorem testAcceptance_stability_map_left (hΨ : ‖Ψ.ψ‖ = 1)
    (D : A → B → Bool) (M R : POVMIn C 𝒜) (N : POVMIn B ℬ) (f : C → A)
    (hM : IsPVMIn M.op) (hR : IsPVMIn R.op) (hN : IsPVMIn N.op) {δ : ℝ}
    (hd : ∑ c, Ψ.stateSqNorm (M.op c - R.op c) ≤ δ) :
    |testAcceptance Ψ D (M.map f).op N.op - testAcceptance Ψ D (R.map f).op N.op| ≤
      2*Real.sqrt δ := by
  rw [testAcceptance_map_left, testAcceptance_map_left]
  exact testAcceptance_stability_left Ψ hΨ (fun c b => D (f c) b) _ _ _ hM hR hN hd

/-- Averaging conditional acceptance changes costs no question-count factor. -/
theorem povmValue_stability_of_condWin (G : Game X Y A B)
    (MA RA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    (err : X → ℝ) (herr : ∀ x, 0 ≤ err x)
    (hpoint : ∀ x y, |Ψ.condWin G MA MB x y - Ψ.condWin G RA MB x y| ≤
      2*Real.sqrt (err x)) {δ : ℝ}
    (hd : ∑ x, ∑ y, G.μ x y * err x ≤ δ) :
    |Ψ.povmValue G MA MB - Ψ.povmValue G RA MB| ≤ 2*Real.sqrt δ := by
  have heq : Ψ.povmValue G MA MB - Ψ.povmValue G RA MB =
      ∑ p : X × Y, G.μ p.1 p.2 *
        (Ψ.condWin G MA MB p.1 p.2 - Ψ.condWin G RA MB p.1 p.2) := by
    simp only [BipartiteModel.povmValue, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ p : X × Y, |G.μ p.1 p.2 *
        (Ψ.condWin G MA MB p.1 p.2 - Ψ.condWin G RA MB p.1 p.2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : X × Y, G.μ p.1 p.2 * (2*Real.sqrt (err p.1)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul, abs_of_nonneg (G.μ_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hpoint p.1 p.2) (G.μ_nonneg _ _)
    _ = 2*∑ p : X × Y, G.μ p.1 p.2 * Real.sqrt (err p.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ 2*Real.sqrt δ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (sum_weighted_sqrt_le (fun p : X × Y => G.μ p.1 p.2)
        (fun p => err p.1) (fun p => G.μ_nonneg _ _)
        (by simpa only [Fintype.sum_prod_type] using G.μ_sum_one)
        (fun p => herr p.1)).trans
      exact Real.sqrt_le_sqrt (by simpa only [Fintype.sum_prod_type] using hd)

/-- A single changed question, with an arbitrary outcome relabelling. All
other questions are literally unchanged, and the error pays at most its
conditional bound since the question's marginal probability is at most one. -/
theorem povmValue_stability_at [DecidableEq X]
    (G : Game X Y A B) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA RA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    (q : X) (M R : POVMIn C 𝒜) (f : C → A)
    (hMA : MA q = M.map f) (hRA : RA q = R.map f)
    (hsame : ∀ x, x ≠ q → MA x = RA x)
    (hM : IsPVMIn M.op) (hR : IsPVMIn R.op)
    (hMB : ∀ y, IsPVMIn (MB y).op) {δ : ℝ}
    (hd : ∑ c, Ψ.stateSqNorm (M.op c - R.op c) ≤ δ) :
    |Ψ.povmValue G MA MB - Ψ.povmValue G RA MB| ≤ 2*Real.sqrt δ := by
  have hδ : 0 ≤ δ := (Finset.sum_nonneg fun _ _ => Ψ.stateSqNorm_nonneg _).trans hd
  apply povmValue_stability_of_condWin Ψ G MA RA MB (fun x => if x = q then δ else 0)
    (fun x => by split_ifs <;> positivity)
  · intro x y
    by_cases hx : x = q
    · subst x
      change |testAcceptance Ψ (G.D q y) (MA q).op (MB y).op -
        testAcceptance Ψ (G.D q y) (RA q).op (MB y).op| ≤ _
      rw [hMA, hRA]
      simpa only [↓reduceIte] using
        testAcceptance_stability_map_left Ψ hΨ (G.D q y) M R (MB y) f hM hR (hMB y) hd
    · simp only [BipartiteModel.condWin, hsame x hx, sub_self, abs_zero, hx, ↓reduceIte,
        Real.sqrt_zero, mul_zero]
      exact le_rfl
  · calc
      _ ≤ ∑ x, ∑ y, G.μ x y * δ := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        apply mul_le_mul_of_nonneg_left _ (G.μ_nonneg _ _)
        split_ifs <;> simp_all
      _ = δ := by simp only [← Finset.sum_mul, G.μ_sum_one, one_mul]

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDualProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Executable canonical dual of a binary linear map

The rows of a matrix span the dot-product orthogonal complement of its
kernel. Canonical elimination of those rows therefore computes the exact
`CL.lperp`, including for singular matrices and in dimension zero.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDual

open Cost Cost.PolyTimeFun LowDegree.BinaryLinear
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] {m n : ℕ}

/-- A linear map killing a subspace also kills the part removed by canonical
reduction. This permits changing quotient representatives without identifying
two coordinate enumerations. -/
theorem map_canonLin_of_le_ker {V : Type*} [AddCommGroup V] [Module F V]
    (S : Submodule F (Fin n → F)) (D : (Fin n → F) →ₗ[F] V)
    (hS : S ≤ D.ker) (x : Fin n → F) : D (CL.canonLin S x) = D x := by
  have h := hS (CL.sub_canonLin_mem S x)
  change D (x - CL.canonLin S x) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- Orthogonality to all matrix rows is precisely the kernel condition. -/
theorem perp_span_rows (A : Matrix (Fin m) (Fin n) F) :
    CL.perp (Submodule.span F (Set.range A)) = A.mulVecLin.ker := by
  ext x
  rw [CL.mem_perp, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact h (A i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx y hy
    have hs : Submodule.span F (Set.range A) ≤ (CL.dotForm F n x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change CL.dotForm F n x (A i) = 0
      rw [CL.dotForm_comm]
      exact congrFun hx i
    have h := hs hy
    rw [LinearMap.mem_ker, CL.dotForm_comm] at h
    exact h

/-- The matrix rows generate the kernel's dot-product orthogonal complement. -/
theorem span_rows_eq_perp_ker (A : Matrix (Fin m) (Fin n) F) :
    Submodule.span F (Set.range A) = CL.perp A.mulVecLin.ker := by
  rw [← perp_span_rows A, CL.perp_perp]

/-- Membership in the supplied row span, tested by exact canonical reduction.
The zero vector has the input vector's width, so malformed widths do not become
an implicit promise about the program's termination. -/
def rowSpaceCheck : PolyTimeFun (List BitStr × BitStr) Bool :=
  SAT.ArrayProg.eqBits.comp (AuxiliaryCanonical.canonicalProg.pair
    ((map (const false)).comp snd))

theorem rowSpaceCheck_correct (vs : List (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    rowSpaceCheck (vs.map vectorBits, vectorBits v) = true ↔
      v ∈ Submodule.span (ZMod 2) {x | x ∈ vs} := by
  change decide (AuxiliaryCanonical.canonicalProg (vs.map vectorBits, vectorBits v) =
    (vectorBits v).map (fun _ => false)) = true ↔ _
  rw [decide_eq_true_eq, AuxiliaryCanonical.canonicalProg_correct]
  have hz : (vectorBits v).map (fun _ => false) = vectorBits (0 : Fin n → ZMod 2) := by
    simp [vectorBits, bit]
  have hinj : Function.Injective (vectorBits (n := n)) := by
    intro x y h
    simpa only [vectorValue_vectorBits] using congrArg (vectorValue n) h
  rw [hz, hinj.eq_iff]
  change v ∈ (CL.canonLin (Submodule.span (ZMod 2) {x | x ∈ vs})).ker ↔ _
  rw [CL.ker_canonLin]

/-- The executable test is independent of the choice of quotient representatives:
it detects the dot-product orthogonal complement of the matrix kernel. -/
theorem rowSpaceCheck_matrix (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    rowSpaceCheck (matrixBits A, vectorBits v) = true ↔ v ∈ CL.perp A.mulVecLin.ker := by
  have hr : {x | x ∈ List.ofFn A} = Set.range A := by
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  have hb : matrixBits A = (List.ofFn A).map vectorBits := by
    simp only [matrixBits, List.map_ofFn, Function.comp_def]
  rw [hb, rowSpaceCheck_correct, hr, span_rows_eq_perp_ker]

end MIPRE.Introspection.AuxiliaryDual
end

end

/- MIPRE.Foundations.Introspection.RegisterCoordinates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The concrete coordinate splits for nested CL registers -/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting an ambient assignment into a register and its complement. -/
def ambientSplit (V : Finset ι) : (ι → F) ≃ (V → F) × (↥(Vᶜ) → F) where
  toFun v := (fun i => v i, fun i => v i)
  invFun p i := if h : i ∈ V then p.1 ⟨i, h⟩ else p.2 ⟨i, mem_compl.mpr h⟩
  left_inv v := by funext i; dsimp only; split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [dif_pos i.property]
    · funext i
      simp only [dif_neg (mem_compl.mp i.property)]

/-- Split `V` into the selected coordinates `U`, enumerated by `Fin`, and `V \ U`.
This is an actual coordinate restriction and assembly, rather than a cardinality choice. -/
def coordinateSplit (U V : Finset ι) (hUV : U ⊆ V) :
    (V → F) ≃ (Fin (Fintype.card U) → F) × (↥(V \ U) → F) where
  toFun v := (fun j => v ⟨(Fintype.equivFin U).symm j,
    hUV ((Fintype.equivFin U).symm j).property⟩,
    fun i => v ⟨i, (mem_sdiff.mp i.property).1⟩)
  invFun p i := if h : i.val ∈ U then p.1 (Fintype.equivFin U ⟨i, h⟩)
    else p.2 ⟨i, mem_sdiff.mpr ⟨i.property, h⟩⟩
  left_inv v := by
    funext i
    dsimp only
    split <;> simp only [Equiv.symm_apply_apply]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp only [dif_pos ((Fintype.equivFin U).symm j).property]
      change p.1 ((Fintype.equivFin U) ((Fintype.equivFin U).symm j)) = p.1 j
      rw [Equiv.apply_symm_apply]
    · funext i
      simp only [dif_neg (mem_sdiff.mp i.property).2]

variable [Field F]

/-- Insert an enumerated vector into its ambient register, setting all other coordinates to zero. -/
def coordinateInsert (U : Finset ι) : (Fin (Fintype.card U) → F) →ₗ[F] (ι → F) where
  toFun v i := if h : i ∈ U then v (Fintype.equivFin U ⟨i, h⟩) else 0
  map_add' v w := by funext i; by_cases hi : i ∈ U <;> simp [hi]
  map_smul' c v := by funext i; by_cases hi : i ∈ U <;> simp [hi]

/-- Restrict the ambient assignment to the enumerated register. -/
def coordinateRestrict (U : Finset ι) : (ι → F) →ₗ[F] (Fin (Fintype.card U) → F) where
  toFun v j := v ((Fintype.equivFin U).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinateRestrict_insert (U : Finset ι)
    (v : Fin (Fintype.card U) → F) : coordinateRestrict U (coordinateInsert U v) = v := by
  funext j
  simp only [coordinateRestrict, coordinateInsert, LinearMap.coe_mk, AddHom.coe_mk,
    dif_pos ((Fintype.equivFin U).symm j).property]
  change v ((Fintype.equivFin U) ((Fintype.equivFin U).symm j)) = v j
  rw [Equiv.apply_symm_apply]

theorem coordinateInsert_restrict (U : Finset ι) (v : ι → F) :
    coordinateInsert U (coordinateRestrict U v) = CL.proj U v := by
  funext i
  by_cases hi : i ∈ U
  · simp only [coordinateInsert, coordinateRestrict, LinearMap.coe_mk, AddHom.coe_mk,
      dif_pos hi, Equiv.symm_apply_apply, CL.proj_apply, if_pos hi]
  · simp only [coordinateInsert, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi,
      CL.proj_apply, if_neg hi]

/-- The paper's map on `U` in the coordinate presentation used by the Pauli library. -/
def coordinateLinear {U : Finset ι} (L : CL.RegLinear F U) :
    (Fin (Fintype.card U) → F) →ₗ[F] (Fin (Fintype.card U) → F) :=
  coordinateRestrict U ∘ₗ L.toLinearMap ∘ₗ coordinateInsert U

/-- Restricting the ambient CL linear map commutes with passing to register coordinates. -/
theorem coordinateLinear_restrict {U : Finset ι} (L : CL.RegLinear F U) (v : ι → F) :
    coordinateLinear L (coordinateRestrict U v) = coordinateRestrict U (L v) := by
  simp only [coordinateLinear, LinearMap.comp_apply, coordinateInsert_restrict,
    CL.RegLinear.toLinearMap_apply, CL.RegLinear.apply_proj]

/-- Reassembling the coordinate result recovers the original CL linear map exactly. -/
theorem coordinateInsert_linear {U : Finset ι} (L : CL.RegLinear F U)
    (v : Fin (Fintype.card U) → F) :
    coordinateInsert U (coordinateLinear L v) = L (coordinateInsert U v) := by
  simp only [coordinateLinear, LinearMap.comp_apply, coordinateInsert_restrict,
    CL.RegLinear.toLinearMap_apply, CL.RegLinear.proj_apply]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryChecks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The concrete auxiliary introspection checks

These are the finite predicates in the sampling, hiding and original-game
tests. They operate on parsed answers. Byte parsing, the global length checks,
and clocked calls to the original programs are separate machine obligations.
In particular, prefixes are read from a claimed output without applying its
CL map again, and both tail projections in a hiding edge use the later answer.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

variable {F ι A : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

namespace CLChecks

/-- Registers visited while reading the first `k` components of a claimed output. -/
def prefixRegister : {ℓ : ℕ} → CL.CLFun F ι ℓ → ℕ → (ι → F) → Finset ι
  | _, _, 0, _ => ∅
  | _, .zero, _ + 1, _ => ∅
  | _, .cons S _ next, k + 1, y =>
      S ∪ prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y)

/-- The dual linear readout at a selected stage, in its actual local coordinates. -/
def dualReadout : {ℓ : ℕ} → CL.CLFun F ι ℓ → ℕ → (ι → F) → (ι → F) → (ι → F)
  | _, .zero, _, _, _ => 0
  | _, .cons S L _, 0, _, x =>
      coordinateInsert S (CL.lperp (coordinateLinear L) (coordinateRestrict S x))
  | _, .cons S _ next, k + 1, y, x =>
      dualReadout (next (CL.proj S y)) k (CL.proj Sᶜ y) x

/-- Even an arbitrary claimed output selects registers inside the presentation's support. -/
theorem prefixRegister_subset {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) : prefixRegister P k y ⊆ T := by
  induction P generalizing T k y with
  | zero => cases k <;> simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      apply union_subset hP.1
      exact (ih _ (hP.2 _) k _).trans sdiff_subset

/-- Claimed-output prefix extraction is exactly projection onto the selected registers. -/
theorem proj_prefixRegister {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    CL.proj (prefixRegister P k y) y = P.outputPrefix k y := by
  induction P generalizing T k y with
  | zero => cases k <;> simp [prefixRegister, CL.CLFun.outputPrefix]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      have hU := prefixRegister_subset (hP.2 (CL.proj S y)) k (CL.proj Sᶜ y)
      have hc : prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y) ⊆ Sᶜ := by
        intro i hi
        exact mem_compl.mpr (mem_sdiff.mp (hU hi)).2
      have hd : Disjoint S (prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y)) :=
        disjoint_of_subset_right hc disjoint_compl_right
      rw [prefixRegister, CL.proj_union_of_disjoint hd, CL.CLFun.outputPrefix_cons,
        ← ih _ (hP.2 _) k (CL.proj Sᶜ y), CL.proj_proj_of_subset hc]

/-- Every full-length claimed output selects the full partition, including nonimage outputs. -/
theorem prefixRegister_full {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.ExactlyOn T) (y : ι → F) : prefixRegister P ℓ y = T := by
  induction P generalizing T y with
  | zero => simpa [prefixRegister] using hP.symm
  | cons S L next ih =>
    rw [prefixRegister, ih _ (hP.2 _) _]
    exact union_sdiff_of_subset hP.1

/-- The sampling-introspection check retains the original answer as well as the question. -/
def sampling (P : CL.CLFun F ι ℓ) (u v : (ι → F) × A) : Prop :=
  u.1 = P.eval v.1 ∧ u.2 = v.2

/-- The reading-introspection check forgets only the dual readout. -/
def reading (u : (ι → F) × A) (v : (ι → F) × (ι → F) × A) : Prop :=
  u.1 = v.1 ∧ u.2 = v.2.2

/-- The last hiding measurement and Read agree on the earlier question and full dual answer. -/
def hidingRead (P : CL.CLFun F ι ℓ)
    (u : (ι → F) × (ι → F) × (ι → F)) (v : (ι → F) × (ι → F) × A) : Prop :=
  P.outputPrefix (ℓ - 1) u.1 = P.outputPrefix (ℓ - 1) v.1 ∧ u.2.1 = v.2.1

/-- The four comparisons on the edge from hiding level `k+1` to `k+2`.
The later player's question fixes both tail projections and the new dual map. -/
def hidingNext (P : CL.CLFun F ι ℓ) (k : ℕ)
    (u v : (ι → F) × (ι → F) × (ι → F)) : Prop :=
  P.outputPrefix k u.1 = P.outputPrefix k v.1 ∧
    CL.proj (prefixRegister P (k + 1) v.1) u.2.1 =
      CL.proj (prefixRegister P (k + 1) v.1) v.2.1 ∧
    CL.proj (prefixRegister P (k + 2) v.1)ᶜ u.2.2 =
      CL.proj (prefixRegister P (k + 2) v.1)ᶜ v.2.2 ∧
    CL.proj (P.factorOfPrefix (k + 1) (P.outputPrefix (k + 1) v.1)) v.2.1 =
      dualReadout P (k + 1) v.1 u.2.2

/-- The first hiding edge compares with the Pauli-X answer on the original register. -/
def hidingPauli (P : CL.CLFun F ι ℓ) (x : ι → F)
    (v : (ι → F) × (ι → F) × (ι → F)) : Prop :=
  CL.proj (P.factorOfPrefix 0 0) v.2.1 = dualReadout P 0 0 x ∧
    CL.proj (P.factorOfPrefix 0 0)ᶜ x = CL.proj (P.factorOfPrefix 0 0)ᶜ v.2.2

/-- Acceptance of the full sampling check implies every prefix comparison,
including outcomes outside the honest image on the introspecting side. -/
theorem sampling_prefix {P : CL.CLFun F ι ℓ} (hP : P.SupportedOn univ)
    {u v : (ι → F) × A} (h : sampling P u v) (k : ℕ) :
    (P.outputPrefix k u.1, u.2) = ((P.truncate k).eval v.1, v.2) := by
  rcases h with ⟨hy, ha⟩
  rw [hy, hP.outputPrefix_eval, ha]

/-- The first hiding marginal is exactly the tested coarsening of the Pauli-X answer. -/
theorem hidingPauli_coarse {P : CL.CLFun F ι ℓ} {x : ι → F}
    {v : (ι → F) × (ι → F) × (ι → F)} (h : hidingPauli P x v) :
    (CL.proj (P.factorOfPrefix 0 0) v.2.1, CL.proj (P.factorOfPrefix 0 0)ᶜ v.2.2) =
      (dualReadout P 0 0 x, CL.proj (P.factorOfPrefix 0 0)ᶜ x) :=
  Prod.ext h.1 h.2.symm

/-- The checked adjacent hiding answers share their coarse prefix/dual/tail data. -/
theorem hidingNext_coarse {P : CL.CLFun F ι ℓ} {k : ℕ}
    {u v : (ι → F) × (ι → F) × (ι → F)} (h : hidingNext P k u v) :
    (P.outputPrefix k u.1, CL.proj (prefixRegister P (k + 1) v.1) u.2.1,
      CL.proj (prefixRegister P (k + 2) v.1)ᶜ u.2.2) =
    (P.outputPrefix k v.1, CL.proj (prefixRegister P (k + 1) v.1) v.2.1,
      CL.proj (prefixRegister P (k + 2) v.1)ᶜ v.2.2) :=
  Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)

end CLChecks

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.SyncMergeByQuestion -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Perfect PCC strategies under question-dependent answer encoding

Answers can be encoded separately at each question. The encoding need only
preserve acceptance for nonzero effects on question pairs of positive weight.
This allows format and range facts supplied by an honest strategy's support.
-/

noncomputable section
namespace MIPRE.SyncStrategy
open Matrix Finset Classical
variable {X A B : Type*} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {G : SynchronousGame X A}

/-- Group outcomes using the encoder appropriate to each question. -/
def mergeAnswersByQuestion (S : SyncStrategy G) (H : SynchronousGame X B)
    (f : X → A → B) : SyncStrategy H :=
  ⟨S.d,S.d_pos,S.P.mergeByQuestion f⟩

theorem isPCC_mergeAnswersByQuestion (S : SyncStrategy G) (H : SynchronousGame X B)
    (f : X → A → B) (hμ : ∀ x y, H.μ x y = G.μ x y) (hS : S.IsPCC) :
    (S.mergeAnswersByQuestion H f).IsPCC := by
  intro x y hxy a b
  rw [hμ] at hxy
  change (S.P.mergeByQuestion f).M x a * (S.P.mergeByQuestion f).M y b =
    (S.P.mergeByQuestion f).M y b * (S.P.mergeByQuestion f).M x a
  simp only [ProjectiveMeasurement.mergeByQuestion_M, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hS x y hxy v u

/-- Perfect play survives any encoder that preserves accepted supported pairs. -/
theorem perfect_mergeAnswersByQuestion (S : SyncStrategy G) (H : SynchronousGame X B)
    (f : X → A → B) (hμ : ∀ x y, H.μ x y = G.μ x y)
    (hD : ∀ x y a b, 0 < G.μ x y → S.P.M x a ≠ 0 → S.P.M y b ≠ 0 →
      G.D x y a b = true → H.D x y (f x a) (f y b) = true)
    (hv : S.value = 1) : (S.mergeAnswersByQuestion H f).value = 1 := by
  rw [value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro x y hxy a b hr
  rw [hμ] at hxy
  change ((normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos))
    ((S.P.mergeByQuestion f).M x a * (S.P.mergeByQuestion f).M y b)).re = 0
  rw [S.normalizedTrace_re_eq_ntr]
  simp only [ProjectiveMeasurement.mergeByQuestion_M, Finset.sum_mul, Finset.mul_sum, ntr_sum]
  apply Finset.sum_eq_zero
  intro v hv'
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hu0 : S.P.M x u = 0
  · simp [hu0]
  by_cases hv0 : S.P.M y v = 0
  · simp [hv0]
  have hd : G.D x y u v = false := by
    cases hd : G.D x y u v with
    | false => rfl
    | true =>
      have hh := hD x y u v hxy hu0 hv0 hd
      rw [(mem_filter.mp hu).2,(mem_filter.mp hv').2,hr] at hh
      cases hh
  rw [ntr_fin]
  exact S.re_eq_zero_of_value_eq_one hv hxy hd

end MIPRE.SyncStrategy

end
end

/- MIPRE.Foundations.Introspection.TypedPredicate -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The parsed typed introspection predicate

This supplies the actual finite decision predicate, including both orientations
of every auxiliary test and the original game test. The Pauli predicate and
its X/Z answer projection are supplied by the Pauli test. This semantic layer
does not assert the remaining byte parser, answer clock, or program compiler.
-/

namespace MIPRE.Introspection

/-- The four parsed answer formats. Sample and Introspect share the pair format. -/
inductive ParsedAnswer (V A P : Type*)
  | pauli (a : P)
  | pair (y : V) (a : A)
  | read (y yp : V) (a : A)
  | hide (y yp x : V)
  deriving DecidableEq, Fintype

noncomputable section

namespace TypedPredicate

open Classical

variable {PauliType PauliAnswer F ι A : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Check the parsed answer constructor against the question type. -/
def fits : QuestionType PauliType ℓ → ParsedAnswer (ι → F) A PauliAnswer → Bool
  | .inl _, .pauli _ => true
  | .inr (.introspect, _), .pair _ _ => true
  | .inr (.sample, _), .pair _ _ => true
  | .inr (.read, _), .read _ _ _ => true
  | .inr (.hide _, _), .hide _ _ _ => true
  | _, _ => false

/-- One orientation of all sampling/hiding/game comparisons.
The caller checks both orientations, as required by the symmetric type graph. -/
def directed (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool) :
    QuestionType PauliType ℓ → QuestionType PauliType ℓ →
      ParsedAnswer (ι → F) A PauliAnswer → ParsedAnswer (ι → F) A PauliAnswer → Bool
  | .inl p, .inr (.sample, _), .pauli a, .pair z _ =>
      if p = Z then decide (projectPauli a = z) else true
  | .inr (.introspect, w), .inr (.sample, v), .pair y a, .pair z b =>
      if w = v then decide (CLChecks.sampling (L w) (y, a) (z, b)) else true
  | .inr (.introspect, w), .inr (.read, v), .pair y a, .read z zp b =>
      if w = v then decide (CLChecks.reading (y, a) (z, zp, b)) else true
  | .inr (.hide k, w), .inr (.read, v), .hide y yp x, .read z zp a =>
      if w = v ∧ k.val + 1 = ℓ then decide (CLChecks.hidingRead (L w) (y, yp, x) (z, zp, a))
      else true
  | .inr (.hide k, w), .inr (.hide j, v), .hide y yp x, .hide z zp t =>
      if w = v ∧ k.val + 1 = j.val then
        decide (CLChecks.hidingNext (L w) k.val (y, yp, x) (z, zp, t)) else true
  | .inl p, .inr (.hide k, w), .pauli a, .hide y yp x =>
      if p = X ∧ k.val = 0 then decide (CLChecks.hidingPauli (L w) (projectPauli a) (y, yp, x))
      else true
  | .inr (.introspect, false), .inr (.introspect, true), .pair x a, .pair y b => D x y a b
  | _, _, _, _ => true

/-- The actual parsed predicate: format, consistency, Pauli, and both auxiliary orientations. -/
def check (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (t u : QuestionType PauliType ℓ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer) : Bool :=
  fits t a && fits u b && (if t = u then decide (a = b) else true) &&
    (match t, u, a, b with | .inl p, .inl q, .pauli x, .pauli y => DP p q x y | _, _, _, _ => true) &&
    directed L X Z projectPauli D t u a b && directed L X Z projectPauli D u t b a

variable (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)

/-- Accepted answers have the correct constructors on both sides. -/
theorem check_formats {t u : QuestionType PauliType ℓ}
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : check L X Z projectPauli D DP t u a b = true) : fits t a = true ∧ fits u b = true := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

/-- Accepted equal-type questions have exactly equal parsed answers. -/
theorem check_consistency {t : QuestionType PauliType ℓ}
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : check L X Z projectPauli D DP t t a b = true) : a = b := by
  simp only [check, Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- Accepted introspection/sample answers satisfy the original full CL relation. -/
theorem check_sampling (w : Bool) {y z : ι → F} {a b : A}
    (h : check L X Z projectPauli D DP (.inr (.introspect, w)) (.inr (.sample, w))
      (.pair y a) (.pair z b) = true) : y = (L w).eval z ∧ a = b := by
  simp [check, fits, directed, CLChecks.sampling] at h
  exact @of_decide_eq_true _ (Classical.propDecidable _) h

/-- Therefore acceptance enforces every marginal check on the complete answer alphabet. -/
theorem check_sampling_prefix (w : Bool) (hL : (L w).SupportedOn Finset.univ)
    {y z : ι → F} {a b : A}
    (h : check L X Z projectPauli D DP (.inr (.introspect, w)) (.inr (.sample, w))
      (.pair y a) (.pair z b) = true) (k : ℕ) :
    ((L w).outputPrefix k y, a) = (((L w).truncate k).eval z, b) :=
  CLChecks.sampling_prefix (u := (y, a)) (v := (z, b)) hL
    (check_sampling L X Z projectPauli D DP w h) k

/-- The reading edge preserves the introspected question and answer. -/
theorem check_reading (w : Bool) {y z zp : ι → F} {a b : A}
    (h : check L X Z projectPauli D DP (.inr (.introspect, w)) (.inr (.read, w))
      (.pair y a) (.read z zp b) = true) : y = z ∧ a = b := by
  simp [check, fits, directed, CLChecks.reading] at h
  exact @of_decide_eq_true _ (Classical.propDecidable _) h

/-- The cross-introspection edge runs precisely the original decision predicate. -/
theorem check_game (x y : ι → F) (a b : A) :
    check L X Z projectPauli D DP (.inr (.introspect, false)) (.inr (.introspect, true))
      (.pair x a) (.pair y b) = D x y a b := by
  simp [check, fits, directed]

/-- Reversing the players on that edge retains the original Alice/Bob argument order. -/
theorem check_game_reversed (x y : ι → F) (a b : A) :
    check L X Z projectPauli D DP (.inr (.introspect, true)) (.inr (.introspect, false))
      (.pair y b) (.pair x a) = D x y a b := by
  simp [check, fits, directed]

/-- Acceptance includes the auxiliary check in the displayed player order. -/
theorem check_directed {t u : QuestionType PauliType ℓ}
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : check L X Z projectPauli D DP t u a b = true) :
    directed L X Z projectPauli D t u a b = true := by
  simp only [check, Bool.and_eq_true] at h
  exact h.1.2

/-- Acceptance also includes the auxiliary check with the players reversed. -/
theorem check_directed_reversed {t u : QuestionType PauliType ℓ}
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : check L X Z projectPauli D DP t u a b = true) :
    directed L X Z projectPauli D u t b a = true := by
  simp only [check, Bool.and_eq_true] at h
  exact h.2

/-- The last hiding level and Read have the tested common prefix and full dual answer. -/
theorem check_hiding_read (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ)
    {y yp x z zp : ι → F} {a : A}
    (h : check L X Z projectPauli D DP (.inr (.hide k, w)) (.inr (.read, w))
      (.hide y yp x) (.read z zp a) = true) :
    CLChecks.hidingRead (L w) (y, yp, x) (z, zp, a) := by
  have hd := check_directed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- The reversed Read/hiding edge retains the same earlier-prefix convention. -/
theorem check_hiding_read_reversed (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ)
    {y yp x z zp : ι → F} {a : A}
    (h : check L X Z projectPauli D DP (.inr (.read, w)) (.inr (.hide k, w))
      (.read z zp a) (.hide y yp x) = true) :
    CLChecks.hidingRead (L w) (y, yp, x) (z, zp, a) := by
  have hd := check_directed_reversed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- Accepted consecutive hiding answers satisfy all four source comparisons. -/
theorem check_hiding_next (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    {y yp x z zp t : ι → F}
    (h : check L X Z projectPauli D DP (.inr (.hide k, w)) (.inr (.hide j, w))
      (.hide y yp x) (.hide z zp t) = true) :
    CLChecks.hidingNext (L w) k.val (y, yp, x) (z, zp, t) := by
  have hd := check_directed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- Reversing the players does not change which hiding answer fixes the later register. -/
theorem check_hiding_next_reversed (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    {y yp x z zp t : ι → F}
    (h : check L X Z projectPauli D DP (.inr (.hide j, w)) (.inr (.hide k, w))
      (.hide z zp t) (.hide y yp x) = true) :
    CLChecks.hidingNext (L w) k.val (y, yp, x) (z, zp, t) := by
  have hd := check_directed_reversed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- The Pauli-X/hiding-first edge checks the dual first register and the untouched tail. -/
theorem check_hiding_pauli (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    {a : PauliAnswer} {y yp x : ι → F}
    (h : check L X Z projectPauli D DP (.inl X) (.inr (.hide k, w))
      (.pauli a) (.hide y yp x) = true) :
    CLChecks.hidingPauli (L w) (projectPauli a) (y, yp, x) := by
  have hd := check_directed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- The reversed first hiding edge has the same dual-map and tail comparisons. -/
theorem check_hiding_pauli_reversed (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    {a : PauliAnswer} {y yp x : ι → F}
    (h : check L X Z projectPauli D DP (.inr (.hide k, w)) (.inl X)
      (.hide y yp x) (.pauli a) = true) :
    CLChecks.hidingPauli (L w) (projectPauli a) (y, yp, x) := by
  have hd := check_directed_reversed L X Z projectPauli D DP h
  simp only [directed, hk, and_self, ↓reduceIte] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

end TypedPredicate
end
end MIPRE.Introspection

end

/- MIPRE.Foundations.Introspection.HonestFirstHide -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The honest first hiding measurement

At the first hiding type no Z-prefix has yet been measured. The honest
measurement is exactly a coarse-graining of the full Pauli-X measurement:
read the dual map on the first CL register and retain the untouched X tail.
This constructs the measurement and proves perfect acceptance and commutation
on the Pauli-X/first-Hide edge, on the entire answer alphabet.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

def firstHideAnswer (P : CL.CLFun F ι ℓ) (x : ι → F) : (ι → F) × (ι → F) × (ι → F) :=
  (0, CLChecks.dualReadout P 0 0 x, CL.proj (P.factorOfPrefix 0 0)ᶜ x)

theorem dualReadout_first_supported (P : CL.CLFun F ι ℓ) (x : ι → F) :
    CL.proj (P.factorOfPrefix 0 0) (CLChecks.dualReadout P 0 0 x) =
      CLChecks.dualReadout P 0 0 x := by
  cases P with
  | zero => simp [CLChecks.dualReadout]
  | cons S L next =>
    simp only [CL.CLFun.factorOfPrefix_cons_zero, CLChecks.dualReadout]
    ext i
    by_cases hi : i ∈ S <;> simp [CL.proj_apply, coordinateInsert, hi]

/-- The reported dual value and untouched tail satisfy the source test exactly. -/
theorem firstHideAnswer_check (P : CL.CLFun F ι ℓ) (x : ι → F) :
    CLChecks.hidingPauli P x (firstHideAnswer P x) := by
  exact ⟨dualReadout_first_supported P x, (CL.proj_proj_self _ x).symm⟩

def firstHideOp (P : CL.CLFun F ι ℓ) (v : (ι → F) × (ι → F) × (ι → F)) :
    Matrix (ι → F) (ι → F) ℂ := synOf wX (firstHideAnswer P) v

/-- The first hiding family is an actual PVM, including zero outcomes off the honest image. -/
theorem firstHideOp_isPVM (P : CL.CLFun F ι ℓ) : IsPVM (firstHideOp P) := by
  have hX : IsPVM (proj (wX (F := F) (n := ι))) :=
    ⟨proj_conjTranspose isWeylFamily_wX,
      fun x => by rw [proj_mul_proj isWeylFamily_wX, if_pos rfl], sum_proj isWeylFamily_wX⟩
  exact hX.coarse (firstHideAnswer P)

/-- Pauli-X followed by first-Hide retains exactly the selected coarse label. -/
theorem pauli_mul_firstHide (P : CL.CLFun F ι ℓ) (x : ι → F)
    (v : (ι → F) × (ι → F) × (ι → F)) :
    proj wX x * firstHideOp P v = if firstHideAnswer P x = v then proj wX x else 0 := by
  unfold firstHideOp synOf
  rw [Finset.mul_sum]
  simp only [proj_mul_proj isWeylFamily_wX]
  by_cases h : firstHideAnswer P x = v
  · rw [if_pos h, Finset.sum_eq_single_of_mem x (by simp [h])]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    have hxy : x ≠ y := by
      intro he
      subst y
      exact h (Finset.mem_filter.mp hy).2
    simp [hxy]

/-- The honest Pauli-X and first hiding operators commute on all answer labels. -/
theorem pauli_firstHide_commute (P : CL.CLFun F ι ℓ) (x : ι → F)
    (v : (ι → F) × (ι → F) × (ι → F)) : Commute (proj wX x) (firstHideOp P v) := by
  show _ * _ = _ * _
  unfold firstHideOp synOf
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [proj_mul_proj isWeylFamily_wX, proj_mul_proj isWeylFamily_wX]
  by_cases h : x = y
  · subst y; rfl
  · simp [h, Ne.symm h]

/-- Every answer pair rejected on the first hiding edge has zero operator product. -/
theorem firstHide_reject_zero (P : CL.CLFun F ι ℓ) (x : ι → F)
    (v : (ι → F) × (ι → F) × (ι → F)) (h : ¬ CLChecks.hidingPauli P x v) :
    proj wX x * firstHideOp P v = 0 := by
  rw [pauli_mul_firstHide, if_neg]
  intro hv
  exact h (hv ▸ firstHideAnswer_check P x)

/-- The actual parsed Pauli-X/first-Hide predicate is the tested relation used above. -/
theorem firstHide_typed_check {P A : Type*} (L : Bool → CL.CLFun F ι ℓ)
    (X Z : P) (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (x : ι → F) (v : (ι → F) × (ι → F) × (ι → F)) :
    TypedPredicate.check L X Z id D DP (.inl X) (.inr (.hide k, w))
      (.pauli x) (.hide v.1 v.2.1 v.2.2) = decide (CLChecks.hidingPauli (L w) x v) := by
  simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed, hk]

/-- A rejection by the full parsed predicate has zero honest operator product. -/
theorem firstHide_typed_reject_zero {P A : Type*} (L : Bool → CL.CLFun F ι ℓ)
    (X Z : P) (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (x : ι → F) (v : (ι → F) × (ι → F) × (ι → F))
    (h : TypedPredicate.check L X Z id D DP (.inl X) (.inr (.hide k, w))
      (.pauli x) (.hide v.1 v.2.1 v.2.2) = false) :
    proj wX x * firstHideOp (L w) v = 0 := by
  rw [firstHide_typed_check L X Z D DP w k hk] at h
  exact firstHide_reject_zero (L w) x v (of_decide_eq_false h)

end MIPRE.Introspection.Honest

end
end


