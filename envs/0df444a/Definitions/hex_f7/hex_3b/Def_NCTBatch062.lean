-- Prove2me | Definitions.hex_f7.hex_3b.Def_NCTBatch062
-- name    : NCTBatch062
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:15.788598+00:00
-- url     : https://prove2.me/theorems/f73b72e8-440f-52dc-b824-e77604e8e035
-- title:
--   Bipartite states and the soundness of oracularization
-- statement:
--   Two commuting operator representations on a common state describe the two players. Conditional failure probabilities for positive operator valued measurements control the value of the strategy obtained by reading the answers through an oracle.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/POVMValue.lean
--   Companion modules in the same revision include MIPRE.Foundations.BipartiteModel, MIPRE.Foundations.OracularSound.

import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_ee.hex_fe.Def_NCTSof04

/- MIPRE.Foundations.BipartiteModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# The bipartite model: a state and two commuting representations

The stage analyses of compression are bipartite and vector-state: a unit vector, the first
player's operators and the second player's, the two families commuting, and never a trace
(`reports/co-generalization-audit.md`). Their common generalization, the model of Phase 1 of
`planning/mipco-track.md`, is a **bipartite model** (`BipartiteModel`): a state model
(`MIPRE/Foundations/StateModel.lean`: a Hilbert space `H`, a state `ψ`, and a `⋆`-algebra `𝒞`
represented on `H`) with two `⋆`-algebras `𝒜` (the first player's) and `ℬ` (the second
player's) mapped into `𝒞` by `⋆`-homomorphisms `πA` and `πB` whose images commute. That `ψ` is a
unit vector is a hypothesis of the results that need it, as in the matrix calculus.

The players' operators are elements of `𝒜` and of `ℬ`. So a product, a sum or an adjoint of one
player's operators is again one of that player's, and it commutes with the other player's for
free: this is what the matrix analyses get from writing the two players' operators on the two
factors of a tensor product, and what lets them be read in this model unchanged. There are two
instances.

* **The tensor-product model** `BipartiteModel.tensor ψ`: `𝒞 = M_{dA × dB}(ℂ)`, `𝒜 = M_{dA}(ℂ)`,
  `ℬ = M_{dB}(ℂ)`, `πA = aOp` and `πB = bOp`, the Kronecker embeddings of
  `MIPRE/Foundations/OpBound.lean`, and `𝒞` acting on `EuclideanSpace ℂ (dA × dB)`. Its products
  and sums are literally the matrix ones, so the matrix calculus is the model's calculus with
  nothing to translate (`snorm_tensor`, `qform_tensor`, `bnd_tensor`).
* **The commuting-operator model** `CommutingOperatorStrategy.toModel S`: `𝒞 = B(H)`, `𝒜` the
  commutant of the second player's operators and `ℬ` the commutant of `𝒜`. They commute by
  construction, contain the two players' operators (`E_mem_aliceAlg`, `F_mem_bobAlg`), and are
  ordered, since a commutant contains the square roots of its positive elements
  (`starOrderedRing_centralizer`): positivity in them is positivity in `B(H)`, which is what the
  measurements of the analyses need.
-/

namespace MIPRE

open scoped InnerProductSpace

universe u v w x

/-- **A bipartite model**: a state model, and two `⋆`-algebras, the first player's and the
second player's, mapped into its algebra by `⋆`-homomorphisms with commuting images. -/
structure BipartiteModel (𝒞 : Type v) (𝒜 : Type w) (ℬ : Type x) [Ring 𝒞] [StarRing 𝒞]
    [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
    extends StateModel.{u} 𝒞 where
  /-- The first player's algebra. -/
  πA : 𝒜 →⋆ₐ[ℂ] 𝒞
  /-- The second player's algebra. -/
  πB : ℬ →⋆ₐ[ℂ] 𝒞
  /-- The two players' operators commute. -/
  commute : ∀ a b, Commute (πA a) (πB b)

namespace BipartiteModel

variable {𝒞 : Type v} {𝒜 : Type w} {ℬ : Type x} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
  [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The model with the two players exchanged. -/
def swap (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) : BipartiteModel.{u} 𝒞 ℬ 𝒜 where
  toStateModel := M.toStateModel
  πA := M.πB
  πB := M.πA
  commute b a := (M.commute a b).symm

@[simp]
theorem swap_toStateModel (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) :
    M.swap.toStateModel = M.toStateModel := rfl

@[simp]
theorem swap_πA (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) : M.swap.πA = M.πB := rfl

@[simp]
theorem swap_πB (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) : M.swap.πB = M.πA := rfl

@[simp]
theorem swap_swap (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) : M.swap.swap = M := rfl

/-- A self-adjoint idempotent of the first player's algebra is bounded by one. -/
theorem bnd_πA_of_isStarProjection (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) {p : 𝒜}
    (hp : IsStarProjection p) : M.Bnd (M.πA p) 1 :=
  M.bnd_one_of_isStarProjection (hp.map M.πA)

/-- A self-adjoint idempotent of the second player's algebra is bounded by one. -/
theorem bnd_πB_of_isStarProjection (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) {q : ℬ}
    (hq : IsStarProjection q) : M.Bnd (M.πB q) 1 :=
  M.bnd_one_of_isStarProjection (hq.map M.πB)

/-! ## The tensor-product model -/

section Tensor

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- `X ↦ X ⊗ 1`, the first factor's matrices acting on the product, as a `⋆`-algebra
homomorphism. -/
noncomputable def aOpStarAlgHom : Matrix dA dA ℂ →⋆ₐ[ℂ] Matrix (dA × dB) (dA × dB) ℂ where
  toFun := aOp
  map_one' := aOp_one
  map_mul' := aOp_mul
  map_zero' := Matrix.zero_kronecker _
  map_add' := aOp_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, aOp_smul, aOp_one, ← Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, aOp_conjTranspose]

/-- `Y ↦ 1 ⊗ Y`, the second factor's matrices acting on the product, as a `⋆`-algebra
homomorphism. -/
noncomputable def bOpStarAlgHom : Matrix dB dB ℂ →⋆ₐ[ℂ] Matrix (dA × dB) (dA × dB) ℂ where
  toFun := bOp
  map_one' := bOp_one
  map_mul' := bOp_mul
  map_zero' := Matrix.kronecker_zero _
  map_add' := bOp_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, bOp_smul, bOp_one, ← Algebra.algebraMap_eq_smul_one]
  map_star' Y := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, bOp_conjTranspose]

@[simp]
theorem aOpStarAlgHom_apply (X : Matrix dA dA ℂ) :
    (aOpStarAlgHom (dB := dB)) X = aOp X := rfl

@[simp]
theorem bOpStarAlgHom_apply (Y : Matrix dB dB ℂ) :
    (bOpStarAlgHom (dA := dA)) Y = bOp Y := rfl

/-- **The tensor-product model** of a vector `ψ` on `ℂ^{dA × dB}`: the first player's matrices
act as `X ⊗ 1`, the second player's as `1 ⊗ Y`, and the product's matrices act on
`EuclideanSpace ℂ (dA × dB)`. -/
noncomputable def tensor (ψ : dA × dB → ℂ) :
    BipartiteModel (Matrix (dA × dB) (dA × dB) ℂ) (Matrix dA dA ℂ) (Matrix dB dB ℂ) where
  toStateModel := StateModel.mat ψ
  πA := aOpStarAlgHom
  πB := bOpStarAlgHom
  commute X Y := aOp_mul_bOp X Y

variable (ψ : dA × dB → ℂ)

@[simp]
theorem tensor_toStateModel : (tensor ψ).toStateModel = StateModel.mat ψ := rfl

@[simp]
theorem tensor_πA (X : Matrix dA dA ℂ) : (tensor ψ).πA X = aOp X := rfl

@[simp]
theorem tensor_πB (Y : Matrix dB dB ℂ) : (tensor ψ).πB Y = bOp Y := rfl

/-- **The matrix state norm is the state norm of the tensor-product model**, by definition. -/
theorem snorm_tensor (T : Matrix (dA × dB) (dA × dB) ℂ) : (tensor ψ).snorm T = snorm ψ T :=
  rfl

/-- **The matrix quadratic form is the quadratic form of the tensor-product model.** -/
theorem qform_tensor (T : Matrix (dA × dB) (dA × dB) ℂ) : (tensor ψ).qform T = qform ψ T :=
  (qform_eq_mat ψ T).symm

/-- **The matrix bound is the bound of the tensor-product model.** -/
theorem bnd_tensor {T : Matrix (dA × dB) (dA × dB) ℂ} {K : ℝ} :
    (tensor ψ).Bnd T K ↔ Bnd T K :=
  (bnd_iff ψ).symm

end Tensor

end BipartiteModel

/-! ## Positive contractions

The facts about an operator between `0` and `1` that the measurements of the analyses need. Each
is a product of two commuting positive operators, which is where the functional calculus of
`B(H)` enters; the players' algebras need not have one. -/

namespace Op

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `P² ≤ P` for `0 ≤ P ≤ 1`: `P (1 - P)` is a product of commuting positive operators. -/
theorem mul_self_le_self {P : H →L[ℂ] H} (h0 : 0 ≤ P) (h1 : P ≤ 1) : P * P ≤ P := by
  have hprod : 0 ≤ P * (1 - P) :=
    ((Commute.one_right P).sub_right (Commute.refl P)).mul_nonneg h0 (sub_nonneg.2 h1)
  rw [mul_sub, mul_one] at hprod
  exact sub_nonneg.1 hprod

/-- An operator between `0` and `1` is a contraction. -/
theorem bnd_one_of_nonneg_of_le_one {P : H →L[ℂ] H} (h0 : 0 ≤ P) (h1 : P ≤ 1) : Bnd P 1 := by
  refine bnd_one_of_star_mul_self_le ?_
  rw [(IsSelfAdjoint.of_nonneg h0).star_eq]
  exact (mul_self_le_self h0 h1).trans h1

/-- **The difference of two operators between `0` and `1` is a contraction**: `1 - (P - Q)` and
`1 + (P - Q)` are commuting positive operators, and their product is `1 - (P - Q)²`. -/
theorem bnd_one_of_sub {P Q : H →L[ℂ] H} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) : Bnd (P - Q) 1 := by
  refine bnd_one_of_star_mul_self_le ?_
  rw [star_sub, (IsSelfAdjoint.of_nonneg hP0).star_eq, (IsSelfAdjoint.of_nonneg hQ0).star_eq]
  have h1 : 0 ≤ 1 - (P - Q) := by
    rw [show (1 : H →L[ℂ] H) - (P - Q) = (1 - P) + Q by abel]
    exact add_nonneg (sub_nonneg.2 hP1) hQ0
  have h2 : 0 ≤ 1 + (P - Q) := by
    rw [show (1 : H →L[ℂ] H) + (P - Q) = (1 - Q) + P by abel]
    exact add_nonneg (sub_nonneg.2 hQ1) hP0
  have hc : Commute (1 - (P - Q)) (1 + (P - Q)) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).add_right (Commute.refl _))
  have hprod := hc.mul_nonneg h1 h2
  rw [show (1 - (P - Q)) * (1 + (P - Q)) = 1 - (P - Q) * (P - Q) by noncomm_ring] at hprod
  exact sub_nonneg.1 hprod

end Op

/-! ## The commutant of a set of operators is ordered -/

section Commutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A commutant of operators is a star-ordered ring** with the order of `B(H)`: a positive
element is the square of its square root, which commutes with everything the element commutes
with and so lies in the commutant. -/
theorem starOrderedRing_centralizer (s : Set (H →L[ℂ] H)) :
    StarOrderedRing (StarSubalgebra.centralizer ℂ s) := by
  refine StarOrderedRing.of_nonneg_iff' (fun {x y} hxy z => ?_) (fun x => ⟨fun hx => ?_, ?_⟩)
  · show ((z : H →L[ℂ] H) + x) ≤ (z : H →L[ℂ] H) + y
    exact add_le_add_right (show (x : H →L[ℂ] H) ≤ y from hxy) _
  · have hx' : (0 : H →L[ℂ] H) ≤ x := hx
    have hmem : CFC.sqrt (x : H →L[ℂ] H) ∈ StarSubalgebra.centralizer ℂ s := by
      rw [StarSubalgebra.mem_centralizer_iff]
      intro g hg
      have hxg := ((StarSubalgebra.mem_centralizer_iff ℂ).1 x.2) g hg
      exact ⟨(Commute.cfcₙ_nnreal hxg.1.symm _).eq.symm,
        (Commute.cfcₙ_nnreal hxg.2.symm _).eq.symm⟩
    refine ⟨⟨CFC.sqrt (x : H →L[ℂ] H), hmem⟩, Subtype.ext ?_⟩
    show (x : H →L[ℂ] H) = star (CFC.sqrt (x : H →L[ℂ] H)) * CFC.sqrt (x : H →L[ℂ] H)
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, CFC.sqrt_mul_sqrt_self _ hx']
  · rintro ⟨r, rfl⟩
    show (0 : H →L[ℂ] H) ≤ star (r : H →L[ℂ] H) * r
    exact star_mul_self_nonneg _

end Commutant

/-! ## The commuting-operator model -/

namespace CommutingOperatorStrategy

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The first player's algebra: the commutant of the second player's operators. -/
noncomputable def aliceAlg (S : CommutingOperatorStrategy X Y A B) :
    StarSubalgebra ℂ (S.H →L[ℂ] S.H) :=
  StarSubalgebra.centralizer ℂ (Set.range fun p : Y × B => S.F p.1 p.2)

/-- The second player's algebra: the commutant of the first player's algebra. -/
noncomputable def bobAlg (S : CommutingOperatorStrategy X Y A B) :
    StarSubalgebra ℂ (S.H →L[ℂ] S.H) :=
  StarSubalgebra.centralizer ℂ (S.aliceAlg : Set (S.H →L[ℂ] S.H))

noncomputable instance (S : CommutingOperatorStrategy X Y A B) : StarOrderedRing S.aliceAlg :=
  starOrderedRing_centralizer _

noncomputable instance (S : CommutingOperatorStrategy X Y A B) : StarOrderedRing S.bobAlg :=
  starOrderedRing_centralizer _

theorem E_mem_aliceAlg (S : CommutingOperatorStrategy X Y A B) (x : X) (a : A) :
    S.E x a ∈ S.aliceAlg := by
  rw [aliceAlg, StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨⟨y, b⟩, rfl⟩
  rw [(S.F_pos y b).isSelfAdjoint.star_eq]
  exact ⟨(S.commutes x y a b).eq.symm, (S.commutes x y a b).eq.symm⟩

theorem F_mem_bobAlg (S : CommutingOperatorStrategy X Y A B) (y : Y) (b : B) :
    S.F y b ∈ S.bobAlg := by
  rw [bobAlg, StarSubalgebra.mem_centralizer_iff]
  intro g hg
  rw [SetLike.mem_coe] at hg
  have h1 := ((StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨(y, b), rfl⟩).1
  have h2 := ((StarSubalgebra.mem_centralizer_iff ℂ).1 (star_mem hg) _ ⟨(y, b), rfl⟩).1
  exact ⟨h1.symm, h2.symm⟩

/-- **The two players' algebras commute**, by construction. -/
theorem commute_of_mem (S : CommutingOperatorStrategy X Y A B) {a b : S.H →L[ℂ] S.H}
    (ha : a ∈ S.aliceAlg) (hb : b ∈ S.bobAlg) : Commute a b := by
  rw [bobAlg, StarSubalgebra.mem_centralizer_iff] at hb
  exact (hb a ha).1

/-- **The commuting-operator model of a strategy**: its space and state, with `B(H)` as the
algebra, the commutant of the second player's operators as the first player's algebra, and the
commutant of that as the second player's. -/
noncomputable def toModel (S : CommutingOperatorStrategy X Y A B) :
    BipartiteModel (S.H →L[ℂ] S.H) S.aliceAlg S.bobAlg where
  H := S.H
  ψ := S.ψ
  π := StarAlgHom.id ℂ _
  πA := S.aliceAlg.subtype
  πB := S.bobAlg.subtype
  commute a b := S.commute_of_mem a.2 b.2

theorem toModel_ψ_norm (S : CommutingOperatorStrategy X Y A B) : ‖S.toModel.ψ‖ = 1 :=
  S.ψ_norm

@[simp]
theorem toModel_πA (S : CommutingOperatorStrategy X Y A B) (a : S.aliceAlg) :
    S.toModel.πA a = (a : S.H →L[ℂ] S.H) := rfl

@[simp]
theorem toModel_πB (S : CommutingOperatorStrategy X Y A B) (b : S.bobAlg) :
    S.toModel.πB b = (b : S.H →L[ℂ] S.H) := rfl

end CommutingOperatorStrategy

end MIPRE

end

/- MIPRE.Foundations.OracularSound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Soundness of oracularization

Item 2 of blueprint `thm:oracularization` (`lem:oracular-soundness`), at the level of games: a
synchronous strategy of value at least `1 - ε` for `MIPRE.SeededGame.oracular` yields one of
value at least `1 - 24√ε` for the doubled input game.

The loss carries the **single square root** that repair 1 of `rem:oracularization-repairs`
insists on -- an earlier revision of the blueprint wrote `poly(ε)`, which the campaign found
"not merely imprecise but false as stated". It is spent in exactly one place,
`MIPRE.sum_ntr_mul_ge`; everything before it is linear in `ε`.

## The shape of the argument

* **The extracted strategy** (`soundStrategy`) is the two isolated players' own measurements,
  relabelled along `OAns.singlePart` so that an oracle-shaped answer is grouped into one
  distinguished outcome. Relabelling is what makes them *measurements* rather than
  sub-measurements, which is the game-level residue of repair 3; `SyncStrategy.push` does it,
  and a sum over a fibre is a projection because distinct outcomes are orthogonal.
* **The budget** (`budget`) is all that is taken from the hypothesis. Each of the nine ordered
  role pairs carries a ninth of the question weight, so at any one of them a set of outcome
  pairs the decider rejects carries mass at most `9ε` on average over the seed. Three
  instances (`gammaTerm_budget`, `betaTerm_budget`, `alphaTerm_budget`) are used: the oracle's
  own pair is accepted, and each isolated player agrees with the oracle's component.
* **The closeness estimate** (`sqDist_le`, from `MIPRE.sum_hsNormSq_sub_le`) bounds the
  squared Hilbert--Schmidt distance between the oracle's relabelled measurement and the
  product of the two isolated players' by three times the sum of the two disagreements --
  linearly, with no square root.
* **The value comparison** (`valSeed_ge`, from `MIPRE.sum_ntr_mul_ge`) is where the square
  root enters, and one more Cauchy--Schwarz takes the average inside it.

For a synchronous strategy the state is the normalized trace, so the paper's state-dependent
`≈_δ` is the normalized Hilbert--Schmidt distance of `MIPRE/Foundations/Distances.lean`; see
blueprint `rem:distance-state`. `MIPRE/Foundations/Closeness.lean` is that calculus.

## Scope

Nothing here inhabits `MIPRE.Oracularization`: that is done at the level of verifiers, in
`Foundations/Pipeline/Oracularization.lean`, whose bipartite soundness rests on
`Foundations/OracularTensor.lean` rather than on the synchronous argument here. The complexity
clause, the bounded parse and its grouping, the truncation to `B_𝒟(n)` and the level accounting
are all statements about a verifier and none of them appears at this level;
`rem:oracular-game-level` records that.
-/

namespace MIPRE

open Finset Matrix

/-! ## Relabelling an oracularized answer -/

variable {A : Type*} [Inhabited A]

/-- An oracularized answer read as a pair: an oracle's answer is the pair it is, and an
isolated player's answer is grouped into the distinguished outcome `(default, default)`. -/
def OAns.pairPart : OAns A → A × A
  | .pair a b => (a, b)
  | .single _ => (default, default)

/-- An oracularized answer read as a single answer: an isolated player's answer is itself, and
an oracle's pair is grouped into the distinguished outcome `default`. -/
def OAns.singlePart : OAns A → A
  | .single a => a
  | .pair _ _ => default

namespace SeededGame

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype A] [DecidableEq A]
variable (S : SeededGame V A)

/-! ## Averages over the seed

Both question distributions are pushforwards of the uniform distribution on the seed space, so
every sum against them is an average over seeds. -/

omit [Nonempty V] [Fintype A] [DecidableEq A] [Inhabited A] in
/-- The input game's distribution, against a test function: an average over the seed. -/
theorem sum_dist_mul (F : V → V → ℝ) :
    ∑ x, ∑ y, S.dist x y * F x y
      = (Fintype.card V : ℝ)⁻¹ * ∑ z, F (S.LA z) (S.LB z) := by
  have hfib : ∀ p : V × V, (univ.filter fun z => S.LA z = p.1 ∧ S.LB z = p.2)
      = univ.filter fun z => (S.LA z, S.LB z) = p := by
    intro p; ext z; simp [Prod.ext_iff]
  rw [← Fintype.sum_prod_type' fun x y => S.dist x y * F x y]
  calc ∑ p : V × V, S.dist p.1 p.2 * F p.1 p.2
      = ∑ p : V × V, (Fintype.card V : ℝ)⁻¹ *
          ∑ _z ∈ univ.filter fun z => (S.LA z, S.LB z) = p, F p.1 p.2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [dist, hfib p, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ p : V × V,
          ∑ _z ∈ univ.filter fun z => (S.LA z, S.LB z) = p, F p.1 p.2 := by
        rw [Finset.mul_sum]
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ z, F (S.LA z) (S.LB z) := by
        rw [Finset.sum_fiberwise' univ (fun z => (S.LA z, S.LB z)) fun p => F p.1 p.2]

omit [Nonempty V] [Fintype A] [DecidableEq A] [Inhabited A] in
/-- The oracularized game's distribution, against a test function: an average over the ordered
pair of roles and the seed. -/
theorem sum_oDist_mul (F : Role × V → Role × V → ℝ) :
    ∑ p, ∑ q, S.oDist p q * F p q
      = (Fintype.card (Role × Role × V) : ℝ)⁻¹ *
        ∑ s : Role × Role × V, F (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) := by
  simp only [oDist]
  rw [← Fintype.sum_prod_type' fun p q =>
    (∑ s : Role × Role × V, (Fintype.card (Role × Role × V) : ℝ)⁻¹ *
      if (S.oquestion s.1 s.2.2, S.oquestion s.2.1 s.2.2) = (p, q) then 1 else 0) * F p q]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single_of_mem
    (S.oquestion s.1 s.2.2, S.oquestion s.2.1 s.2.2) (mem_univ _)]
  · simp
  · intro pq _ hne
    simp [Ne.symm hne]

/-! ## The three relabelled families, and the extracted strategy -/

variable {S}

/-- The oracle's measurement, read as a measurement on answer *pairs*: the shape failures are
grouped into the distinguished outcome `(default, default)`, which is what makes it a
measurement rather than a sub-measurement (repair 3 of `rem:oracularization-repairs`, at the
game level). -/
noncomputable def oFam (N : SyncStrategy S.oracular) (z : V) (p : A × A) :
    Matrix (Fin N.d) (Fin N.d) ℂ := (N.push OAns.pairPart).M (.oracle, z) p

/-- Alice's own measurement, with the oracle-shaped answers grouped into `default`. -/
noncomputable def cFam (N : SyncStrategy S.oracular) (x : V) (a : A) :
    Matrix (Fin N.d) (Fin N.d) ℂ := (N.push OAns.singlePart).M (.alice, x) a

/-- Bob's own measurement, with the oracle-shaped answers grouped into `default`. -/
noncomputable def dFam (N : SyncStrategy S.oracular) (y : V) (b : A) :
    Matrix (Fin N.d) (Fin N.d) ℂ := (N.push OAns.singlePart).M (.bob, y) b

/-- The isolated players' measurements as one projective measurement on the doubled input
game's questions. -/
noncomputable def sideMeas (N : SyncStrategy S.oracular) :
    ProjectiveMeasurement (Bool × V) A (Matrix (Fin N.d) (Fin N.d) ℂ) where
  M p a := (N.push OAns.singlePart).M
    (if p.1 then (Role.bob, p.2) else (Role.alice, p.2)) a
  selfAdjoint _p a := (N.push OAns.singlePart).selfAdjoint _ a
  projective _p a := (N.push OAns.singlePart).projective _ a
  normalized _p := (N.push OAns.singlePart).normalized _

/-- **The extracted strategy** for the input game: the two isolated players keep their own
measurements. -/
noncomputable def soundStrategy (N : SyncStrategy S.oracular) :
    SyncStrategy S.toGame.doubled where
  d := N.d
  d_pos := N.d_pos
  P := sideMeas N

@[simp] theorem soundStrategy_d (N : SyncStrategy S.oracular) : (soundStrategy N).d = N.d := rfl

@[simp] theorem soundStrategy_false (N : SyncStrategy S.oracular) (x : V) (a : A) :
    (soundStrategy N).P.M (false, x) a = cFam N x a := rfl

@[simp] theorem soundStrategy_true (N : SyncStrategy S.oracular) (y : V) (b : A) :
    (soundStrategy N).P.M (true, y) b = dFam N y b := rfl

/-! ## The two values, as averages over the seed -/

/-- The extracted strategy's value. -/
theorem soundStrategy_value (N : SyncStrategy S.oracular) :
    (soundStrategy N).value = (Fintype.card V : ℝ)⁻¹ * ∑ z,
      ∑ a, ∑ b, (if S.D (S.LA z) (S.LB z) a b then 1 else 0) *
        ntr (cFam N (S.LA z) a * dFam N (S.LB z) b) := by
  have h1 : (soundStrategy N).value
      = ∑ x, ∑ y, S.dist x y * ∑ a, ∑ b,
          (if S.D x y a b then 1 else 0) * ntr (cFam N x a * dFam N y b) := by
    rw [SyncStrategy.value_eq_ntr, Game.sum_doubled S.toGame
      fun p q a b => ntr ((soundStrategy N).P.M p a * (soundStrategy N).P.M q b)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [S.toGame_μ, S.toGame_D, soundStrategy_false, soundStrategy_true, mul_assoc]
    rfl
  rw [h1, S.sum_dist_mul]

omit [Inhabited A] in
/-- The oracularized value. -/
theorem value_oracular (N : SyncStrategy S.oracular) :
    N.value = (Fintype.card (Role × Role × V) : ℝ)⁻¹ * ∑ s : Role × Role × V,
      ∑ uv : OAns A × OAns A,
        (if S.oaccepts (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) uv.1 uv.2
          then 1 else 0) *
        ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2) := by
  have h1 : N.value = ∑ p, ∑ q, S.oDist p q *
      ∑ u, ∑ v, (if S.oaccepts p q u v then 1 else 0) * ntr (N.P.M p u * N.P.M q v) := by
    rw [SyncStrategy.value_eq_ntr]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [S.oracular_μ, S.oracular_D]
    ring
  rw [h1, S.sum_oDist_mul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Fintype.sum_prod_type' fun u v =>
    (if S.oaccepts (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) u v then 1 else 0) *
      ntr (N.P.M (S.oquestion s.1 s.2.2) u * N.P.M (S.oquestion s.2.1 s.2.2) v)]

omit [Inhabited A] in
/-- The total mass of the oracularized game: one. -/
theorem sum_ntr_oracular (N : SyncStrategy S.oracular) :
    (Fintype.card (Role × Role × V) : ℝ)⁻¹ * ∑ s : Role × Role × V,
      ∑ uv : OAns A × OAns A,
        ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2)
      = 1 := by
  rw [show (∑ s : Role × Role × V, ∑ uv : OAns A × OAns A,
        ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2))
      = ∑ s : Role × Role × V, ∑ u, ∑ v,
        ntr (N.P.M (S.oquestion s.1 s.2.2) u * N.P.M (S.oquestion s.2.1 s.2.2) v) from
    Finset.sum_congr rfl fun s _ => Fintype.sum_prod_type'
      fun u v => ntr (N.P.M (S.oquestion s.1 s.2.2) u * N.P.M (S.oquestion s.2.1 s.2.2) v)]
  rw [← S.sum_oDist_mul fun p q => ∑ u, ∑ v, ntr (N.P.M p u * N.P.M q v)]
  refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_).trans
    S.oracular.μ_sum_one
  rw [N.sum_ntr_eq_one p q, mul_one, S.oracular_μ]

/-! ## The rejection budget

Everything the argument takes from `1 - ε ≤ val(oracular)` is this: at any one ordered pair of
roles, a set of outcome pairs the decider rejects carries mass at most `9ε` on average over the
seed. The `9` is the number of ordered role pairs. -/

omit [DecidableEq V] [Nonempty V] [Inhabited A] in
theorem card_role_prod_prod : (Fintype.card (Role × Role × V) : ℝ) = 9 * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_prod, show Fintype.card Role = 3 from rfl]
  push_cast
  ring

omit [Inhabited A] in
theorem budget (N : SyncStrategy S.oracular) {ε : ℝ} (hval : 1 - ε ≤ N.value)
    (r₁ r₂ : Role) (T : V → Finset (OAns A × OAns A))
    (hT : ∀ z, ∀ uv ∈ T z,
      S.oaccepts (S.oquestion r₁ z) (S.oquestion r₂ z) uv.1 uv.2 = false) :
    (Fintype.card V : ℝ)⁻¹ * ∑ z, ∑ uv ∈ T z,
        ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2) ≤ 9 * ε := by
  have hcardV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set W : ℝ := (Fintype.card (Role × Role × V) : ℝ)⁻¹ with hWdef
  set g : Role × Role × V → ℝ := fun s => ∑ uv : OAns A × OAns A,
    (1 - (if S.oaccepts (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) uv.1 uv.2
      then 1 else 0)) *
      ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2) with hgdef
  have hterm : ∀ (s : Role × Role × V) (uv : OAns A × OAns A),
      0 ≤ (1 - (if S.oaccepts (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) uv.1 uv.2
        then 1 else 0)) *
        ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2) :=
    fun s uv => mul_nonneg (by split_ifs <;> norm_num) (N.ntr_mul_nonneg _ _ _ _)
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s => Finset.sum_nonneg fun uv _ => hterm s uv
  -- the total rejected mass is `1 - val`
  have htot : W * ∑ s, g s = 1 - N.value := by
    have hsplit : ∑ s, g s
        = (∑ s : Role × Role × V, ∑ uv : OAns A × OAns A,
            ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2))
          - ∑ s : Role × Role × V, ∑ uv : OAns A × OAns A,
            (if S.oaccepts (S.oquestion s.1 s.2.2) (S.oquestion s.2.1 s.2.2) uv.1 uv.2
              then 1 else 0) *
            ntr (N.P.M (S.oquestion s.1 s.2.2) uv.1 * N.P.M (S.oquestion s.2.1 s.2.2) uv.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hgdef, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun uv _ => by ring
    rw [hsplit, mul_sub, sum_ntr_oracular N, ← value_oracular N]
  have hle : W * ∑ s, g s ≤ ε := by rw [htot]; linarith
  -- the sub-sum at the chosen role pair
  have hsub : ∑ z, ∑ uv ∈ T z,
      ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2) ≤ ∑ s, g s := by
    have hstep : ∀ z : V, ∑ uv ∈ T z,
        ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2)
          ≤ g (r₁, r₂, z) := by
      intro z
      calc ∑ uv ∈ T z, ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2)
          = ∑ uv ∈ T z, (1 - (if S.oaccepts (S.oquestion r₁ z) (S.oquestion r₂ z) uv.1 uv.2
              then 1 else 0)) *
              ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2) := by
            refine Finset.sum_congr rfl fun uv huv => ?_
            rw [hT z uv huv]
            simp
        _ ≤ g (r₁, r₂, z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun uv _ _ => hterm (r₁, r₂, z) uv
    calc ∑ z, ∑ uv ∈ T z,
          ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2)
        ≤ ∑ z : V, g (r₁, r₂, z) := Finset.sum_le_sum fun z _ => hstep z
      _ = ∑ s ∈ univ.image fun z : V => (r₁, r₂, z), g s := by
          rw [Finset.sum_image]
          intro x _ y _ h
          simpa using h
      _ ≤ ∑ s, g s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hg_nonneg s
  have hWval : (Fintype.card V : ℝ)⁻¹ = 9 * W := by
    rw [hWdef, card_role_prod_prod (V := V)]
    field_simp
  calc (Fintype.card V : ℝ)⁻¹ * ∑ z, ∑ uv ∈ T z,
        ntr (N.P.M (S.oquestion r₁ z) uv.1 * N.P.M (S.oquestion r₂ z) uv.2)
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ s, g s := by
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 9 * (W * ∑ s, g s) := by rw [hWval]; ring
    _ ≤ 9 * ε := by linarith

/-! ## Relabelled sums, unrelabelled

Each budget below is stated about the *relabelled* families, and the budget lemma is about the
strategy's own operators. This is the translation: a sum over a set of relabelled outcome pairs
is the sum over the outcome pairs whose labels land in that set. -/

omit [Inhabited A] in
theorem sum_push_pair (N : SyncStrategy S.oracular) (p q : Role × V)
    {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (f : OAns A → B) (g : OAns A → C) (E : Finset (B × C)) :
    ∑ bc ∈ E, ntr ((N.push f).M p bc.1 * (N.push g).M q bc.2)
      = ∑ uv ∈ univ.filter fun uv : OAns A × OAns A => (f uv.1, g uv.2) ∈ E,
          ntr (N.P.M p uv.1 * N.P.M q uv.2) := by
  have hfib : ∀ bc : B × C,
      (univ.filter fun u => f u = bc.1) ×ˢ (univ.filter fun v => g v = bc.2)
        = univ.filter fun uv : OAns A × OAns A => (f uv.1, g uv.2) = bc := by
    intro bc
    ext uv
    simp [Finset.mem_product, Prod.ext_iff]
  calc ∑ bc ∈ E, ntr ((N.push f).M p bc.1 * (N.push g).M q bc.2)
      = ∑ bc ∈ E, ∑ uv ∈ univ.filter fun uv : OAns A × OAns A => (f uv.1, g uv.2) = bc,
          ntr (N.P.M p uv.1 * N.P.M q uv.2) := by
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [← hfib bc, Finset.sum_product, SyncStrategy.push_apply, SyncStrategy.push_apply,
          Finset.sum_mul_sum, ntr_sum]
        exact Finset.sum_congr rfl fun u _ => ntr_sum _ _
    _ = ∑ uv ∈ univ.filter fun uv : OAns A × OAns A => (f uv.1, g uv.2) ∈ E,
          ntr (N.P.M p uv.1 * N.P.M q uv.2) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := univ.filter fun uv : OAns A × OAns A => (f uv.1, g uv.2) ∈ E) (t := E)
          (g := fun uv : OAns A × OAns A => (f uv.1, g uv.2))
          (fun uv huv => (Finset.mem_filter.mp huv).2)
          (fun uv => ntr (N.P.M p uv.1 * N.P.M q uv.2))]
        refine Finset.sum_congr rfl fun bc hbc => Finset.sum_congr ?_ fun _ _ => rfl
        ext uv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => ⟨by rw [h]; exact hbc, h⟩, fun h => h.2⟩

omit [Inhabited A] in
theorem sum_push_single (N : SyncStrategy S.oracular) (p : Role × V)
    {B : Type*} [Fintype B] [DecidableEq B] (f : OAns A → B) (E : Finset B) :
    ∑ b ∈ E, ntr ((N.push f).M p b)
      = ∑ u ∈ univ.filter fun u => f u ∈ E, ntr (N.P.M p u) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun u => f u ∈ E) (t := E) (g := f)
    (fun u hu => (Finset.mem_filter.mp hu).2) (fun u => ntr (N.P.M p u))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [SyncStrategy.push_apply, ntr_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact hb, h⟩, fun h => h.2⟩

/-! ## The three rejection sets, and their budgets

The decider's checks that the argument uses are three: the oracle's own pair must satisfy the
input predicate, and each isolated player's answer must agree with the oracle's corresponding
component. Each is a set of outcome pairs on which `oaccepts` is false, so each carries mass at
most `9ε`. -/

/-- The outcome pairs on which the oracle's Alice-component and Alice's own answer disagree.
It also contains every shape mismatch, which the decider rejects anyway. -/
def TAlice : Finset (OAns A × OAns A) :=
  univ.filter fun uv => ¬ ((OAns.pairPart uv.1).1 = OAns.singlePart uv.2)

/-- The outcome pairs on which the oracle's Bob-component and Bob's own answer disagree. -/
def TBob : Finset (OAns A × OAns A) :=
  univ.filter fun uv => ¬ ((OAns.pairPart uv.1).2 = OAns.singlePart uv.2)

/-- The outcome pairs, at a seed, on which the oracle repeats an answer the input predicate
rejects. -/
def TGame (z : V) : Finset (OAns A × OAns A) :=
  (univ.filter fun u : OAns A =>
      S.D (S.LA z) (S.LB z) (OAns.pairPart u).1 (OAns.pairPart u).2 = false).image
    fun u => (u, u)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem rejected_TAlice (z : V) : ∀ uv ∈ (TAlice : Finset (OAns A × OAns A)),
    S.oaccepts (S.oquestion .oracle z) (S.oquestion .alice z) uv.1 uv.2 = false := by
  rintro ⟨u, v⟩ huv
  have h := (Finset.mem_filter.mp huv).2
  cases u <;> cases v <;>
    simp_all [OAns.pairPart, OAns.singlePart, oaccepts, shapeOk, gameCheck, oracleVsPlayer,
      oquestion]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem rejected_TBob (z : V) : ∀ uv ∈ (TBob : Finset (OAns A × OAns A)),
    S.oaccepts (S.oquestion .oracle z) (S.oquestion .bob z) uv.1 uv.2 = false := by
  rintro ⟨u, v⟩ huv
  have h := (Finset.mem_filter.mp huv).2
  cases u <;> cases v <;>
    simp_all [OAns.pairPart, OAns.singlePart, oaccepts, shapeOk, gameCheck, oracleVsPlayer,
      oquestion]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem rejected_TGame (z : V) : ∀ uv ∈ S.TGame z,
    S.oaccepts (S.oquestion .oracle z) (S.oquestion .oracle z) uv.1 uv.2 = false := by
  intro uv huv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp huv
  have h := (Finset.mem_filter.mp hu).2
  cases u <;>
    simp_all [OAns.pairPart, oaccepts, shapeOk, gameCheck, oracleVsPlayer, oquestion]

/-! ## The three budgets, on the relabelled families

Each budget is now a statement about the relabelled families `oFam`, `cFam`, `dFam`: the
oracle's own answer is accepted, and each isolated player agrees with the oracle's component,
all but `9ε` of the time. -/

def EAliceAgree : Finset ((A × A) × A) := univ.image fun p : A × A => (p, p.1)

def EBobAgree : Finset ((A × A) × A) := univ.image fun p : A × A => (p, p.2)

omit [Inhabited A] in
theorem mem_EAliceAgree (bc : (A × A) × A) :
    bc ∈ (EAliceAgree : Finset ((A × A) × A)) ↔ bc.1.1 = bc.2 := by
  simp [EAliceAgree, Prod.ext_iff]

omit [Inhabited A] in
theorem mem_EBobAgree (bc : (A × A) × A) :
    bc ∈ (EBobAgree : Finset ((A × A) × A)) ↔ bc.1.2 = bc.2 := by
  simp [EBobAgree, Prod.ext_iff, eq_comm]

omit [Inhabited A] in
theorem sum_ntr_pair_eq_one (N : SyncStrategy S.oracular) (p q : Role × V) :
    ∑ uv : OAns A × OAns A, ntr (N.P.M p uv.1 * N.P.M q uv.2) = 1 := by
  rw [Fintype.sum_prod_type' fun u v => ntr (N.P.M p u * N.P.M q v)]
  exact N.sum_ntr_eq_one p q

/-- The oracle's disagreement with Alice, as a mass on the strategy's own outcomes. -/
theorem sum_disagree_alice (N : SyncStrategy S.oracular) (z : V) :
    (1 : ℝ) - ∑ p : A × A, ntr (oFam N z p * cFam N (S.LA z) p.1)
      = ∑ uv ∈ (TAlice : Finset (OAns A × OAns A)),
          ntr (N.P.M ((.oracle, z) : Role × V) uv.1 *
            N.P.M ((.alice, S.LA z) : Role × V) uv.2) := by
  have hagree : ∑ p : A × A, ntr (oFam N z p * cFam N (S.LA z) p.1)
      = ∑ uv ∈ univ.filter fun uv : OAns A × OAns A =>
            (OAns.pairPart uv.1).1 = OAns.singlePart uv.2,
          ntr (N.P.M ((.oracle, z) : Role × V) uv.1 *
            N.P.M ((.alice, S.LA z) : Role × V) uv.2) := by
    have h1 : ∑ bc ∈ (EAliceAgree : Finset ((A × A) × A)),
        ntr ((N.push OAns.pairPart).M ((.oracle, z) : Role × V) bc.1 *
          (N.push OAns.singlePart).M ((.alice, S.LA z) : Role × V) bc.2)
        = ∑ p : A × A, ntr (oFam N z p * cFam N (S.LA z) p.1) := by
      rw [EAliceAgree, Finset.sum_image fun x _ y _ h => (Prod.ext_iff.mp h).1]
      rfl
    rw [← h1, sum_push_pair]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext uv
    simp [mem_EAliceAgree]
  rw [hagree, ← sum_ntr_pair_eq_one N ((.oracle, z) : Role × V) ((.alice, S.LA z) : Role × V),
    ← Finset.sum_filter_add_sum_filter_not univ
      fun uv : OAns A × OAns A => (OAns.pairPart uv.1).1 = OAns.singlePart uv.2, TAlice]
  ring

/-- The oracle's disagreement with Bob. -/
theorem sum_disagree_bob (N : SyncStrategy S.oracular) (z : V) :
    (1 : ℝ) - ∑ p : A × A, ntr (oFam N z p * dFam N (S.LB z) p.2)
      = ∑ uv ∈ (TBob : Finset (OAns A × OAns A)),
          ntr (N.P.M ((.oracle, z) : Role × V) uv.1 *
            N.P.M ((.bob, S.LB z) : Role × V) uv.2) := by
  have hagree : ∑ p : A × A, ntr (oFam N z p * dFam N (S.LB z) p.2)
      = ∑ uv ∈ univ.filter fun uv : OAns A × OAns A =>
            (OAns.pairPart uv.1).2 = OAns.singlePart uv.2,
          ntr (N.P.M ((.oracle, z) : Role × V) uv.1 *
            N.P.M ((.bob, S.LB z) : Role × V) uv.2) := by
    have h1 : ∑ bc ∈ (EBobAgree : Finset ((A × A) × A)),
        ntr ((N.push OAns.pairPart).M ((.oracle, z) : Role × V) bc.1 *
          (N.push OAns.singlePart).M ((.bob, S.LB z) : Role × V) bc.2)
        = ∑ p : A × A, ntr (oFam N z p * dFam N (S.LB z) p.2) := by
      rw [EBobAgree, Finset.sum_image fun x _ y _ h => (Prod.ext_iff.mp h).1]
      rfl
    rw [← h1, sum_push_pair]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext uv
    simp [mem_EBobAgree]
  rw [hagree, ← sum_ntr_pair_eq_one N ((.oracle, z) : Role × V) ((.bob, S.LB z) : Role × V),
    ← Finset.sum_filter_add_sum_filter_not univ
      fun uv : OAns A × OAns A => (OAns.pairPart uv.1).2 = OAns.singlePart uv.2, TBob]
  ring

/-- The mass the oracle puts on pairs the input predicate rejects. -/
theorem sum_game_reject (N : SyncStrategy S.oracular) (z : V) :
    ∑ p ∈ univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = false,
        ntr (oFam N z p)
      = ∑ uv ∈ S.TGame z,
          ntr (N.P.M ((.oracle, z) : Role × V) uv.1 *
            N.P.M ((.oracle, z) : Role × V) uv.2) := by
  rw [TGame, Finset.sum_image fun x _ y _ h => (Prod.ext_iff.mp h).1,
    show (∑ p ∈ univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = false,
          ntr (oFam N z p))
        = ∑ u ∈ univ.filter fun u : OAns A => OAns.pairPart u ∈
            univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = false,
            ntr (N.P.M ((.oracle, z) : Role × V) u) from
      sum_push_single N _ OAns.pairPart _]
  refine Finset.sum_congr ?_ fun u _ => ?_
  · ext u; simp
  · rw [N.P.projective]

/-! ## The three families are projective measurements -/

theorem oFam_selfAdjoint (N : SyncStrategy S.oracular) (z : V) (p : A × A) :
    star (oFam N z p) = oFam N z p := (N.push OAns.pairPart).selfAdjoint _ _

theorem oFam_projective (N : SyncStrategy S.oracular) (z : V) (p : A × A) :
    oFam N z p * oFam N z p = oFam N z p := (N.push OAns.pairPart).projective _ _

theorem cFam_selfAdjoint (N : SyncStrategy S.oracular) (x : V) (a : A) :
    star (cFam N x a) = cFam N x a := (N.push OAns.singlePart).selfAdjoint _ _

theorem cFam_projective (N : SyncStrategy S.oracular) (x : V) (a : A) :
    cFam N x a * cFam N x a = cFam N x a := (N.push OAns.singlePart).projective _ _

theorem dFam_selfAdjoint (N : SyncStrategy S.oracular) (y : V) (b : A) :
    star (dFam N y b) = dFam N y b := (N.push OAns.singlePart).selfAdjoint _ _

theorem dFam_projective (N : SyncStrategy S.oracular) (y : V) (b : A) :
    dFam N y b * dFam N y b = dFam N y b := (N.push OAns.singlePart).projective _ _

theorem sum_ntr_oFam (N : SyncStrategy S.oracular) (z : V) :
    ∑ p : A × A, ntr (oFam N z p) = 1 := by
  have := Fin.pos_iff_nonempty.mp N.d_pos
  rw [← ntr_sum, show (∑ p : A × A, oFam N z p) = 1 from
    (N.push OAns.pairPart).normalized ((.oracle, z) : Role × V)]
  exact ntr_one

theorem sum_ntr_cFam_dFam (N : SyncStrategy S.oracular) (x y : V) :
    ∑ p : A × A, ntr (cFam N x p.1 * dFam N y p.2) = 1 := by
  have := Fin.pos_iff_nonempty.mp N.d_pos
  rw [← ntr_sum, Fintype.sum_prod_type' fun a b => cFam N x a * dFam N y b,
    ← Fintype.sum_mul_sum,
    show (∑ a, cFam N x a) = 1 from (N.push OAns.singlePart).normalized ((.alice, x) : Role × V),
    show (∑ b, dFam N y b) = 1 from (N.push OAns.singlePart).normalized ((.bob, y) : Role × V),
    one_mul]
  exact ntr_one

/-! ## The per-seed quantities -/

/-- The squared Hilbert--Schmidt distance, at one seed, between the oracle's relabelled
measurement and the product of the two isolated players'. -/
noncomputable def sqDist (N : SyncStrategy S.oracular) (z : V) : ℝ :=
  ∑ p : A × A, hsNormSq (cFam N (S.LA z) p.1 * dFam N (S.LB z) p.2 - oFam N z p)

/-- The oracle's disagreement with Bob at one seed. -/
noncomputable def alphaTerm (N : SyncStrategy S.oracular) (z : V) : ℝ :=
  ∑ p : A × A, ntr (oFam N z p * (1 - dFam N (S.LB z) p.2))

/-- The oracle's disagreement with Alice at one seed. -/
noncomputable def betaTerm (N : SyncStrategy S.oracular) (z : V) : ℝ :=
  ∑ p : A × A, ntr (oFam N z p * (1 - cFam N (S.LA z) p.1))

/-- The mass the oracle puts on pairs the input predicate rejects, at one seed. -/
noncomputable def gammaTerm (N : SyncStrategy S.oracular) (z : V) : ℝ :=
  ∑ p ∈ univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = false, ntr (oFam N z p)

theorem alphaTerm_eq (N : SyncStrategy S.oracular) (z : V) :
    alphaTerm N z = 1 - ∑ p : A × A, ntr (oFam N z p * dFam N (S.LB z) p.2) := by
  rw [alphaTerm, ← sum_ntr_oFam N z, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.mul_sub, Matrix.mul_one, ntr_sub]

theorem betaTerm_eq (N : SyncStrategy S.oracular) (z : V) :
    betaTerm N z = 1 - ∑ p : A × A, ntr (oFam N z p * cFam N (S.LA z) p.1) := by
  rw [betaTerm, ← sum_ntr_oFam N z, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.mul_sub, Matrix.mul_one, ntr_sub]

/-- **The closeness estimate at one seed**, linear in the two disagreements. -/
theorem sqDist_le (N : SyncStrategy S.oracular) (z : V) :
    sqDist N z ≤ 3 * (alphaTerm N z + betaTerm N z) :=
  sum_hsNormSq_sub_le (fun p : A × A => oFam N z p) (fun p => cFam N (S.LA z) p.1)
    (fun p => dFam N (S.LB z) p.2)
    (fun p => oFam_selfAdjoint N z p) (fun p => oFam_projective N z p)
    (fun p => cFam_selfAdjoint N _ p.1) (fun p => cFam_projective N _ p.1)
    (fun p => dFam_selfAdjoint N _ p.2) (fun p => dFam_projective N _ p.2)
    (sum_ntr_oFam N z) (sum_ntr_cFam_dFam N _ _)

/-- **The value comparison at one seed**, where the square root is spent. -/
theorem valSeed_ge (N : SyncStrategy S.oracular) (z : V) :
    1 - gammaTerm N z - 2 * √(sqDist N z)
      ≤ ∑ a, ∑ b, (if S.D (S.LA z) (S.LB z) a b then 1 else 0) *
          ntr (cFam N (S.LA z) a * dFam N (S.LB z) b) := by
  have hacc : ∑ p ∈ univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = true,
      ntr (oFam N z p) = 1 - gammaTerm N z := by
    rw [gammaTerm, eq_sub_iff_add_eq, ← sum_ntr_oFam N z,
      show (univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = false)
        = univ.filter fun p : A × A => ¬ (S.D (S.LA z) (S.LB z) p.1 p.2 = true) from by
      ext p; simp]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hval : ∑ a, ∑ b, (if S.D (S.LA z) (S.LB z) a b then 1 else 0) *
        ntr (cFam N (S.LA z) a * dFam N (S.LB z) b)
      = ∑ p ∈ univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = true,
        ntr (cFam N (S.LA z) p.1 * dFam N (S.LB z) p.2) := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type' fun a b =>
      (if S.D (S.LA z) (S.LB z) a b = true then 1 else 0) *
        ntr (cFam N (S.LA z) a * dFam N (S.LB z) b)]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [hval, ← hacc]
  have h := sum_ntr_mul_ge (fun p : A × A => oFam N z p) (fun p => cFam N (S.LA z) p.1)
    (fun p => dFam N (S.LB z) p.2)
    (univ.filter fun p : A × A => S.D (S.LA z) (S.LB z) p.1 p.2 = true)
    (fun p => oFam_selfAdjoint N z p) (fun p => oFam_projective N z p)
    (fun p => cFam_selfAdjoint N _ p.1) (fun p => cFam_projective N _ p.1)
    (fun p => dFam_selfAdjoint N _ p.2) (fun p => dFam_projective N _ p.2)
    (sum_ntr_oFam N z)
  have hd : sqDist N z = ∑ p : A × A,
      hsNormSq (cFam N (S.LA z) p.1 * dFam N (S.LB z) p.2 - oFam N z p) := rfl
  rw [hd]
  exact h

/-! ## The three budgets, averaged over the seed -/

theorem betaTerm_budget (N : SyncStrategy S.oracular) {ε : ℝ} (hval : 1 - ε ≤ N.value) :
    (Fintype.card V : ℝ)⁻¹ * ∑ z, betaTerm N z ≤ 9 * ε := by
  have h := budget N hval .oracle .alice (fun _ => TAlice) fun z => rejected_TAlice z
  simp only [S.oquestion_oracle, S.oquestion_alice] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact Finset.sum_congr rfl fun z _ => by rw [betaTerm_eq, sum_disagree_alice]

theorem alphaTerm_budget (N : SyncStrategy S.oracular) {ε : ℝ} (hval : 1 - ε ≤ N.value) :
    (Fintype.card V : ℝ)⁻¹ * ∑ z, alphaTerm N z ≤ 9 * ε := by
  have h := budget N hval .oracle .bob (fun _ => TBob) fun z => rejected_TBob z
  simp only [S.oquestion_oracle, S.oquestion_bob] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact Finset.sum_congr rfl fun z _ => by rw [alphaTerm_eq, sum_disagree_bob]

theorem gammaTerm_budget (N : SyncStrategy S.oracular) {ε : ℝ} (hval : 1 - ε ≤ N.value) :
    (Fintype.card V : ℝ)⁻¹ * ∑ z, gammaTerm N z ≤ 9 * ε := by
  have h := budget N hval .oracle .oracle S.TGame fun z => rejected_TGame z
  simp only [S.oquestion_oracle] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact Finset.sum_congr rfl fun z _ => by rw [gammaTerm, sum_game_reject]

/-! ## Soundness -/

/-- **Soundness of oracularization** (item 2 of blueprint `thm:oracularization`), at the level
of games: a synchronous strategy of value at least `1 - ε` for the oracularized game yields
one of value at least `1 - 24 √ε` for the doubled input game. The loss carries the *single*
square root of repair 1 of `rem:oracularization-repairs`, and it is spent in exactly one place,
`MIPRE.sum_ntr_mul_ge`. -/
theorem soundStrategy_value_ge (N : SyncStrategy S.oracular) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hval : 1 - ε ≤ N.value) :
    1 - 24 * √ε ≤ (soundStrategy N).value := by
  have hcardV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := by positivity
  have hsq : ∀ z, 0 ≤ sqDist N z := fun z => Finset.sum_nonneg fun p _ => hsNormSq_nonneg _
  have hA := alphaTerm_budget N hval
  have hB := betaTerm_budget N hval
  have hG := gammaTerm_budget N hval
  -- the averaged closeness is at most `54 ε`
  have hDelta : (Fintype.card V : ℝ)⁻¹ * ∑ z, sqDist N z ≤ 54 * ε := by
    have h3 : (Fintype.card V : ℝ)⁻¹ * ∑ z, sqDist N z
        ≤ (Fintype.card V : ℝ)⁻¹ * ∑ z, 3 * (alphaTerm N z + betaTerm N z) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => sqDist_le N z) hW.le
    have h4 : (Fintype.card V : ℝ)⁻¹ * ∑ z, 3 * (alphaTerm N z + betaTerm N z)
        = 3 * ((Fintype.card V : ℝ)⁻¹ * ∑ z, alphaTerm N z)
          + 3 * ((Fintype.card V : ℝ)⁻¹ * ∑ z, betaTerm N z) := by
      rw [show (∑ z : V, 3 * (alphaTerm N z + betaTerm N z))
          = 3 * (∑ z, alphaTerm N z) + 3 * ∑ z, betaTerm N z from by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring]
      ring
    linarith
  -- the averaging step: `𝔼 √(sqDist) ≤ √(54 ε)`
  have hjensen : (Fintype.card V : ℝ)⁻¹ * ∑ z, √(sqDist N z) ≤ √(54 * ε) := by
    have hj0 := sum_mul_sqrt_le (univ : Finset V) (fun _ => (Fintype.card V : ℝ)⁻¹)
      (fun z => sqDist N z) (fun _ => hW.le) hsq
    have hj1 : (∑ _z : V, (Fintype.card V : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [hj1, Real.sqrt_one, one_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hj0
    exact hj0.trans (Real.sqrt_le_sqrt hDelta)
  -- put the seeds together
  rw [soundStrategy_value]
  have hmono : (Fintype.card V : ℝ)⁻¹ * ∑ z, (1 - gammaTerm N z - 2 * √(sqDist N z))
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ z, ∑ a, ∑ b,
          (if S.D (S.LA z) (S.LB z) a b then 1 else 0) *
            ntr (cFam N (S.LA z) a * dFam N (S.LB z) b) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => valSeed_ge N z) hW.le
  refine le_trans ?_ hmono
  have hexp : (Fintype.card V : ℝ)⁻¹ * ∑ z, (1 - gammaTerm N z - 2 * √(sqDist N z))
      = 1 - (Fintype.card V : ℝ)⁻¹ * (∑ z, gammaTerm N z)
        - 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ z, √(sqDist N z)) := by
    rw [show (∑ z : V, (1 - gammaTerm N z - 2 * √(sqDist N z)))
        = ((∑ _z : V, (1 : ℝ)) - ∑ z, gammaTerm N z) - 2 * ∑ z, √(sqDist N z) from by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub, mul_sub,
      inv_mul_cancel₀ hcardV.ne']
    ring
  rw [hexp]
  -- and the final arithmetic
  have heps : ε ≤ √ε := by
    have h1 : √(ε ^ 2) ≤ √ε := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hε0] at h1
  have hs54 : √(54 * ε) ≤ (7.35 : ℝ) * √ε := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 54)]
    have h54 : √(54 : ℝ) ≤ 7.35 := by
      rw [show (7.35 : ℝ) = √(7.35 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right h54 (Real.sqrt_nonneg ε)
  nlinarith [hjensen, hG, heps, hs54, Real.sqrt_nonneg ε]

end SeededGame

end MIPRE

end

/- MIPRE.Foundations.POVMValue -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The value of a POVM strategy, and its conditional failures

`MIPRE.TensorProductStrategy` is projective by construction, which is the right definition of
the quantum value (`lem:povm-value-eq` says allowing POVMs changes nothing). But a *soundness*
argument often has to start from an arbitrary POVM strategy --- blueprint
`lem:ms-direct-anticomm` is stated for one, and its whole point is that no projectivity is
assumed --- so this file gives the unbundled value of a POVM strategy and the conditional
failure probabilities that soundness arguments actually consume.

Nothing here is bundled into a structure: the data is a state and two question-indexed families
of POVMs on arbitrary finite local spaces, which is how it arrives.

## Main definitions

- `MIPRE.bornProb`: `⟨ψ| E_A ⊗ E_B |ψ⟩`, as a real;
- `MIPRE.povmValue`: the value of a POVM strategy;
- `MIPRE.condFail`: the failure probability *conditioned* on a question pair.

## Main statements

- `MIPRE.sum_bornProb`: the Born probabilities of a pair of POVMs sum to one on a unit vector;
- `MIPRE.one_sub_povmValue_eq`: the failure probability is the average of the conditional ones;
- `MIPRE.condFail_le_div`: a conditional failure is at most the failure probability divided by
  the question pair's weight. This is the step that turns "fails with probability `ε`" into a
  bound on each subtest, and the division by the weight is why soundness constants carry the
  number of subtests.
-/

noncomputable section

namespace MIPRE

open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder

/-! ## Linearity of the quadratic form and of the Kronecker product

Mathlib states neither over a `Finset` sum. -/

theorem sum_quadForm {N ι : Type*} [Fintype N] (ψ : N → ℂ) (s : Finset ι)
    (f : ι → Matrix N N ℂ) :
    star ψ ⬝ᵥ ((∑ i ∈ s, f i) *ᵥ ψ) = ∑ i ∈ s, star ψ ⬝ᵥ ((f i) *ᵥ ψ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert hi]

theorem kronecker_sum_right {dA dB ι : Type*} (M : Matrix dA dA ℂ) (s : Finset ι)
    (f : ι → Matrix dB dB ℂ) : M ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, M ⊗ₖ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.kronecker_add, ih, Finset.sum_insert hi]

theorem sum_kronecker_left {dA dB ι : Type*} (s : Finset ι) (f : ι → Matrix dA dA ℂ)
    (N : Matrix dB dB ℂ) : (∑ i ∈ s, f i) ⊗ₖ N = ∑ i ∈ s, f i ⊗ₖ N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.add_kronecker, ih, Finset.sum_insert hi]

/-! ## Matrix POVMs are POVMs in the matrix algebra -/

/-- **A matrix POVM is a POVM in the matrix algebra** (`MIPRE/Foundations/Measurement.lean`):
the same three fields. -/
def POVM.toIn {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d] (M : POVM A d) :
    POVMIn A (Matrix d d ℂ) :=
  ⟨M.mats, M.nonneg, M.normalized⟩

@[simp]
theorem POVM.toIn_op {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d] (M : POVM A d)
    (a : A) : M.toIn.op a = (M.mats a).val :=
  rfl

/-- A POVM's elements sum to the identity matrix (its own `normalized` lives in the
self-adjoint subalgebra). -/
theorem POVM.sum_val {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d] (M : POVM A d) :
    ∑ a, ((M.mats a).val) = (1 : Matrix d d ℂ) :=
  M.toIn.sum_op

/-- A POVM's elements are positive semidefinite, as bare matrices. -/
theorem POVM.posSemidef {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d] (M : POVM A d)
    (a : A) : ((M.mats a).val).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Subtype.coe_le_coe.mpr (M.nonneg a))

/-- Each POVM element is at most the identity. -/
theorem POVM.le_one {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d] (M : POVM A d)
    (p : A) : ((M.mats p).val) ≤ (1 : Matrix d d ℂ) :=
  M.toIn.op_le_one p

/-- **The difference of two POVM elements is a self-adjoint contraction.** This is what makes a
two-outcome coarse-graining of a POVM a `±1`-observable in every estimate: `X† = X` and
`X† X ≤ 1`, with no projectivity. Outcomes other than the two chosen contribute nothing. -/
theorem POVM.sub_mul_self_le_one {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d]
    (M : POVM A d) (p q : A) :
    (((M.mats p).val - (M.mats q).val) * ((M.mats p).val - (M.mats q).val))
      ≤ (1 : Matrix d d ℂ) := by
  set X := ((M.mats p).val - (M.mats q).val) with hX
  have h1 : (0 : Matrix d d ℂ) ≤ 1 - X := by
    have hsplit : (1 : Matrix d d ℂ) - X = (1 - (M.mats p).val) + (M.mats q).val := by
      rw [hX]; abel
    rw [hsplit]
    exact add_nonneg (sub_nonneg.mpr (M.le_one p)) (Subtype.coe_le_coe.mpr (M.nonneg q))
  have h2 : (0 : Matrix d d ℂ) ≤ 1 + X := by
    have hsplit : (1 : Matrix d d ℂ) + X = (1 - (M.mats q).val) + (M.mats p).val := by
      rw [hX]; abel
    rw [hsplit]
    exact add_nonneg (sub_nonneg.mpr (M.le_one q)) (Subtype.coe_le_coe.mpr (M.nonneg p))
  have hc : Commute ((1 : Matrix d d ℂ) - X) (1 + X) := by
    show ((1 : Matrix d d ℂ) - X) * (1 + X) = (1 + X) * (1 - X)
    noncomm_ring
  have hprod : (0 : Matrix d d ℂ) ≤ ((1 : Matrix d d ℂ) - X) * (1 + X) := hc.mul_nonneg h1 h2
  have heq : ((1 : Matrix d d ℂ) - X) * (1 + X) = 1 - X * X := by noncomm_ring
  rw [heq] at hprod
  exact sub_nonneg.mp hprod

/-- The difference of two POVM elements is self-adjoint. -/
theorem POVM.sub_conjTranspose {A d : Type*} [Fintype A] [Fintype d] [DecidableEq d]
    (M : POVM A d) (p q : A) :
    (((M.mats p).val - (M.mats q).val))ᴴ = ((M.mats p).val - (M.mats q).val) := by
  rw [Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    (M.mats p).2, (M.mats q).2]

/-! ## Born probabilities, values and conditional failures in a bipartite model -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- `⟨ψ| πA a πB b |ψ⟩`, the Born-rule probability of an outcome pair. -/
def bornProb (a : 𝒜) (b : ℬ) : ℝ := M.qform (M.πA a * M.πB b)

theorem bornProb_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝒜) (b : ℬ) :
    M.bornProb (∑ i ∈ s, f i) b = ∑ i ∈ s, M.bornProb (f i) b := by
  unfold bornProb
  rw [map_sum, Finset.sum_mul, M.qform_sum]

theorem bornProb_sum_right {ι : Type*} (a : 𝒜) (s : Finset ι) (g : ι → ℬ) :
    M.bornProb a (∑ i ∈ s, g i) = ∑ i ∈ s, M.bornProb a (g i) := by
  unfold bornProb
  rw [map_sum, Finset.mul_sum, M.qform_sum]

/-- **Exchanging the players exchanges the two factors of a Born probability**, because the two
players' operators commute. -/
theorem bornProb_swap (a : 𝒜) (b : ℬ) : M.swap.bornProb b a = M.bornProb a b := by
  show M.qform (M.πB b * M.πA a) = M.qform (M.πA a * M.πB b)
  rw [(M.commute a b).eq]

section Order

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]

omit [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- A nonnegative element of the first player's algebra is represented by a positive
operator. -/
theorem π_πA_nonneg {a : 𝒜} (ha : 0 ≤ a) : 0 ≤ M.π (M.πA a) :=
  map_nonneg (M.π.comp M.πA) ha

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
/-- A nonnegative element of the second player's algebra is represented by a positive
operator. -/
theorem π_πB_nonneg {b : ℬ} (hb : 0 ≤ b) : 0 ≤ M.π (M.πB b) :=
  map_nonneg (M.π.comp M.πB) hb

/-- **Born probabilities of nonnegative elements are nonnegative**: the two players'
positive operators commute, so their product is positive. -/
theorem bornProb_nonneg {a : 𝒜} {b : ℬ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ M.bornProb a b := by
  have hc : Commute (M.π (M.πA a)) (M.π (M.πB b)) := (M.commute a b).map M.π
  refine M.qform_nonneg ?_
  rw [map_mul]
  exact hc.mul_nonneg (M.π_πA_nonneg ha) (M.π_πB_nonneg hb)

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **The Born probabilities of a pair of POVMs sum to one** on a unit vector. -/
theorem sum_bornProb (hψ : ‖M.ψ‖ = 1) (MA : POVMIn A 𝒜) (MB : POVMIn B ℬ) :
    ∑ a, ∑ b, M.bornProb (MA.op a) (MB.op b) = 1 := by
  have hsum : ∑ a, ∑ b, M.πA (MA.op a) * M.πB (MB.op b) = 1 := by
    simp_rw [← Finset.mul_sum, ← map_sum, MB.sum_op, map_one, mul_one, ← map_sum, MA.sum_op,
      map_one]
  unfold bornProb
  simp_rw [← M.qform_sum]
  rw [hsum, M.qform_one hψ]

/-- The accepted probability at a fixed question pair. -/
def condWin (G : Game X Y A B) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) (x : X) (y : Y) :
    ℝ :=
  ∑ a, ∑ b, (if G.D x y a b then 1 else 0) * M.bornProb ((MA x).op a) ((MB y).op b)

/-- **The value of a POVM strategy** in the model. -/
def povmValue (G : Game X Y A B) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) : ℝ :=
  ∑ x, ∑ y, G.μ x y * M.condWin G MA MB x y

/-- The failure probability *conditioned* on the question pair `(x, y)`. -/
def condFail (G : Game X Y A B) (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ) (x : X) (y : Y) :
    ℝ :=
  1 - M.condWin G MA MB x y

variable {G : Game X Y A B} {MA : X → POVMIn A 𝒜} {MB : Y → POVMIn B ℬ}

theorem condWin_nonneg (x : X) (y : Y) : 0 ≤ M.condWin G MA MB x y :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (by split_ifs <;> norm_num)
      (M.bornProb_nonneg ((MA x).op_nonneg a) ((MB y).op_nonneg b))

theorem condWin_le_one (hψ : ‖M.ψ‖ = 1) (x : X) (y : Y) : M.condWin G MA MB x y ≤ 1 := by
  rw [← M.sum_bornProb hψ (MA x) (MB y)]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hb := M.bornProb_nonneg ((MA x).op_nonneg a) ((MB y).op_nonneg b)
  by_cases h : G.D x y a b
  · rw [if_pos h, one_mul]
  · rw [if_neg h, zero_mul]
    exact hb

theorem condFail_nonneg (hψ : ‖M.ψ‖ = 1) (x : X) (y : Y) : 0 ≤ M.condFail G MA MB x y :=
  sub_nonneg.mpr (M.condWin_le_one hψ x y)

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **The failure probability is the average of the conditional failures.** -/
theorem one_sub_povmValue_eq :
    1 - M.povmValue G MA MB = ∑ x, ∑ y, G.μ x y * M.condFail G MA MB x y := by
  have h : ∑ x, ∑ y, G.μ x y * M.condFail G MA MB x y
      = (∑ x, ∑ y, G.μ x y) - ∑ x, ∑ y, G.μ x y * M.condWin G MA MB x y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [condFail]; ring
  rw [h, G.μ_sum_one, povmValue]

/-- **From a failure bound to a bound on one subtest.** -/
theorem condFail_le_div (hψ : ‖M.ψ‖ = 1) {ε : ℝ} (hfail : 1 - M.povmValue G MA MB ≤ ε)
    {x : X} {y : Y} (hμ : 0 < G.μ x y) :
    M.condFail G MA MB x y ≤ ε / G.μ x y := by
  have hterm : G.μ x y * M.condFail G MA MB x y ≤
      ∑ x', ∑ y', G.μ x' y' * M.condFail G MA MB x' y' := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun x' => ∑ y', G.μ x' y' * M.condFail G MA MB x' y') ?_ (Finset.mem_univ x))
    · exact Finset.single_le_sum
        (f := fun y' => G.μ x y' * M.condFail G MA MB x y')
        (fun y' _ => mul_nonneg (G.μ_nonneg x y') (M.condFail_nonneg hψ x y'))
        (Finset.mem_univ y)
    · exact fun x' _ => Finset.sum_nonneg fun y' _ =>
        mul_nonneg (G.μ_nonneg x' y') (M.condFail_nonneg hψ x' y')
  rw [← M.one_sub_povmValue_eq] at hterm
  rw [le_div_iff₀ hμ, mul_comm]
  exact le_trans hterm hfail

end Order

end BipartiteModel

/-! ## Born probabilities of matrices

The matrix Born probabilities, values and conditional failures are those of the tensor-product
model (`bornProb_eq_tensor`, `condWin_eq_tensor`, `povmValue_eq_tensor`, `condFail_eq_tensor`),
and their rules are the model's. -/

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- `⟨ψ| E_A ⊗ E_B |ψ⟩`, the Born-rule probability of an outcome pair. -/
def bornProb (ψ : dA × dB → ℂ) (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) : ℝ :=
  (star ψ ⬝ᵥ ((EA ⊗ₖ EB) *ᵥ ψ)).re

/-- **The matrix Born probability is that of the tensor-product model.** -/
theorem bornProb_eq_tensor (ψ : dA × dB → ℂ) (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) :
    bornProb ψ EA EB = (BipartiteModel.tensor ψ).bornProb EA EB := by
  rw [BipartiteModel.bornProb, BipartiteModel.tensor_πA, BipartiteModel.tensor_πB,
    BipartiteModel.qform_tensor, qform, bornProb, aOp, bOp, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- A unit vector of `ℂ^N`, as a unit vector of `EuclideanSpace ℂ N`. -/
theorem norm_evec_eq_one {N : Type*} [Fintype N] {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ‖evec ψ‖ = 1 := by
  have h := norm_evec_sq ψ
  rw [hψ, Complex.one_re] at h
  nlinarith [norm_nonneg (evec ψ)]

omit [DecidableEq dA] [DecidableEq dB] in
theorem bornProb_nonneg (ψ : dA × dB → ℂ) {EA : Matrix dA dA ℂ} {EB : Matrix dB dB ℂ}
    (hA : EA.PosSemidef) (hB : EB.PosSemidef) : 0 ≤ bornProb ψ EA EB := by
  classical
  rw [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).bornProb_nonneg (Matrix.nonneg_iff_posSemidef.mpr hA)
    (Matrix.nonneg_iff_posSemidef.mpr hB)

/-- **The Born probabilities of a pair of POVMs sum to one.** -/
theorem sum_bornProb {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (MA : POVM A dA)
    (MB : POVM B dB) :
    ∑ a, ∑ b, bornProb ψ (((MA.mats a).val)) (((MB.mats b).val)) = 1 := by
  simp only [bornProb_eq_tensor]
  exact (BipartiteModel.tensor ψ).sum_bornProb (norm_evec_eq_one hψ) MA.toIn MB.toIn

/-! ## The value and the conditional failures -/

/-- The accepted probability at a fixed question pair. -/
def condWin (G : Game X Y A B) (ψ : dA × dB → ℂ) (MA : X → POVM A dA) (MB : Y → POVM B dB)
    (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, (if G.D x y a b then 1 else 0)
    * bornProb ψ (((MA x).mats a).val) (((MB y).mats b).val)

/-- **The value of a POVM strategy**: the average over question pairs of the accepted
probability. For a projective strategy this is `TensorProductStrategy.value`. -/
def povmValue (G : Game X Y A B) (ψ : dA × dB → ℂ) (MA : X → POVM A dA)
    (MB : Y → POVM B dB) : ℝ :=
  ∑ x, ∑ y, G.μ x y * condWin G ψ MA MB x y

/-- The failure probability *conditioned* on the question pair `(x, y)`. -/
def condFail (G : Game X Y A B) (ψ : dA × dB → ℂ) (MA : X → POVM A dA) (MB : Y → POVM B dB)
    (x : X) (y : Y) : ℝ :=
  1 - condWin G ψ MA MB x y

variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}

theorem condWin_eq_tensor (x : X) (y : Y) :
    condWin G ψ MA MB x y =
      (BipartiteModel.tensor ψ).condWin G (fun x => (MA x).toIn) (fun y => (MB y).toIn) x y := by
  simp only [condWin, BipartiteModel.condWin, bornProb_eq_tensor, POVM.toIn_op]

theorem povmValue_eq_tensor :
    povmValue G ψ MA MB =
      (BipartiteModel.tensor ψ).povmValue G (fun x => (MA x).toIn) (fun y => (MB y).toIn) := by
  simp only [povmValue, BipartiteModel.povmValue, condWin_eq_tensor]

theorem condFail_eq_tensor (x : X) (y : Y) :
    condFail G ψ MA MB x y =
      (BipartiteModel.tensor ψ).condFail G (fun x => (MA x).toIn) (fun y => (MB y).toIn) x y := by
  simp only [condFail, BipartiteModel.condFail, condWin_eq_tensor]

theorem condFail_nonneg (hψ : star ψ ⬝ᵥ ψ = 1) (x : X) (y : Y) :
    0 ≤ condFail G ψ MA MB x y := by
  rw [condFail_eq_tensor]
  exact (BipartiteModel.tensor ψ).condFail_nonneg (norm_evec_eq_one hψ) x y

/-- **The failure probability is the average of the conditional failures.** -/
theorem one_sub_povmValue_eq :
    1 - povmValue G ψ MA MB = ∑ x, ∑ y, G.μ x y * condFail G ψ MA MB x y := by
  simp only [povmValue_eq_tensor, condFail_eq_tensor]
  exact (BipartiteModel.tensor ψ).one_sub_povmValue_eq

/-! ## The value of a commuting-operator strategy is a value in its model

A commuting-operator strategy's measurements are POVMs in the two players' algebras of its model
(`CommutingOperatorStrategy.toModel`), and its value is the model's value of them. So `ω_co` is
the supremum of `povmValue` over the models of commuting-operator strategies, which is how every
statement about `povmValue` in a model becomes one about `ω_co`. -/

namespace CommutingOperatorStrategy

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The first player's measurement at a question, as a POVM in the first player's algebra of the
strategy's model. -/
noncomputable def aliceMeas (S : CommutingOperatorStrategy X Y A B) (x : X) :
    POVMIn A S.aliceAlg where
  mats a := ⟨⟨S.E x a, S.E_mem_aliceAlg x a⟩,
    selfAdjoint.mem_iff.mpr (Subtype.ext (S.E_pos x a).isSelfAdjoint.star_eq)⟩
  nonneg a := Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive (S.E x a)).2 (S.E_pos x a)))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact S.E_sum x

/-- The second player's measurement at a question, as a POVM in the second player's algebra of
the strategy's model. -/
noncomputable def bobMeas (S : CommutingOperatorStrategy X Y A B) (y : Y) :
    POVMIn B S.bobAlg where
  mats b := ⟨⟨S.F y b, S.F_mem_bobAlg y b⟩,
    selfAdjoint.mem_iff.mpr (Subtype.ext (S.F_pos y b).isSelfAdjoint.star_eq)⟩
  nonneg b := Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive (S.F y b)).2 (S.F_pos y b)))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact S.F_sum y

@[simp]
theorem aliceMeas_op (S : CommutingOperatorStrategy X Y A B) (x : X) (a : A) :
    ((S.aliceMeas x).op a : S.H →L[ℂ] S.H) = S.E x a := rfl

@[simp]
theorem bobMeas_op (S : CommutingOperatorStrategy X Y A B) (y : Y) (b : B) :
    ((S.bobMeas y).op b : S.H →L[ℂ] S.H) = S.F y b := rfl

/-- **The correlation of a strategy is the Born probability of its model.** -/
theorem correlation_eq_bornProb (S : CommutingOperatorStrategy X Y A B) (x : X) (y : Y) (a : A)
    (b : B) :
    S.correlation x y a b = S.toModel.bornProb ((S.aliceMeas x).op a) ((S.bobMeas y).op b) :=
  rfl

/-- **The value of a commuting-operator strategy is the value of its measurements in its
model.** -/
theorem value_eq_povmValue (S : CommutingOperatorStrategy X Y A B) (G : Game X Y A B) :
    S.value G = S.toModel.povmValue G S.aliceMeas S.bobMeas := by
  unfold value BipartiteModel.povmValue BipartiteModel.condWin
  simp only [Finset.mul_sum, mul_assoc]
  rfl

end CommutingOperatorStrategy

/-- **`ω_co` is the supremum of the model values of commuting-operator strategies.** -/
theorem commutingOperatorValue_eq_iSup_povmValue {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : Game X Y A B) :
    commutingOperatorValue G
      = ⨆ S : CommutingOperatorStrategy X Y A B, S.toModel.povmValue G S.aliceMeas S.bobMeas :=
  congrArg iSup (funext fun S => S.value_eq_povmValue G)

end MIPRE

end

end


