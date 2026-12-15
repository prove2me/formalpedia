-- Prove2me | Definitions.hex_eb.hex_62.Def_NCTBatch027
-- name    : NCTBatch027
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:03:19.588935+00:00
-- url     : https://prove2.me/theorems/eb62ac02-dd64-55f6-b670-6d571bf93c9e
-- title:
--   From projective measurements to observables for constraint games
-- statement:
--   A linear constraint game checks an assignment through binary observables or through projective measurements. The two descriptions use operator identities for the projections onto compatible outcomes. Matrix sum-of-squares formulas and measurement dilation support the change of description.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/LCS/Strategy/ObservableStrategy.lean
--   Companion modules in the same revision include MIPRE.LCS.Basic, MIPRE.LCS.MatrixSOS, MIPRE.Foundations.OracularGame, MIPRE.Foundations.HalmosDilation, MIPRE.Foundations.Blocks.

import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.LCS.Basic -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/















section

/-!
# Linear Constraint System (LCS) Game Layout

This module defines the basic geometric structure of a Linear Constraint System (LCS) game.
An LCS game is defined by a set of binary variables and a set of linear equations
over $\mathbb{F}_2$.

## Key Definitions
- `Layout`: The structure describing the relationship between equations and variables.
- `Layout.Assignment`: A local mapping of values to variables in a specific equation.
- `Game`: The specification of the right-hand sides of the linear equations.
-/

namespace MIPRE.LCS


/-- The layout of a binary linear constraint system: `r` equations over `s` variables,
with `V i` the set of variables occurring in equation `i`. -/
structure Layout where
  /-- The number of equations. -/
  r : ℕ
  /-- The number of variables. -/
  s : ℕ
  /-- The support of each equation: `V i` is the set of variables occurring in equation `i`. -/
  V : Fin r → Finset (Fin s)

/-- A local assignment of `𝔽₂`-values to the variables of equation `i`. -/
abbrev Layout.Assignment (G : Layout) (i : Fin G.r) : Type :=
  (G.V i) → ZMod 2

/-- An LCS game over the layout `G`, given by the right-hand sides of the equations. -/
structure Game (G : Layout) where
  /-- The right-hand side of each equation. -/
  b : Fin G.r → ZMod 2

/-- A full binary linear system with explicit coefficient matrix and right-hand side. -/
structure LinearSystem where
  layout : Layout
  A : Fin layout.r → Fin layout.s → ZMod 2
  b : Fin layout.r → ZMod 2

namespace Game

/-- Recover the explicit binary linear system encoded by a support-only LCS game. -/
def toLinearSystem {G : Layout} (game : Game G) : LinearSystem where
  layout := G
  A i j := if j ∈ G.V i then 1 else 0
  b := game.b

end Game

end MIPRE.LCS

end

/- MIPRE.LCS.MatrixSOS -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/






section

/-!
# Matrix Sum-of-Squares Helpers

This module contains finite-dimensional complex matrix lemmas used by the EPR
extraction arguments.  It is intentionally concrete over complex matrices: the
proofs use `Matrix.dotProduct` positivity and conjugate transpose.
-/

namespace MIPRE.LCS

open scoped BigOperators ComplexOrder

open Matrix

section VectorNormSOS

variable {m : Type*} [Fintype m]

lemma three_nonneg_add_eq_zero
    {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    {a b c : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨hab, hc_zero⟩ :=
    (add_eq_zero_iff_of_nonneg (add_nonneg ha hb) hc).mp h
  obtain ⟨ha_zero, hb_zero⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp hab
  exact ⟨ha_zero, hb_zero, hc_zero⟩

lemma dotProduct_square_mulVec_eq_dotProduct_mulVec_self
    [DecidableEq m]
    (T : Matrix m m ℂ) (v : m → ℂ)
    (hT : Tᴴ = T) :
    star v ⬝ᵥ ((T ^ 2) *ᵥ v) =
      star (T *ᵥ v) ⬝ᵥ (T *ᵥ v) := by
  simp [pow_two, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hT]

variable [DecidableEq m]
variable (T₁ T₂ T₃ : Matrix m m ℂ) (v : m → ℂ)

lemma three_selfAdjoint_squares_mulVec_eq_zero
    (hT₁ : T₁ᴴ = T₁) (hT₂ : T₂ᴴ = T₂) (hT₃ : T₃ᴴ = T₃)
    (h :
      (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) *ᵥ v = 0) :
    T₁ *ᵥ v = 0 ∧ T₂ *ᵥ v = 0 ∧ T₃ *ᵥ v = 0 := by
  have hdot :
      star v ⬝ᵥ ((T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) *ᵥ v) = 0 := by
    simp [h]
  have hsum_complex :
      star (T₁ *ᵥ v) ⬝ᵥ (T₁ *ᵥ v) +
          star (T₂ *ᵥ v) ⬝ᵥ (T₂ *ᵥ v) +
          star (T₃ *ᵥ v) ⬝ᵥ (T₃ *ᵥ v) = 0 := by
    simpa [Matrix.add_mulVec, dotProduct_add,
      dotProduct_square_mulVec_eq_dotProduct_mulVec_self T₁ v hT₁,
      dotProduct_square_mulVec_eq_dotProduct_mulVec_self T₂ v hT₂,
      dotProduct_square_mulVec_eq_dotProduct_mulVec_self T₃ v hT₃] using hdot
  have h₁_nonneg :
      0 ≤ star (T₁ *ᵥ v) ⬝ᵥ (T₁ *ᵥ v) :=
    dotProduct_star_self_nonneg _
  have h₂_nonneg :
      0 ≤ star (T₂ *ᵥ v) ⬝ᵥ (T₂ *ᵥ v) :=
    dotProduct_star_self_nonneg _
  have h₃_nonneg :
      0 ≤ star (T₃ *ᵥ v) ⬝ᵥ (T₃ *ᵥ v) :=
    dotProduct_star_self_nonneg _
  obtain ⟨h₁_zero, h₂_zero, h₃_zero⟩ :=
    three_nonneg_add_eq_zero h₁_nonneg h₂_nonneg h₃_nonneg hsum_complex
  exact ⟨dotProduct_star_self_eq_zero.mp h₁_zero,
    dotProduct_star_self_eq_zero.mp h₂_zero,
    dotProduct_star_self_eq_zero.mp h₃_zero⟩

end VectorNormSOS

end MIPRE.LCS

end

/- MIPRE.Foundations.OracularGame -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Oracularization, at the level of games

Blueprint `thm:oracularization` (paper `oracularization.tex`, `sec:orac-def` and
`fig:oracle-decider`) turns a normal form verifier into one where a single player --- the
*oracle* --- receives the sampler's whole seed and answers *both* original questions, while the
other player receives one of the two questions and must answer consistently. That makes the
predicate a pointwise function of one player's answer, which is the format answer reduction
needs.

This file is the construction and its question distribution, at the level of games: no
samplers, no deciders, no types-as-Turing-machine-strings. What oracularization uses of a
sampler is only the pair of maps `L^𝖠, L^𝖡` on the seed space, so the input here is a
`SeededGame`: a finite seed space, two question maps, and a decision predicate. The original
game is the law of `(L^𝖠 z, L^𝖡 z)` for a uniform seed, the paper's CL distribution
(`MIPRE.CL.clDist` is the same thing for `V = 𝔽^ι`).

The output `SeededGame.oracular` is a `SynchronousGame` on questions `Role × V` and answers
`OAns A`, and its synchronicity is not an extra hypothesis: equal questions have equal roles,
and check 2(a) of `fig:oracle-decider` rejects unequal answers there.

## Scope, and what this file does not do

Two of the four repairs `rem:oracularization-repairs` records are about the *verifier*, not the
game, and are untouched here: grouping the decider's failed bounded parses into one
distinguished outcome (so the oracle families are projective measurements rather than
sub-measurements), and the truncation of answers to `B_𝒟(n)`. At a finite game-level answer
alphabet there is no parse to fail, so there is nothing to group; saying so is more honest than
claiming the repair is discharged. What *is* modelled is the shape check: an answer whose shape
does not match the player's role is rejected (`shapeOk`), which is the game-level residue of
the parse.

Completeness --- a value-`1` PCC strategy for the input gives one for the output, with
*identical measurement operators* rather than a symmetric state, which is repair 2 --- and
soundness, with its single square root, are separate pieces.
-/

namespace MIPRE

open Finset

/-! ## Roles -/

/-- The three roles of the oracularized game: the oracle, who answers both original
questions, and the two isolated players. -/
inductive Role
  | oracle
  | alice
  | bob
  deriving DecidableEq

instance : Fintype Role where
  elems := {Role.oracle, Role.alice, Role.bob}
  complete r := by cases r <;> simp

instance : Inhabited Role := ⟨Role.oracle⟩

/-! ## Seeded games -/

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- A **seeded game**: the question pair is `(L^𝖠 z, L^𝖡 z)` for a seed `z` drawn uniformly
from a finite space, and the predicate is read off the questions and answers. This is
everything oracularization uses of a normal form verifier's sampler. -/
structure SeededGame (V A : Type*) where
  /-- Alice's question map. -/
  LA : V → V
  /-- Bob's question map. -/
  LB : V → V
  /-- The decision predicate of the original game. -/
  D : V → V → A → A → Bool

namespace SeededGame

variable (S : SeededGame V A)

/-- The question distribution of the input game: the law of `(L^𝖠 z, L^𝖡 z)`. -/
noncomputable def dist (x y : V) : ℝ :=
  ((univ.filter fun z => S.LA z = x ∧ S.LB z = y).card : ℝ) / Fintype.card V

omit [Fintype A] [DecidableEq A] in
theorem dist_nonneg (x y : V) : 0 ≤ S.dist x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype A] [DecidableEq A] in
theorem sum_dist [Nonempty V] : ∑ x, ∑ y, S.dist x y = 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have key : ∑ p : V × V, ((univ.filter fun z => S.LA z = p.1 ∧ S.LB z = p.2).card : ℝ)
      = Fintype.card V := by
    rw [← Nat.cast_sum, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun z => (S.LA z, S.LB z)) (t := univ) (fun _ _ => mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ _
    exact congrArg Finset.card (Finset.filter_congr fun z _ => by simp)
  rw [← Fintype.sum_prod_type' fun x y => S.dist x y]
  simp only [dist, div_eq_mul_inv, ← Finset.sum_mul, key, mul_inv_cancel₀ hcard.ne']

/-- The input game itself. -/
noncomputable def toGame [Nonempty V] : Game V V A A where
  μ := S.dist
  μ_nonneg := S.dist_nonneg
  μ_sum_one := S.sum_dist
  D := S.D

omit [DecidableEq A] in
@[simp] theorem toGame_μ [Nonempty V] : S.toGame.μ = S.dist := rfl

omit [DecidableEq A] in
@[simp] theorem toGame_D [Nonempty V] : S.toGame.D = S.D := rfl

end SeededGame

/-! ## The oracularized alphabets -/

/-- Answers of the oracularized game: a pair, from an oracle, or a single answer, from an
isolated player. An answer whose shape does not match the role is rejected. -/
inductive OAns (A : Type*)
  | pair (a b : A)
  | single (a : A)
  deriving DecidableEq

/-- `OAns A` as a sum type. The `Fintype` instance goes through this rather than through a
union of images, so that a sum over `OAns A` splits into the two blocks (`OAns.sum_eq`), which
is what the measurement's normalization needs. -/
def OAns.equivSum : OAns A ≃ (A × A) ⊕ A where
  toFun
    | .pair a b => .inl (a, b)
    | .single a => .inr a
  invFun
    | .inl (a, b) => .pair a b
    | .inr a => .single a
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | a <;> rfl

instance : Fintype (OAns A) := Fintype.ofEquiv _ (OAns.equivSum (A := A)).symm

omit [DecidableEq A] in
/-- A sum over `OAns A` splits into the pairs and the singles. -/
theorem OAns.sum_eq {M : Type*} [AddCommMonoid M] (f : OAns A → M) :
    ∑ u, f u = (∑ p : A × A, f (.pair p.1 p.2)) + ∑ a, f (.single a) := by
  rw [← (OAns.equivSum (A := A)).symm.sum_comp f]
  simp [Fintype.sum_sum_type, OAns.equivSum]

instance [Inhabited A] : Inhabited (OAns A) := ⟨OAns.single default⟩

namespace SeededGame

variable (S : SeededGame V A)

/-- The question a player in role `r` receives on seed `z`: the oracle gets the seed itself,
an isolated player the question the corresponding original player would have received. -/
def oquestion : Role → V → Role × V
  | .oracle, z => (.oracle, z)
  | .alice, z => (.alice, S.LA z)
  | .bob, z => (.bob, S.LB z)

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
@[simp] theorem oquestion_fst (r : Role) (z : V) : (S.oquestion r z).1 = r := by
  cases r <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
@[simp] theorem oquestion_oracle (z : V) : S.oquestion .oracle z = (.oracle, z) := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
@[simp] theorem oquestion_alice (z : V) : S.oquestion .alice z = (.alice, S.LA z) := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
@[simp] theorem oquestion_bob (z : V) : S.oquestion .bob z = (.bob, S.LB z) := rfl

/-! ## The decision predicate of `fig:oracle-decider` -/

/-- The shape check: an oracle answers a pair, an isolated player a single answer. -/
def shapeOk : Role → OAns A → Bool
  | .oracle, .pair _ _ => true
  | .alice, .single _ => true
  | .bob, .single _ => true
  | _, _ => false

/-- The **game check**, step 1: an oracle's pair of answers must be accepted by the original
predicate at the pair of questions its seed determines. -/
def gameCheck : Role × V → OAns A → Bool
  | (.oracle, z), .pair a b => S.D (S.LA z) (S.LB z) a b
  | _, _ => true

/-- Check 2(b): an oracle's component for the other player's role must match that player's
answer. -/
def oracleVsPlayer : Role × V → Role × V → OAns A → OAns A → Bool
  | (.oracle, _), (.alice, _), .pair a _, .single a' => decide (a = a')
  | (.oracle, _), (.bob, _), .pair _ b, .single b' => decide (b = b')
  | _, _, _, _ => true

/-- The predicate of `fig:oracle-decider`: the shape checks, the game check for each oracle,
and the two consistency checks --- equal roles force equal answers, and an oracle's relevant
component must match an isolated player's answer. -/
def oaccepts (p q : Role × V) (u v : OAns A) : Bool :=
  shapeOk p.1 u && shapeOk q.1 v && S.gameCheck p u && S.gameCheck q v
    && (if p.1 = q.1 then decide (u = v) else true)
    && oracleVsPlayer p q u v && oracleVsPlayer q p v u

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem oaccepts_eq_false_of_ne {p : Role × V} {u v : OAns A} (h : u ≠ v) :
    S.oaccepts p p u v = false := by
  simp [oaccepts, h]

/-! ## The oracularized game -/

/-- The uniform distribution over the oracularized game's random choices: the ordered pair of
roles and the seed. -/
noncomputable def oDist (p q : Role × V) : ℝ :=
  ∑ s : Role × Role × V, (Fintype.card (Role × Role × V) : ℝ)⁻¹ *
    if (S.oquestion s.1 s.2.2, S.oquestion s.2.1 s.2.2) = (p, q) then 1 else 0

omit [Fintype A] [DecidableEq A] in
theorem oDist_nonneg (p q : Role × V) : 0 ≤ S.oDist p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)

omit [Fintype A] [DecidableEq A] in
theorem sum_oDist [Nonempty V] : ∑ p, ∑ q, S.oDist p q = 1 := by
  have hpos : 0 < Fintype.card (Role × Role × V) :=
    Fintype.card_pos_iff.mpr ⟨(default, default, Classical.arbitrary V)⟩
  simp only [oDist]
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  simp only [← Finset.mul_sum, Prod.mk.eta, Fintype.sum_ite_eq, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')

/-- **The oracularized game** (blueprint `thm:oracularization`, paper `sec:orac-def`). It is
synchronous with no further hypothesis: equal questions carry equal roles, and check 2(a)
rejects unequal answers there. -/
noncomputable def oracular [Nonempty V] : SynchronousGame (Role × V) (OAns A) where
  μ := S.oDist
  μ_nonneg := S.oDist_nonneg
  μ_sum_one := S.sum_oDist
  D := S.oaccepts
  synchronous _ _ _ h := S.oaccepts_eq_false_of_ne h

@[simp] theorem oracular_μ [Nonempty V] : S.oracular.μ = S.oDist := rfl

@[simp] theorem oracular_D [Nonempty V] : S.oracular.D = S.oaccepts := rfl

end SeededGame

end MIPRE

end

/- MIPRE.Foundations.HalmosDilation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The Halmos unitary of a partial isometry, and the dilation of a positive operator valued measure

Plain algebra in the ring of matrices over a star ring `R`, which
`MIPRE/Foundations/CommutingDilation.lean` reads with `R` the bounded operators on a Hilbert
space through `MIPRE/Foundations/OperatorMatrix.lean`.

* **The Halmos unitary** (`Halmos.extension`). For a partial isometry `w` (`w wᴴ w = w`) in
  `Matrix m m R`, the block matrix `[[w, 1 − w wᴴ], [1 − wᴴ w, wᴴ]]` on `m ⊕ m` is
  unitary (`conjTranspose_mul_extension`, `extension_mul_conjTranspose`). It extends `w` without
  comparing the two defect projections `1 − w wᴴ` and `1 − wᴴ w`; an extension of `w` inside
  `Matrix m m R` itself would have to compare them, and in infinite dimension, inside the
  commutant of another family of operators, that comparison is Murray–von Neumann theory.
* **The Naimark matrix** (`Halmos.naimark`). For a Kraus family `s : m → R`,
  `∑ a, s aᴴ s a = 1`, the matrix whose `a₀`-th column is `s` and whose other columns vanish
  is a partial isometry, with `wᴴ w` the matrix unit at `(a₀, a₀)`
  (`conjTranspose_naimark_mul_naimark'`, `naimark_mul_conjTranspose_mul'`); with self-adjoint
  entries, `∑ a, s a * s a = 1` (`conjTranspose_naimark_mul_naimark`,
  `naimark_mul_conjTranspose_mul`).
* **The dilated projections** (`Halmos.proj`). `proj w a := Uᴴ Q_a U`, with `U` the Halmos
  unitary and `Q_a` the diagonal projection onto the two copies of the coordinate `a`, is a star
  projection (`isStarProjection_proj`), the `proj w a` sum to one (`sum_proj`), the
  `(inl a₀, inl a₀)` entry of `proj (naimark s a₀) a` is `s aᴴ s a` (`proj_naimark_inl_inl'`),
  and `proj (naimark s a₀) a` commutes with the constant diagonal matrix of any `c` commuting
  with every `s a` (`commute_diagonal_proj_naimark`).

So `a ↦ proj (naimark s a₀) a` is a projection-valued measure that compresses, at the unit
vector `e_{inl a₀}`, to the positive operator valued measure `a ↦ s a * s a`, and it commutes
with whatever commutes with the `s a`. With `s a = √E_a` this is the commutation-preserving
Naimark dilation of `planning/mipco-track.md` §5, Phase 1(a), and of
`reports/co-generalization-audit.md` §4.
-/

namespace MIPRE

namespace Halmos

open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Ring R] [StarRing R]

/-! ## The Halmos unitary -/

/-- The Halmos extension of `w`: the block matrix `[[w, 1 − w wᴴ], [1 − wᴴ w, wᴴ]]`. -/
def extension (w : Matrix m m R) : Matrix (m ⊕ m) (m ⊕ m) R :=
  fromBlocks w (1 - w * wᴴ) (1 - wᴴ * w) wᴴ

theorem conjTranspose_extension (w : Matrix m m R) :
    (extension w)ᴴ = fromBlocks wᴴ (1 - wᴴ * w) (1 - w * wᴴ) w := by
  simp only [extension, fromBlocks_conjTranspose, conjTranspose_conjTranspose, conjTranspose_sub,
    conjTranspose_one, conjTranspose_mul]

section PartialIsometry

variable {w : Matrix m m R} (hw : w * wᴴ * w = w)
include hw

omit [DecidableEq m] in
theorem conjTranspose_mul_mul_conjTranspose : wᴴ * w * wᴴ = wᴴ := by
  have h := congrArg conjTranspose hw
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rwa [Matrix.mul_assoc]

theorem mul_sub_conjTranspose_mul : w * (1 - wᴴ * w) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hw, sub_self]

theorem sub_mul_conjTranspose_mul : (1 - w * wᴴ) * w = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hw, sub_self]

theorem conjTranspose_mul_sub : wᴴ * (1 - w * wᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    conjTranspose_mul_mul_conjTranspose hw, sub_self]

theorem sub_mul_conjTranspose : (1 - wᴴ * w) * wᴴ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, conjTranspose_mul_mul_conjTranspose hw, sub_self]

theorem sub_conjTranspose_mul_idem : (1 - wᴴ * w) * (1 - wᴴ * w) = 1 - wᴴ * w := by
  have hq : wᴴ * w * (wᴴ * w) = wᴴ * w := by
    rw [← Matrix.mul_assoc, conjTranspose_mul_mul_conjTranspose hw]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hq, sub_self, sub_zero]

theorem sub_mul_conjTranspose_idem : (1 - w * wᴴ) * (1 - w * wᴴ) = 1 - w * wᴴ := by
  have hp : w * wᴴ * (w * wᴴ) = w * wᴴ := by rw [← Matrix.mul_assoc, hw]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]

/-- **The Halmos extension of a partial isometry is an isometry.** -/
theorem conjTranspose_mul_extension : (extension w)ᴴ * extension w = 1 := by
  rw [conjTranspose_extension, extension, fromBlocks_multiply, sub_conjTranspose_mul_idem hw,
    conjTranspose_mul_sub hw, sub_mul_conjTranspose hw, sub_mul_conjTranspose_mul hw,
    mul_sub_conjTranspose_mul hw, sub_mul_conjTranspose_idem hw, ← fromBlocks_one]
  congr 1 <;> abel

/-- **The Halmos extension of a partial isometry is a co-isometry.** -/
theorem extension_mul_conjTranspose : extension w * (extension w)ᴴ = 1 := by
  rw [conjTranspose_extension, extension, fromBlocks_multiply, sub_mul_conjTranspose_idem hw,
    mul_sub_conjTranspose_mul hw, sub_mul_conjTranspose_mul hw, sub_mul_conjTranspose hw,
    conjTranspose_mul_sub hw, sub_conjTranspose_mul_idem hw, ← fromBlocks_one]
  congr 1 <;> abel

end PartialIsometry

/-! ## The dilated projections -/

/-- The diagonal projection of `R^(m ⊕ m)` onto the two copies of the coordinate `a`. -/
def coordProj (a : m) : Matrix (m ⊕ m) (m ⊕ m) R :=
  diagonal fun k => if k.elim id id = a then 1 else 0

omit [Fintype m] in
theorem conjTranspose_coordProj (a : m) :
    (coordProj a : Matrix (m ⊕ m) (m ⊕ m) R)ᴴ = coordProj a := by
  rw [coordProj, diagonal_conjTranspose]
  congr 1
  funext k
  split_ifs <;> simp_all

omit [StarRing R] in
theorem coordProj_mul_self (a : m) :
    (coordProj a : Matrix (m ⊕ m) (m ⊕ m) R) * coordProj a = coordProj a := by
  rw [coordProj, diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp

omit [StarRing R] in
theorem sum_coordProj : ∑ a, (coordProj a : Matrix (m ⊕ m) (m ⊕ m) R) = 1 := by
  ext k l
  rw [Matrix.sum_apply, one_apply]
  by_cases h : k = l
  · subst h
    simp [coordProj]
  · simp [coordProj, h]

/-- The dilated projection at the outcome `a`: `Uᴴ Q_a U`, for `U` the Halmos extension. -/
def proj (w : Matrix m m R) (a : m) : Matrix (m ⊕ m) (m ⊕ m) R :=
  (extension w)ᴴ * coordProj a * extension w

/-- **The dilated projections are star projections.** -/
theorem isStarProjection_proj {w : Matrix m m R} (hw : w * wᴴ * w = w) (a : m) :
    IsStarProjection (proj w a) where
  isIdempotentElem := by
    rw [IsIdempotentElem, proj]
    calc (extension w)ᴴ * coordProj a * extension w *
          ((extension w)ᴴ * coordProj a * extension w)
        = (extension w)ᴴ * coordProj a * (extension w * (extension w)ᴴ) * coordProj a *
            extension w := by
          simp only [Matrix.mul_assoc]
      _ = (extension w)ᴴ * (coordProj a * coordProj a) * extension w := by
          rw [extension_mul_conjTranspose hw, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (extension w)ᴴ * coordProj a * extension w := by rw [coordProj_mul_self]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, proj, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_coordProj, Matrix.mul_assoc]

/-- **The dilated projections sum to one.** -/
theorem sum_proj {w : Matrix m m R} (hw : w * wᴴ * w = w) : ∑ a, proj w a = 1 := by
  simp only [proj]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_coordProj, Matrix.mul_one,
    conjTranspose_mul_extension hw]

/-! ## The Naimark matrix -/

/-- The Naimark matrix of `s` at `a₀`: its `a₀`-th column is `s`, its other columns vanish. -/
def naimark (s : m → R) (a₀ : m) : Matrix m m R :=
  of fun i j => if j = a₀ then s i else 0

section Kraus

/-! ### A Kraus family

The column `s` need not be self-adjoint: `∑ a, s aᴴ s a = 1` is what makes the Naimark matrix a
partial isometry, and the dilation then compresses to `s aᴴ s a`. The self-adjoint case below is
this one with `s aᴴ = s a`. -/

omit [Fintype m] in
theorem conjTranspose_naimark_apply' (s : m → R) (a₀ i j : m) :
    (naimark s a₀)ᴴ i j = if i = a₀ then star (s j) else 0 := by
  rw [conjTranspose_apply, naimark, of_apply]
  split_ifs <;> simp

variable {s : m → R} (hsum : ∑ a, star (s a) * s a = 1)
include hsum

/-- `wᴴ w` is the matrix unit at `(a₀, a₀)`. -/
theorem conjTranspose_naimark_mul_naimark' (a₀ : m) :
    (naimark s a₀)ᴴ * naimark s a₀ = diagonal fun j => if j = a₀ then 1 else 0 := by
  ext i j
  rw [mul_apply, diagonal_apply]
  simp only [conjTranspose_naimark_apply']
  simp only [naimark, of_apply]
  by_cases hi : i = a₀ <;> by_cases hj : j = a₀
  · subst hi hj
    simpa using hsum
  · simp [hj, Ne.symm hj, hi]
  · simp [hi, hj]
  · simp [hi, hj]

/-- **The Naimark matrix of a Kraus family is a partial isometry.** -/
theorem naimark_mul_conjTranspose_mul' (a₀ : m) :
    naimark s a₀ * (naimark s a₀)ᴴ * naimark s a₀ = naimark s a₀ := by
  rw [Matrix.mul_assoc, conjTranspose_naimark_mul_naimark' hsum]
  ext i j
  rw [mul_diagonal, naimark, of_apply]
  split_ifs <;> simp

/-- **The dilation compresses to `s aᴴ s a` at `e_{inl a₀}`.** -/
theorem proj_naimark_inl_inl' (a₀ a : m) :
    proj (naimark s a₀) a (Sum.inl a₀) (Sum.inl a₀) = star (s a) * s a := by
  have hq := conjTranspose_naimark_mul_naimark' hsum a₀
  rw [proj, mul_apply, Fintype.sum_sum_type]
  simp only [coordProj, mul_diagonal, conjTranspose_apply, extension, fromBlocks_apply₁₁,
    fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, id_eq, hq, Matrix.sub_apply, one_apply,
    diagonal_apply]
  have h0 : ∀ b : m, ((if b = a₀ then (1 : R) else 0) -
      if b = a₀ then (if b = a₀ then 1 else 0) else 0) = 0 := by
    intro b
    split_ifs <;> simp
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, naimark, of_apply, ite_true]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Kraus

section Naimark

variable {s : m → R} (hs : ∀ a, star (s a) = s a)
include hs

omit [Fintype m] in
theorem conjTranspose_naimark_apply (a₀ i j : m) :
    (naimark s a₀)ᴴ i j = if i = a₀ then s j else 0 := by
  rw [conjTranspose_naimark_apply', hs]

variable (hsum : ∑ a, s a * s a = 1)
include hsum

omit [DecidableEq m] in
theorem sum_star_mul_self_of_selfAdjoint : ∑ a, star (s a) * s a = 1 := by
  simp only [hs]
  exact hsum

/-- `wᴴ w` is the matrix unit at `(a₀, a₀)`. -/
theorem conjTranspose_naimark_mul_naimark (a₀ : m) :
    (naimark s a₀)ᴴ * naimark s a₀ = diagonal fun j => if j = a₀ then 1 else 0 :=
  conjTranspose_naimark_mul_naimark' (sum_star_mul_self_of_selfAdjoint hs hsum) a₀

/-- **The Naimark matrix is a partial isometry.** -/
theorem naimark_mul_conjTranspose_mul (a₀ : m) :
    naimark s a₀ * (naimark s a₀)ᴴ * naimark s a₀ = naimark s a₀ :=
  naimark_mul_conjTranspose_mul' (sum_star_mul_self_of_selfAdjoint hs hsum) a₀

/-- **The dilation compresses to `s a * s a` at `e_{inl a₀}`.** -/
theorem proj_naimark_inl_inl (a₀ a : m) :
    proj (naimark s a₀) a (Sum.inl a₀) (Sum.inl a₀) = s a * s a := by
  rw [proj_naimark_inl_inl' (sum_star_mul_self_of_selfAdjoint hs hsum), hs]

omit hs hsum [StarRing R] in
theorem commute_diagonal_naimark {c : R} (hc : ∀ a, Commute c (s a)) (a₀ : m) :
    Commute (diagonal fun _ : m => c) (naimark s a₀) := by
  show _ = _
  ext i j
  rw [diagonal_mul, mul_diagonal, naimark, of_apply]
  split_ifs
  · exact (hc i).eq
  · simp

omit hsum in
theorem commute_diagonal_conjTranspose_naimark {c : R} (hc : ∀ a, Commute c (s a)) (a₀ : m) :
    Commute (diagonal fun _ : m => c) (naimark s a₀)ᴴ := by
  show _ = _
  ext i j
  rw [diagonal_mul, mul_diagonal, conjTranspose_naimark_apply hs]
  split_ifs
  · exact (hc j).eq
  · simp

end Naimark

omit [DecidableEq m] [StarRing R] in
theorem commute_fromBlocks_diagonal {D X Y Z W : Matrix m m R} (hX : Commute D X)
    (hY : Commute D Y) (hZ : Commute D Z) (hW : Commute D W) :
    Commute (fromBlocks D 0 0 D) (fromBlocks X Y Z W) := by
  show _ = _
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hX.eq, hY.eq, hZ.eq, hW.eq]

omit [Fintype m] [StarRing R] in
theorem diagonal_const_eq_fromBlocks (c : R) :
    (diagonal fun _ : m ⊕ m => c) =
      fromBlocks (diagonal fun _ => c) 0 0 (diagonal fun _ => c) := by
  rw [fromBlocks_diagonal]
  congr 1
  funext k
  cases k <;> rfl

/-- **The dilation commutes with whatever commutes with the `s a`.** -/
theorem commute_diagonal_proj_naimark {s : m → R} (hs : ∀ a, star (s a) = s a) {c : R}
    (hc : ∀ a, Commute c (s a)) (a₀ a : m) :
    Commute (diagonal fun _ : m ⊕ m => c) (proj (naimark s a₀) a) := by
  have hw := commute_diagonal_naimark hc a₀
  have hwt := commute_diagonal_conjTranspose_naimark hs hc a₀
  have h1 := Commute.one_right (diagonal fun _ : m => c)
  have hU : Commute (diagonal fun _ : m ⊕ m => c) (extension (naimark s a₀)) := by
    rw [diagonal_const_eq_fromBlocks, extension]
    exact commute_fromBlocks_diagonal hw (h1.sub_right (hw.mul_right hwt))
      (h1.sub_right (hwt.mul_right hw)) hwt
  have hUt : Commute (diagonal fun _ : m ⊕ m => c) (extension (naimark s a₀))ᴴ := by
    rw [diagonal_const_eq_fromBlocks, conjTranspose_extension]
    exact commute_fromBlocks_diagonal hwt (h1.sub_right (hwt.mul_right hw))
      (h1.sub_right (hw.mul_right hwt)) hw
  have hQ : Commute (diagonal fun _ : m ⊕ m => c) (coordProj a) := by
    show _ = _
    rw [coordProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    split_ifs <;> simp
  exact (hUt.mul_right hQ).mul_right hU

end Halmos

end MIPRE

end

/- MIPRE.Foundations.Blocks -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/











section

/-!
# Summing over assignments to a block-decomposed index type

A construction that reads only some coordinates of a uniformly random point needs to know that
those coordinates are themselves uniform, and independent of the rest. In the form a sum identity
takes, that is: when the index type is a sum, summing a function of the blocks' assignments over all
assignments to the whole gives the iterated sum over the blocks --- once per assignment of whatever
block the function ignores.

* `sum_arrow_pair` --- both blocks, which is the product measure written as an iterated sum;
* `sum_arrow_inl` --- the left block alone, at the cost of one factor of the right block's count.

Nothing here is about fields, lines or games. The only reason the file exists is that the padded
space of the combining stage (`MIPRE/Background/QLD/Padded.lean`) is `F_q^{4m}` with its coordinates
split into blocks, and every distributional statement about that splitting reduces to these two.
-/

noncomputable section

namespace MIPRE

open Finset

variable {α β F M : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype F]
  [AddCommMonoid M]

/-- An assignment to a sum index type is a pair of assignments to the summands. Spelled out rather
than taken from `Equiv.sumArrowEquivProdArrow` so that both directions compute by `rfl`. -/
def sumArrow (α β F : Type*) : (α ⊕ β → F) ≃ (α → F) × (β → F) where
  toFun u := (fun a => u (.inl a), fun b => u (.inr b))
  invFun p := Sum.elim p.1 p.2
  left_inv u := by funext j; cases j <;> rfl
  right_inv _ := rfl

/-- **Both blocks of a uniform assignment are uniform and independent.** -/
theorem sum_arrow_pair (g : (α → F) → (β → F) → M) :
    ∑ u : α ⊕ β → F, g (fun a => u (.inl a)) (fun b => u (.inr b))
      = ∑ wa : α → F, ∑ wb : β → F, g wa wb := by
  classical
  rw [← Equiv.sum_comp (sumArrow α β F).symm
    (fun u : α ⊕ β → F => g (fun a => u (.inl a)) (fun b => u (.inr b)))]
  exact Fintype.sum_prod_type _

/-- **The left block of a uniform assignment is uniform**, each value counted once per assignment
to the right block. -/
theorem sum_arrow_inl (g : (α → F) → M) :
    ∑ u : α ⊕ β → F, g (fun a => u (.inl a))
      = Fintype.card (β → F) • ∑ wa : α → F, g wa := by
  classical
  rw [show (∑ u : α ⊕ β → F, g (fun a => u (.inl a)))
      = ∑ u : α ⊕ β → F, (fun wa (_ : β → F) => g wa) (fun a => u (.inl a))
        (fun b => u (.inr b)) from rfl,
    sum_arrow_pair (fun wa (_ : β → F) => g wa),
    Finset.sum_congr rfl fun wa _ => Finset.sum_const (g wa), Finset.card_univ,
    Finset.sum_nsmul]

/-! ## Rewriting, reordering and scaling nested sums

A block decomposition turns one sum into two, and the new sums appear where the old one was. Getting
from there to a statement about each block's own law is bookkeeping: rewrite a sum that sits under
others, move one sum past its neighbours, and pull a constant multiplier out. These are the three
moves, stated at the arities the padded space needs, so that a proof can name the step it is taking
instead of rebuilding a `Finset.sum_congr` tower each time.
-/

section Bookkeeping

variable {A B C D E G M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype G] [AddCommMonoid M]

theorem sum_congr1 {f g : A → M} (h : ∀ a, f a = g a) : ∑ a : A, f a = ∑ a : A, g a :=
  Finset.sum_congr rfl fun a _ => h a

theorem sum_congr2 {f g : A → B → M} (h : ∀ a b, f a b = g a b) :
    ∑ a : A, ∑ b : B, f a b = ∑ a : A, ∑ b : B, g a b :=
  sum_congr1 fun a => sum_congr1 fun b => h a b

theorem sum_congr3 {f g : A → B → C → M} (h : ∀ a b c, f a b c = g a b c) :
    ∑ a : A, ∑ b : B, ∑ c : C, f a b c = ∑ a : A, ∑ b : B, ∑ c : C, g a b c :=
  sum_congr1 fun a => sum_congr2 fun b c => h a b c

theorem sum_congr4 {f g : A → B → C → D → M} (h : ∀ a b c d, f a b c d = g a b c d) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d
      = ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, g a b c d :=
  sum_congr1 fun a => sum_congr3 fun b c d => h a b c d

theorem sum_nsmul1 (n : ℕ) (f : A → M) : ∑ a : A, n • f a = n • ∑ a : A, f a :=
  Finset.sum_nsmul _ _ _

theorem sum_nsmul2 (n : ℕ) (f : A → B → M) :
    ∑ a : A, ∑ b : B, n • f a b = n • ∑ a : A, ∑ b : B, f a b := by
  rw [sum_congr1 fun a => sum_nsmul1 n (f a), sum_nsmul1]

theorem sum_nsmul3 (n : ℕ) (f : A → B → C → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, n • f a b c = n • ∑ a : A, ∑ b : B, ∑ c : C, f a b c := by
  rw [sum_congr1 fun a => sum_nsmul2 n (f a), sum_nsmul1]

theorem sum_nsmul4 (n : ℕ) (f : A → B → C → D → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, n • f a b c d
      = n • ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d := by
  rw [sum_congr1 fun a => sum_nsmul3 n (f a), sum_nsmul1]

/-- Moving the second of four nested sums inwards to last place. -/
theorem sum_comm_four_in (f : A → B → C → D → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d
      = ∑ a : A, ∑ c : C, ∑ d : D, ∑ b : B, f a b c d := by
  refine sum_congr1 fun a => ?_
  rw [Finset.sum_comm]
  exact sum_congr1 fun c => Finset.sum_comm

/-- Swapping the second and third of four nested sums. -/
theorem sum_comm_four_mid (f : A → B → C → D → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d
      = ∑ a : A, ∑ c : C, ∑ b : B, ∑ d : D, f a b c d :=
  sum_congr1 fun a => Finset.sum_comm

/-- Moving the second of six nested sums inwards past the next two. A block decomposition produces
the two sides' data interleaved, and this is what puts each side's data back together. -/
theorem sum_comm_six (f : A → B → C → D → E → G → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ x : G, f a b c d e x
      = ∑ a : A, ∑ c : C, ∑ d : D, ∑ b : B, ∑ e : E, ∑ x : G, f a b c d e x := by
  refine sum_congr1 fun a => ?_
  rw [Finset.sum_comm]
  exact sum_congr1 fun c => Finset.sum_comm

/-- Swapping the fourth and fifth of six nested sums. -/
theorem sum_comm_six_swap (f : A → B → C → D → E → G → M) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ x : G, f a b c d e x
      = ∑ a : A, ∑ b : B, ∑ c : C, ∑ e : E, ∑ d : D, ∑ x : G, f a b c d e x :=
  sum_congr3 fun a b c => Finset.sum_comm

/-- Only the first component of a pair is read. -/
theorem sum_prod_fst [DecidableEq A] (h : A → M) :
    ∑ p : A × B, h p.1 = Fintype.card B • ∑ a : A, h a := by
  classical
  rw [← Finset.univ_product_univ, Finset.sum_product]
  exact (sum_congr1 fun a => Finset.sum_const (h a)).trans
    (by rw [Finset.card_univ, sum_nsmul1])

end Bookkeeping

/-! ## Marginals of a uniform average

A uniform average of a quantity that depends on only part of the sample is the uniform average over
that part. Stated once, for an arbitrary splitting of the sample space given as an equivalence with a
product, it is what relates the Pauli basis test's single content --- which carries both sides' points
but *one* seed and *one* raw direction --- to a product of two independent line-point laws: each
side's own data has the same marginal under both.
-/

section Marginal

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty γ]

/-- **A uniform average of a function of one factor is the uniform average over that factor.** -/
theorem avg_comp_equiv_fst (e : α ≃ β × γ) (f : β → ℝ) :
    ∑ a : α, (Fintype.card α : ℝ)⁻¹ * f (e a).1 = ∑ b : β, (Fintype.card β : ℝ)⁻¹ * f b := by
  classical
  have : Nonempty β := ⟨(e (Classical.arbitrary α)).1⟩
  have hcard : Fintype.card α = Fintype.card β * Fintype.card γ := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hγ : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Equiv.sum_comp e (fun p : β × γ => (Fintype.card α : ℝ)⁻¹ * f p.1),
    Fintype.sum_prod_type]
  refine sum_congr1 fun b => ?_
  have hb : ∀ c : γ, (Fintype.card α : ℝ)⁻¹ * f ((b, c) : β × γ).1
      = (Fintype.card α : ℝ)⁻¹ * f b := fun _ => rfl
  rw [sum_congr1 hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul]
  field_simp


end Marginal

end MIPRE

end
end

/- MIPRE.LCS.Measurement -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/


section

/-!
# Projector Measurement Systems

This module defines the concept of a projector-valued measurement (PVM) in a general star-ring.
A measurement system is a family of self-adjoint, idempotent, and mutually orthogonal elements
that sum to the identity.

## Key Definitions
- `IsMeasurementSystem`: A property of a family of elements $\{E_i\}_{i \in I}$ indicating
  they form a valid measurement system.
- `inducedMeasurementSystem`: A construction to build a measurement over a smaller outcome space
  given a function $g : I \to J$.

## Key Lemmas
- `IsMeasurementSystem.commute`: Projectors in a measurement system always commute with each other.
- `IsMeasurementSystem.sum_mul_sum`: The product of two sums of projectors corresponds to the sum
  over the intersection of the outcome sets.
-/

namespace MIPRE.LCS


variable {R : Type*} [Ring R] [StarRing R]

/-- A projector-valued measurement in a star-ring: a family of self-adjoint, idempotent,
mutually orthogonal elements that sum to the identity. -/
structure IsMeasurementSystem
  {I : Type*} [Fintype I]
  (f : I → R) : Prop where
  /-- The measurement operators sum to one. -/
  sum_one      : ∑ x, f x = 1
  /-- Each measurement operator is idempotent. -/
  idempotent   : ∀ x, f x * f x = f x
  /-- Distinct measurement operators are orthogonal. -/
  orthogonal   : ∀ x y, x ≠ y → f x * f y = 0
  /-- Each measurement operator is self-adjoint. -/
  self_adjoint : ∀ x, star (f x) = f x

/-- The measurement on outcome space `J` induced by pushing a measurement on `I` forward
along `g : I → J`, summing the operators over each fiber. -/
noncomputable def inducedMeasurementSystem {I J : Type*} [Fintype I] [Fintype J]
  [DecidableEq J] (f : I → R) (g : I → J) : J → R :=
  fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), f i

lemma IsMeasurementSystem.induced
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (f : I → R) (h : IsMeasurementSystem f) (g : I → J) :
  IsMeasurementSystem (inducedMeasurementSystem f g) where
  sum_one := by
    dsimp [inducedMeasurementSystem]
    rw [Finset.sum_fiberwise Finset.univ g f, h.sum_one]
  idempotent j := by
    dsimp [inducedMeasurementSystem]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [Finset.mul_sum]
    have : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), f x * f i = f x * f x := by
      apply Finset.sum_eq_single x
      · intro y _ hxy; exact h.orthogonal x y hxy.symm
      · intro hnx; exact (hnx hx).elim
    rw [this, h.idempotent x]
  orthogonal j1 j2 hj := by
    dsimp [inducedMeasurementSystem]
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero (fun x hx ↦ ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero (fun y hy ↦ ?_)
    apply h.orthogonal
    rintro rfl
    exact hj ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hy).2)
  self_adjoint j := by
    dsimp [inducedMeasurementSystem]
    rw [star_sum]
    exact Finset.sum_congr rfl (fun x _ ↦ h.self_adjoint x)


lemma IsMeasurementSystem.commute {I} [Fintype I] {f : I → R}
  (h : IsMeasurementSystem f) (x y : I) : Commute (f x) (f y) := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [Commute, SemiconjBy, h.orthogonal x y hxy, h.orthogonal y x (Ne.symm hxy)]

lemma IsMeasurementSystem.commute_sum {I} [Fintype I] {f : I → R}
  (h : IsMeasurementSystem f) (A B : Finset I) : Commute (∑ x ∈ A, f x) (∑ y ∈ B, f y) :=
  Commute.sum_left _ _ _ (fun x _ ↦
    Commute.sum_right _ _ _ (fun y _ ↦ IsMeasurementSystem.commute h x y))


lemma IsMeasurementSystem.sum_mul_sum {I} [Fintype I] [DecidableEq I] {f : I → R}
    (h : IsMeasurementSystem f) (S T : Finset I) :
    (∑ x ∈ S, f x) * (∑ y ∈ T, f y) = ∑ x ∈ (S ∩ T), f x := by
  classical
  rw [Finset.sum_mul]
  have h_mul (x : I) : f x * ∑ y ∈ T, f y = if x ∈ T then f x else 0 := by
    rw [Finset.mul_sum]
    by_cases hxT : x ∈ T
    · rw [if_pos hxT]
      have : ∑ y ∈ T, f x * f y = f x * f x := by
        apply Finset.sum_eq_single x
        · intro b _ hb; exact h.orthogonal x b (Ne.symm hb)
        · intro hnx; exact (hnx hxT).elim
      rw [this, h.idempotent x]
    · rw [if_neg hxT]
      apply Finset.sum_eq_zero
      intro y hy
      apply h.orthogonal
      intro h_eq; subst h_eq; contradiction
  rw [Finset.sum_congr rfl (fun x _ ↦ h_mul x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]

lemma IsMeasurementSystem.eq_of_forall_mul_eq {I} [Fintype I] {f : I → R}
    (h : IsMeasurementSystem f)
    {T U : R} (heq : ∀ x, T * f x = U * f x) : T = U := by
  calc T = T * 1 := (mul_one T).symm
       _ = T * ∑ x, f x := by rw [h.sum_one]
       _ = ∑ x, T * f x := by rw [Finset.mul_sum]
       _ = ∑ x, U * f x := Finset.sum_congr rfl (fun x _ ↦ heq x)
       _ = U * ∑ x, f x := by rw [← Finset.mul_sum]
       _ = U * 1 := by rw [h.sum_one]
       _ = U := mul_one U

lemma IsMeasurementSystem.sum_mul_single {I} [Fintype I] [DecidableEq I] {f : I → R}
    (h : IsMeasurementSystem f) (S : Finset I) (x : I) :
    (∑ y ∈ S, f y) * f x = if x ∈ S then f x else 0 := by
  classical
  split_ifs with hx
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem x hx]
    · exact h.idempotent x
    · intro y _ hyx; exact h.orthogonal y x hyx
  · rw [Finset.sum_mul, Finset.sum_eq_zero]
    intro y hy
    exact h.orthogonal y x (by rintro rfl; exact hx hy)

end MIPRE.LCS

end

/- MIPRE.LCS.Common -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/


section

/-!
# Common Utilities for LCS Games

This module provides technical lemmas and definitions for signs, indicator functions,
and basic properties of the outcome space $\mathbb{F}_2$.

## Key Definitions
- `observableSign`: Returns $1$ if $a=0$ or $-1$ if $a=1$.

## Key Lemmas
- `sign_mul`: The product of signs corresponds to the sum in $\mathbb{F}_2$.
- `sign_indicator`: Relates the sign-based expression $(1/2)(1 + (-1)^{b+s})$
  to the Kronecker delta.
-/

namespace MIPRE.LCS




/-- Case analysis for `ZMod 2`. -/
lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

@[simp] lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

/-- The `ZMod 2` counterpart of `Fin.sum_univ_two`. -/
lemma sum_univ_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

lemma sign_mul (a b : ZMod 2) :
    (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val = (-1 : ℂ) ^ (a + b).val := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
      simp [ZMod.val_add]


/-- Arithmetic helper: the sign factor `$(1/2)(1 + (-1)^b * (-1)^s)$` equals the
indicator `s = b`. -/
lemma sign_indicator (b s : ZMod 2) :
    (1 / 2 : ℂ) + (1 / 2 : ℂ) * (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ s.val = if s = b then 1 else 0 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one s with rfl | rfl <;>
      norm_num [ZMod.val_zero, zmod_two_val_one]


/-- The sign `(-1)^a` of an `𝔽₂`-value: `1` for `a = 0` and `-1` for `a = 1`. -/
def observableSign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

lemma sign_sq (x : ZMod 2) : (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ x.val = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> norm_num [ZMod.val_zero, zmod_two_val_one]

lemma prod_sign_eq_sum_sign_aux {G : Layout} {i : Fin G.r}
  (x : Layout.Assignment G i) (s : Finset (G.V i)) :
  (s.prod fun j ↦ (-1 : ℂ) ^ (x j).val) =
    (-1 : ℂ) ^ ((s.sum fun j ↦ (x j : ZMod 2)).val) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, sign_mul]

lemma prod_sign_eq_sum_sign {G : Layout} (i : Fin G.r) (x : Layout.Assignment G i) :
  ((G.V i).attach.prod fun j ↦ (-1 : ℂ) ^ (x j).val) =
    (-1 : ℂ) ^ ((∑ j : G.V i, (x j : ZMod 2)).val) :=
  prod_sign_eq_sum_sign_aux x _

lemma finset_filter_eq_inter_univ_filter {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S.filter p = S ∩ Finset.univ.filter p := by
  ext x; simp

end MIPRE.LCS

end

/- MIPRE.LCS.Observable -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/








section

/-!
# Observables in LCS Games

This module defines the algebraic properties of quantum observables
in the context of Linear Constraint System (LCS) games. An observable
is represented as a self-adjoint, involutive operator.

## Key Definitions
- `IsObservable`: A property of an element $O$ in a star-ring if $O^2=1$ and $O^\dagger=O$.
- `observableOfMeasurementSystem`: Constructs an observable from a binary projector measurement $P$
  as $O = P_0 - P_1$.

## Key Lemmas
- `isObservable_observableOfMeasurementSystem`: Verifies that the difference of projectors
  in a binary measurement forms a valid observable.
-/

namespace MIPRE.LCS


variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

/-- A binary observable in a star-ring: a self-adjoint involution. -/
structure IsObservable (O : R) : Prop where
  /-- The observable squares to one. -/
  involutive   : O * O = 1
  /-- The observable is self-adjoint. -/
  self_adjoint : star O = O

/-- The `±1`-observable `P₀ - P₁` associated with a binary measurement. -/
def observableOfMeasurementSystem (f : ZMod 2 → R) : R :=
  f 0 - f 1


omit [Algebra ℂ R] in
lemma isObservable_observableOfMeasurementSystem
  (f : ZMod 2 → R) (h : IsMeasurementSystem f) :
  IsObservable (observableOfMeasurementSystem f) where
  involutive := by
    dsimp [observableOfMeasurementSystem]
    rw [sub_mul, mul_sub, mul_sub, h.idempotent 0, h.idempotent 1]
    rw [h.orthogonal 0 1 (by decide), h.orthogonal 1 0 (by decide)]
    rw [sub_zero, zero_sub, sub_neg_eq_add]
    exact (sum_univ_zmod_two f).symm.trans h.sum_one
  self_adjoint := by
    dsimp [observableOfMeasurementSystem]
    rw [star_sub, h.self_adjoint 0, h.self_adjoint 1]

lemma binary_measurement_eq_projector (f : ZMod 2 → R) (h : IsMeasurementSystem f) (y : ZMod 2) :
    f y = (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ y.val • observableOfMeasurementSystem f) := by
  have hsum := h.sum_one
  rw [sum_univ_zmod_two] at hsum
  unfold observableOfMeasurementSystem
  have hy : y = 0 ∨ y = 1 := zmod_two_eq_zero_or_one y
  rcases hy with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_smul, ← hsum]
    have h1 : f 0 + f 1 + (f 0 - f 1) = f 0 + f 0 := by abel
    rw [h1, ← one_smul ℂ (f 0), ← add_smul]
    have h2 : (1 / 2 : ℂ) * (1 + 1 : ℂ) = 1 := by norm_num
    rw [smul_smul, h2, one_smul]
  · simp only [zmod_two_val_one, pow_one]
    have h1 : (1 : R) + (-1 : ℂ) • (f 0 - f 1) = f 1 + f 1 := by
      rw [← hsum, neg_smul, one_smul]; abel
    rw [h1, ← one_smul ℂ (f 1), ← add_smul]
    have h2 : (1 / 2 : ℂ) * (1 + 1 : ℂ) = 1 := by norm_num
    rw [smul_smul, h2, one_smul]

end MIPRE.LCS

end

/- MIPRE.LCS.Strategy.ObservableToProjector -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/








section

/-!
# Conversion from Observables to Projectors

This module defines the mapping from observables (self-adjoint involutive operators)
to projector measurement systems and proves their fundamental algebraic properties.

Given an observable $O$, we define two projectors $P_0, P_1$ corresponding to
the outcomes $\{0, 1\} \subseteq \mathbb{F}_2$:
- $P_0 = \frac{1}{2}(I + O)$
- $P_1 = \frac{1}{2}(I - O)$

These projectors form a complete binary measurement system.
-/

namespace MIPRE.LCS


variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]


/-- Converts an observable $O$ and an outcome $a \in \{0, 1\}$ to a projector
$P = (1/2)(I + (-1)^a O)$. -/
noncomputable def observableToProjector
  (O : R) (a : ZMod 2) : R :=
  (1 / 2 : ℂ) • (1 + observableSign a • O)

/-- If $O$ is an observable, then the projector
$P_a = (1/2)(1 + (-1)^a O)$ is self-adjoint. -/
lemma star_observableToProjector (O : R) (hO : IsObservable O) (a : ZMod 2) :
    star (observableToProjector O a) = observableToProjector O a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  all_goals (
    simp [observableToProjector]
    simp [observableSign]
    simp [hO.self_adjoint]
  )

omit [StarModule ℂ R] in
/-- If $O$ is an observable, then each $\mathrm{observableToProjector}(O,a)$ is idempotent,
so it is a projector. -/
lemma idempotent_observableToProjector (O : R) (hO : IsObservable O) (a : ZMod 2) :
    observableToProjector O a * observableToProjector O a = observableToProjector O a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · calc
      observableToProjector O 0 * observableToProjector O 0
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((1 + O) * (1 + O)) := by
              simpa [observableToProjector, observableSign] using
                (smul_mul_smul (1 / 2 : ℂ) (1 + O) (1 / 2 : ℂ) (1 + O))
      _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((2 : ℂ) • (1 + O)) := by
            congr 1
            rw [add_mul, one_mul, mul_add, mul_one, hO.involutive]
            rw [two_smul]
            abel
      _ = (1 / 2 : ℂ) • (1 + O) := by
            rw [smul_smul]
            norm_num
      _ = observableToProjector O 0 := by
            simp [observableToProjector, observableSign]
  · calc
      observableToProjector O 1 * observableToProjector O 1
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((1 + (-1 : ℂ) • O) * (1 + (-1 : ℂ) • O)) := by
              simpa [observableToProjector, observableSign] using
                (smul_mul_smul (1 / 2 : ℂ) (1 + (-1 : ℂ) • O) (1 / 2 : ℂ) (1 + (-1 : ℂ) • O))
      _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((2 : ℂ) • (1 + (-1 : ℂ) • O)) := by
            congr 1
            rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul, hO.involutive]
            norm_num
            simp [two_smul, add_assoc, add_left_comm, add_comm]
      _ = (1 / 2 : ℂ) • (1 + (-1 : ℂ) • O) := by
            rw [smul_smul]
            norm_num
      _ = observableToProjector O 1 := by
            simp [observableToProjector, observableSign]

omit [StarModule ℂ R] in
/-- The two projectors associated to the two outcomes of a single observable are orthogonal:
$P_0 P_1 = 0$. -/
lemma orthogonal_observableToProjector (O : R) (hO : IsObservable O) :
    observableToProjector O 0 * observableToProjector O 1 = 0 := by
  calc
    observableToProjector O 0 * observableToProjector O 1
        = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((1 + O) * (1 + (-1 : ℂ) • O)) := by
            simpa [observableToProjector, observableSign] using
              (smul_mul_smul (1 / 2 : ℂ) (1 + O) (1 / 2 : ℂ) (1 + (-1 : ℂ) • O))
      _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (0 : R) := by
          congr 1
          rw [add_mul, one_mul, mul_add, mul_one, mul_smul_comm, hO.involutive]
          norm_num
      _ = 0 := by simp

omit [StarRing R] [StarModule ℂ R] in
/-- The two projectors associated to a single observable form a complete binary measurement:
$P_0 + P_1 = 1$. -/
lemma sum_one_observableToProjector (O : R) :
    observableToProjector O 0 + observableToProjector O 1 = 1 := by
  calc
    observableToProjector O 0 + observableToProjector O 1
    = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • (1 : R) := by
      rw [observableToProjector, observableToProjector, observableSign, observableSign, if_pos rfl,
        if_neg (by decide)]
      simp [smul_add, add_assoc, ← add_smul]
    _ = 1 := by
      norm_num

omit [StarModule ℂ R] in
lemma observable_mul_observableToProjector
    (O : R) (hO : IsObservable O) (a : ZMod 2) :
    O * observableToProjector O a =
      ((-1 : ℂ) ^ a.val) • observableToProjector O a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · simp [observableToProjector, observableSign, hO.involutive, mul_add,
      smul_add, add_comm]
  · simp [observableToProjector, observableSign, hO.involutive, mul_add,
      smul_add, add_comm]

omit [StarRing R] [StarModule ℂ R] in
/-- If observables $O₁$ and $O₂$ commute, then all corresponding projectors
$P_a(O₁)$ and $P_b(O₂)$ commute as well. -/
lemma commute_observableToProjector {O1 O2 : R} (h : Commute O1 O2) (a b : ZMod 2) :
    Commute (observableToProjector O1 a) (observableToProjector O2 b) := by
  rw [observableToProjector, observableToProjector]
  apply Commute.smul_right
  apply Commute.smul_left
  apply Commute.add_left (.one_left _)
  apply Commute.add_right (.one_right _)
  exact (h.smul_left _).smul_right _

/-- Given an observable $O$, the mapping `observableToProjector O` is a measurement system. -/
lemma isMeasurementSystem_observableToProjector (O : R) (hO : IsObservable O) :
    IsMeasurementSystem (observableToProjector O) where
  sum_one := by
    rw [sum_univ_zmod_two, sum_one_observableToProjector]
  idempotent a := idempotent_observableToProjector O hO a
  orthogonal a b hab := by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
        try exact absurd rfl hab
    · exact orthogonal_observableToProjector O hO
    · rw [commute_observableToProjector (Commute.refl O) 1 0]
      exact orthogonal_observableToProjector O hO
  self_adjoint a := star_observableToProjector O hO a

end MIPRE.LCS

end

/- MIPRE.LCS.Strategy.ProjectorStrategy -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/






section

/-!
# Projector-based Strategy for LCS Games

This module defines the standard formalism for LCS game strategies using
projector measurement systems. In this formalism, players' strategies are
represented by families of projectors $\{E_{i,x}\}$ and $\{F_{j,y}\}$.

## Key Definitions
- `ProjectorStrategy`: The core structure representing a projector-based strategy.
- `ProjectorStrategy.aliceObs`, `ProjectorStrategy.bobObs`: Derived observables extracted
  from the projector measurements.

## Key Lemmas
- `ProjectorStrategy.isObservable_aliceObs`, `ProjectorStrategy.isObservable_bobObs`:
  Proves that the derived operators are observables.
- `ProjectorStrategy.aliceObs_commute`, `alice_bob_commute`: Verification of commutation relations.
-/

namespace MIPRE.LCS


variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
variable {G : Layout}

/-- A projector-based strategy for the LCS layout `G`: Alice has one measurement per
equation, with outcomes the local assignments; Bob has one binary measurement per
variable; and every projector of Alice commutes with every projector of Bob. -/
structure ProjectorStrategy
  (R : Type*) [Ring R] [StarRing R]
  (G : Layout) where
  /-- Alice's measurement for equation `i`, indexed by local assignments. -/
  E : ∀ i, (Layout.Assignment G i → R)
  /-- Bob's binary measurement for each variable. -/
  F : Fin G.s → (ZMod 2 → R)
  /-- Alice's families are measurement systems. -/
  alice_ms : ∀ i, IsMeasurementSystem (E i)
  /-- Bob's families are measurement systems. -/
  bob_ms   : ∀ j, IsMeasurementSystem (F j)
  /-- Every projector of Alice commutes with every projector of Bob. -/
  alice_bob_commute : ∀ i j α β, E i α * F j β = F j β * E i α

/-- Alice's derived observable for variable `j` in equation `i`: the `±1`-observable of
the marginal of her equation-`i` measurement on the `j`-th coordinate. -/
noncomputable def ProjectorStrategy.aliceObs
  (strat : ProjectorStrategy R G) (i : Fin G.r) (j : G.V i) : R :=
  observableOfMeasurementSystem (inducedMeasurementSystem (strat.E i) (fun x ↦ x j))

/-- Bob's derived observable `F j 0 - F j 1` for variable `j`. -/
def ProjectorStrategy.bobObs (strat : ProjectorStrategy R G) (j : Fin G.s) : R :=
  observableOfMeasurementSystem (strat.F j)

section WithStrategy

variable (strat : ProjectorStrategy R G)

local notation "A[" i ", " j "]" => ProjectorStrategy.aliceObs strat i j
local notation "B[" j "]" => ProjectorStrategy.bobObs strat j
local notation "E[" i ", " x "]" => strat.E i x
local notation "F[" j ", " y "]" => strat.F j y


omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.isObservable_bobObs (j : Fin G.s) :
  IsObservable B[j] :=
  isObservable_observableOfMeasurementSystem (strat.F j) (strat.bob_ms j)

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.isObservable_aliceObs (i : Fin G.r) (j : G.V i) :
  IsObservable A[i, j] :=
  isObservable_observableOfMeasurementSystem _
    (IsMeasurementSystem.induced _ (strat.alice_ms i) _)


omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.aliceObs_commute (i : Fin G.r) (j j' : G.V i) :
  Commute A[i, j] A[i, j'] := by
  let comm := IsMeasurementSystem.commute_sum (strat.alice_ms i)
  exact Commute.sub_left (Commute.sub_right (comm _ _) (comm _ _))
    (Commute.sub_right (comm _ _) (comm _ _))

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.aliceObs_commute_bobObs (i : Fin G.r) (k : G.V i)
    (j_var : Fin G.s) :
    Commute A[i, k] B[j_var] := by
  unfold ProjectorStrategy.aliceObs ProjectorStrategy.bobObs observableOfMeasurementSystem
    inducedMeasurementSystem
  apply Commute.sub_left <;> apply Commute.sub_right
  all_goals {
    apply Commute.sum_left; intro x _; apply strat.alice_bob_commute }

omit [StarModule ℂ R] in
lemma ProjectorStrategy.aliceObs_mul_E (i : Fin G.r)
  (j : G.V i) (x : Layout.Assignment G i) :
  A[i, j] * E[i, x] = ((-1 : ℂ) ^ (x j).val) • E[i, x] := by
  classical
  unfold ProjectorStrategy.aliceObs observableOfMeasurementSystem inducedMeasurementSystem
  rw [sub_mul, IsMeasurementSystem.sum_mul_single (strat.alice_ms i),
    IsMeasurementSystem.sum_mul_single (strat.alice_ms i)]
  rcases zmod_two_eq_zero_or_one (x j) with h | h <;> simp [h]

omit [StarModule ℂ R] in
lemma ProjectorStrategy.aliceObs_noncommProd_mul_E (i : Fin G.r)
  (s : Finset (G.V i)) (x : Layout.Assignment G i)
  (comm :
    (s : Set (G.V i)).Pairwise (fun j j' ↦ Commute A[i, j] A[i, j'])) :
  s.noncommProd (fun j ↦ A[i, j]) comm * E[i, x] =
    (s.prod fun j ↦ (-1 : ℂ) ^ (x j).val) • E[i, x] := by
  classical
  induction s using Finset.cons_induction_on with
  | empty =>
      simp
  | cons a s ha ih =>
      rw [Finset.noncommProd_cons, Finset.prod_cons, mul_assoc, ih]
      · rw [Algebra.mul_smul_comm, ProjectorStrategy.aliceObs_mul_E]
        simp [smul_smul, mul_comm]

/-- The product of Alice's observables for all variables in equation `i`. -/
noncomputable def ProjectorStrategy.aliceRowProd (i : Fin G.r) : R :=
  (G.V i).attach.noncommProd (fun j ↦ A[i, j])
    (fun j _ j' _ _ ↦ ProjectorStrategy.aliceObs_commute strat i j j')

/-- Paper-style notation for `ProjectorStrategy.aliceRowProd strat i`. -/
local notation "∏ₐ[" i "]" => ProjectorStrategy.aliceRowProd strat i

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.bobObs_commute_aliceRowProd (i : Fin G.r) (j : G.V i) :
    Commute B[↑j] ∏ₐ[i] := by
  unfold ProjectorStrategy.aliceRowProd
  apply Finset.noncommProd_commute
  intro k _
  exact (ProjectorStrategy.aliceObs_commute_bobObs strat i k ↑j).symm

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.aliceObs_commute_aliceRowProd (i : Fin G.r)
    (j : G.V i) :
    Commute A[i, j] ∏ₐ[i] := by
  unfold ProjectorStrategy.aliceRowProd
  apply Finset.noncommProd_commute
  intro k _
  exact ProjectorStrategy.aliceObs_commute strat i j k

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma ProjectorStrategy.bob_measurement_recover (j : Fin G.s) :
    F[j, 0] - F[j, 1] = B[j] ∧ F[j, 0] + F[j, 1] = 1 := by
  constructor
  · change _ = observableOfMeasurementSystem (strat.F j)
    simp [observableOfMeasurementSystem]
  · have h := (strat.bob_ms j).sum_one
    rw [sum_univ_zmod_two] at h
    exact h

omit [StarModule ℂ R] in
lemma ProjectorStrategy.F_eq_observableToProjector (j : Fin G.s) (y : ZMod 2) :
  F[j, y] = observableToProjector B[j] y := by
  classical
  unfold ProjectorStrategy.bobObs observableOfMeasurementSystem observableToProjector observableSign
  have hsum := (strat.bob_ms j).sum_one
  rw [sum_univ_zmod_two] at hsum
  rcases zmod_two_eq_zero_or_one y with rfl | rfl
  · simp only [← hsum]
    symm
    calc
      (1 / 2 : ℂ) • (strat.F j 0 + strat.F j 1 + (1 : ℂ) • (strat.F j 0 - strat.F j 1))
      _ = (1 / 2 : ℂ) • (strat.F j 0 + strat.F j 0) := by
        congr 1; simp only [one_smul]; abel
      _ = (1 / 2 : ℂ) • strat.F j 0 + (1 / 2 : ℂ) • strat.F j 0 := by
        rw [smul_add]
      _ = (1 / 2 + 1 / 2 : ℂ) • strat.F j 0 := by
        rw [add_smul]
      _ = strat.F j 0 := by
        norm_num
  · simp only [← hsum]
    symm
    calc
      (1 / 2 : ℂ) • (strat.F j 0 + strat.F j 1 + (-1 : ℂ) • (strat.F j 0 - strat.F j 1))
      _ = (1 / 2 : ℂ) • (strat.F j 1 + strat.F j 1) := by
        congr 1; simp only [neg_smul, one_smul]; abel
      _ = (1 / 2 : ℂ) • strat.F j 1 + (1 / 2 : ℂ) • strat.F j 1 := by
        rw [smul_add]
      _ = (1 / 2 + 1 / 2 : ℂ) • strat.F j 1 := by
        rw [add_smul]
      _ = strat.F j 1 := by
        norm_num

end WithStrategy

end MIPRE.LCS

end

/- MIPRE.LCS.Strategy.ObservableStrategy -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/





section

/-!
# Observable-based Strategy for LCS Games

This module defines the data structure for a strategy in a Linear Constraint System (LCS)
game using the observable formalism. In this formalism, players choose observables
(self-adjoint involutive operators) instead of projectors.

## Key Definitions
- `ObservableStrategy`: The data representing an observable strategy, including:
  - `aliceObs`, `bobObs`: The observables for Alice and Bob.
  - `sameEquation_comm`: The local commutativity of Alice's observables within an equation.
  - `alice_bob_commute`: The global commutativity between Alice's and Bob's observables.
-/

namespace MIPRE.LCS



/-- An observable-based strategy for the LCS layout `G`: Alice and Bob each assign a
binary observable to every variable, Alice's observables commute within each equation,
and every observable of Alice commutes with every observable of Bob. -/
structure ObservableStrategy
  (R : Type*) [Ring R] [StarRing R]
  (G : Layout) where
  /-- Alice's observable for each variable. -/
  aliceObs : Fin G.s → R
  /-- Bob's observable for each variable. -/
  bobObs : Fin G.s → R
  /-- Alice's operators are observables. -/
  alice_isObservable : ∀ j, IsObservable (aliceObs j)
  /-- Bob's operators are observables. -/
  bob_isObservable : ∀ j, IsObservable (bobObs j)
  /-- Alice's observables commute within each equation. -/
  sameEquation_comm :
    ∀ i, Pairwise (fun j k : G.V i ↦ Commute (aliceObs j.1) (aliceObs k.1))
  /-- Every observable of Alice commutes with every observable of Bob. -/
  alice_bob_commute :
    ∀ j k, Commute (aliceObs j) (bobObs k)

open Matrix
open scoped Kronecker

/-- Alice's side of the bipartite lift, `M ↦ M ⊗ 1`. -/
def bipartiteAliceLift {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  M ⊗ₖ (1 : Matrix n n ℂ)

/-- Bob's side of the bipartite lift, `M ↦ 1 ⊗ M`. -/
def bipartiteBobLift {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  (1 : Matrix n n ℂ) ⊗ₖ M

lemma isObservable_bipartiteAliceLift {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (h : IsObservable M) : IsObservable (bipartiteAliceLift M) where
  involutive := by
    change (M ⊗ₖ (1 : Matrix n n ℂ)) * (M ⊗ₖ (1 : Matrix n n ℂ)) = 1
    rw [← mul_kronecker_mul, h.involutive, mul_one, one_kronecker_one]
  self_adjoint := by
    change (M ⊗ₖ (1 : Matrix n n ℂ))ᴴ = M ⊗ₖ 1
    have h1 : (1 : Matrix n n ℂ)ᴴ = 1 := by exact Matrix.conjTranspose_one
    have hM_ct : Mᴴ = M := by simpa [star_eq_conjTranspose] using h.self_adjoint
    rw [conjTranspose_kronecker, hM_ct, h1]

lemma isObservable_bipartiteBobLift {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (h : IsObservable M) : IsObservable (bipartiteBobLift M) where
  involutive := by
    change ((1 : Matrix n n ℂ) ⊗ₖ M) * ((1 : Matrix n n ℂ) ⊗ₖ M) = 1
    rw [← mul_kronecker_mul, h.involutive, mul_one, one_kronecker_one]
  self_adjoint := by
    change ((1 : Matrix n n ℂ) ⊗ₖ M)ᴴ = 1 ⊗ₖ M
    have h1 : (1 : Matrix n n ℂ)ᴴ = 1 := by exact Matrix.conjTranspose_one
    have hM_ct : Mᴴ = M := by simpa [star_eq_conjTranspose] using h.self_adjoint
    rw [conjTranspose_kronecker, hM_ct, h1]

lemma bipartiteAliceLift_commute_bipartiteBobLift {n : Type*} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) : Commute (bipartiteAliceLift M) (bipartiteBobLift N) := by
  change
    (M ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ N) =
      ((1 : Matrix n n ℂ) ⊗ₖ N) * (M ⊗ₖ (1 : Matrix n n ℂ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

lemma bipartiteAliceLift_commute {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (h : Commute M N) :
    Commute (bipartiteAliceLift M) (bipartiteAliceLift N) := by
  change
    (M ⊗ₖ (1 : Matrix n n ℂ)) * (N ⊗ₖ (1 : Matrix n n ℂ)) =
      (N ⊗ₖ (1 : Matrix n n ℂ)) * (M ⊗ₖ (1 : Matrix n n ℂ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h]

/-- A bipartite observable strategy: a single grid of observables on `ℂ^n`, commuting
within each equation, which both players use through the Kronecker lifts `M ⊗ 1` and
`1 ⊗ M` (see `toObservableStrategy`). -/
structure BipartiteObservableStrategy
    (n : Type*) [Fintype n] [DecidableEq n]
    (G : Layout) where
  /-- The grid of observables, one per variable. -/
  obs : Fin G.s → Matrix n n ℂ
  /-- Each grid entry is an observable. -/
  isObservable : ∀ j, IsObservable (obs j)
  /-- Grid observables commute within each equation. -/
  sameEquation_comm :
    ∀ i, Pairwise (fun j k : G.V i ↦ Commute (obs j.1) (obs k.1))

namespace BipartiteObservableStrategy

/-- The observable strategy on `ℂ^n ⊗ ℂ^n` induced by a bipartite strategy: Alice plays
`M ⊗ 1` and Bob plays `1 ⊗ M`. -/
noncomputable def toObservableStrategy
    {n : Type*} [Fintype n] [DecidableEq n] {G : Layout}
    (strat : BipartiteObservableStrategy n G) :
    ObservableStrategy (Matrix (n × n) (n × n) ℂ) G where
  aliceObs := fun j ↦ bipartiteAliceLift (strat.obs j)
  bobObs := fun j ↦ bipartiteBobLift (strat.obs j)
  alice_isObservable := fun j ↦ isObservable_bipartiteAliceLift (strat.isObservable j)
  bob_isObservable := fun j ↦ isObservable_bipartiteBobLift (strat.isObservable j)
  sameEquation_comm := fun i ↦ by
    intro a b hab
    exact bipartiteAliceLift_commute (strat.sameEquation_comm i hab)
  alice_bob_commute := fun j k ↦
    bipartiteAliceLift_commute_bipartiteBobLift (strat.obs j) (strat.obs k)

@[simp] lemma toObservableStrategy_aliceObs
    {n : Type*} [Fintype n] [DecidableEq n] {G : Layout}
    (strat : BipartiteObservableStrategy n G) (j : Fin G.s) :
    strat.toObservableStrategy.aliceObs j = bipartiteAliceLift (strat.obs j) :=
  rfl

@[simp] lemma toObservableStrategy_bobObs
    {n : Type*} [Fintype n] [DecidableEq n] {G : Layout}
    (strat : BipartiteObservableStrategy n G) (j : Fin G.s) :
    strat.toObservableStrategy.bobObs j = bipartiteBobLift (strat.obs j) :=
  rfl

end BipartiteObservableStrategy

end MIPRE.LCS

end


