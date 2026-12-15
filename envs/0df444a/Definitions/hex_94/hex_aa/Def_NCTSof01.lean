-- Prove2me | Definitions.hex_94.hex_aa.Def_NCTSof01
-- name    : NCTSof01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:51:49.715717+00:00
-- url     : https://prove2.me/theorems/94aa2043-2d32-5cce-b7c2-57087ae88013
-- title:
--   Tailored games and the associated subgroup test
-- statement:
--   A two-player game has finite questions, answers, a probability law on question pairs and a predicate. The tailored description specifies additional linear constraints. Its associated test checks words in a free group against stabilizers of finite actions. This fixes the two objects in the reduction from games to subgroup tests.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Games.lean
--   Companion modules in the same revision include MIPRE.Tactics, MIPRE.HaltingGameValue, MIPRE.TailoredGameValue, MIPRE.Tailored.Sofic.Assoc.

import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Peel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.PartrecCode
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.hex_be.hex_df.Def_NCSubgroupTest

/- MIPRE.Tactics -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/























/-!
# The tactic bundle

Mathlib is a library of Lean modules, and a module re-exports only what it imports with
`public import`; Mathlib imports the tactic modules it uses in proofs privately wherever it
can. A non-module file saw every tactic in its transitive closure; a module of this
repository sees a tactic only along a public path, and `norm_num` reached
`Foundations/Halting/Descriptions.lean` along none (2026-09-28, the module-system PR of
`planning/palomar.md`). So every module that imports part of Mathlib, rather than the
`Mathlib` umbrella, also imports this bundle, which re-exports the common tactics and the
heavy ones the library uses; `scripts/modularize.py` inserts the line and `--check` (CI)
reports a file without it.
-/

/- MIPRE.HaltingGameValue -/
/-
# A self-contained statement of Theorem 12.2 of "MIP* = RE"

This file states the main result of the paper "MIP* = RE" (Ji, Natarajan,
Vidick, Wright, Yuen, arXiv:2001.04383), Theorem 12.2: there is a computable
map from Turing machines to nonlocal games that sends halting machines to
games of value 1 and non-halting machines to games of value at most 1/2.

All definitions are given from scratch on top of Mathlib only:

* `POVM`: positive operator-valued measures on a finite-dimensional space,
  represented as self-adjoint complex matrices that are nonnegative in the
  Loewner order. The definition matches the QuantumLib (Lean-QuantumInfo)
  `POVM`, with `selfAdjoint (Matrix d d ℂ)` spelled out for its definitionally
  equal `HermitianMat d ℂ`.
* `SynchronousGame`: two-player one-round synchronous games, where the two
  question sets and answer sets are identical and unequal answers lose on
  equal questions.
* `SyncStrategy`: synchronous strategies, i.e. a single question-indexed
  projective measurement family measured against the dimension-normalized
  trace (tracial) state `τ(M) = Tr(M)/d`.
* `gameValue`: the synchronous value of a game, the supremum of strategy
  values over all synchronous strategies.
* `GameData` / `GameData.toGame`: a codable (first-order) description of a
  game and its interpretation as a `SynchronousGame`, so that computability of
  the reduction can be expressed.

The model of computation is Mathlib's `Nat.Partrec.Code` (Gödel-numbered
partial recursive functions, equivalent to Turing machines); "the machine
halts on the empty input" is `(c.eval 0).Dom`, and computability of the
reduction is Mathlib's `Computable`.
-/





section

namespace HaltingGameValue

/- The Loewner order on matrices (`0 ≤ A ↔ A.PosSemidef`) is scoped. -/
open scoped MatrixOrder

/-! ## POVMs -/

/-- A POVM is a (finite) collection of PSD matrices on the same Hilbert space
that sum to the identity. Here `X` indexes the matrices, and `d` is the space
dimension.

This is the QuantumLib (Lean-QuantumInfo) definition of `POVM`, with
`selfAdjoint (Matrix d d ℂ)` spelled out for its definitionally equal
`HermitianMat d ℂ`; `0 ≤ mats x` is the Loewner order, i.e. positive
semidefiniteness. -/
structure POVM (X : Type*) (d : Type*) [Fintype X] [Fintype d] [DecidableEq d] where
  mats : X → selfAdjoint (Matrix d d ℂ)
  nonneg : ∀ x, 0 ≤ mats x
  normalized : ∑ x, mats x = 1

/-! ## Synchronous games -/

/-- A synchronous game: both players receive questions from the same alphabet
and answer from the same alphabet; on equal questions, unequal answers always
lose. -/
structure SynchronousGame (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A] where
  μ : X → X → ℝ
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  μ_sum_one : ∑ x, ∑ y, μ x y = 1
  D : X → X → A → A → Bool
  synchronous : ∀ x a b, a ≠ b → D x x a b = false

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-! ## Synchronous strategies -/

/-- A synchronous strategy for a synchronous game: a finite-dimensional
strategy with a single question-indexed projective measurement family. The
operators act on `ℂ^d` (`d > 0`); each measurement operator is idempotent,
hence (being positive semidefinite) an orthogonal projection. Measurements for
different questions need not commute. There is no state vector: outcome
probabilities are computed with the dimension-normalized trace
`τ(M) = Tr(M)/d` (see `strategyValue`). -/
structure SyncStrategy (G : SynchronousGame X A) where
  d : ℕ
  d_pos : 0 < d
  povm : X → POVM A (Fin d)
  projective : ∀ x a,
    ((povm x).mats a).val * ((povm x).mats a).val = ((povm x).mats a).val

/-! ## Game value -/

/-- The winning probability of a synchronous strategy: the players answer
questions `(x, y)` with `(a, b)` with probability `Tr(M^x_a M^y_b)/d`.
For positive semidefinite matrices this trace is a nonnegative real; we
take the real part so that the definition typechecks with no proof
obligations. -/
noncomputable def strategyValue (G : SynchronousGame X A) (S : SyncStrategy G) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μ x y * (if G.D x y a b then 1 else 0) *
      ((((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ))

/-- The synchronous value of a synchronous game: the supremum of winning
probabilities over all synchronous strategies. -/
noncomputable def gameValue (G : SynchronousGame X A) : ℝ :=
  ⨆ S : SyncStrategy G, strategyValue G S

/-! ## Codable game descriptions -/

/-- A first-order description of a synchronous game, suitable for computability
statements. The question alphabet is `Fin (nX + 1)` and the answer alphabet is
`Fin (nA + 1)`. The question
distribution is given by a finite list `w` of unnormalized natural-number
weights `(x, y, weight)`, and the decision predicate by the list `acc` of
accepted tuples `(x, y, a, b)`. -/
structure GameData where
  nX : ℕ
  nA : ℕ
  w : List (ℕ × ℕ × ℕ)
  acc : List (ℕ × ℕ × ℕ × ℕ)

namespace GameData

/-- `GameData` is just a tuple of naturals and lists. -/
def equivTuple : GameData ≃ ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) where
  toFun g := (g.nX, g.nA, g.w, g.acc)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

instance : Primcodable GameData := Primcodable.ofEquiv _ equivTuple

/-- Total weight assigned by the list `w` to the question pair `(x, y)`. -/
def questionWeight (g : GameData) (x y : ℕ) : ℕ :=
  ((g.w.filter fun t => decide (t.1 = x ∧ t.2.1 = y)).map fun t => t.2.2).sum

/-- Total weight assigned by the list `w` to valid question pairs. -/
def totalWeight (g : GameData) : ℕ :=
  ∑ x : Fin (g.nX + 1), ∑ y : Fin (g.nX + 1), g.questionWeight x.val y.val

/-- Interpret a `GameData` as a `SynchronousGame`: normalize the question
weights (falling back to a point mass on `(0, 0)` when the total weight is
zero, so that the interpretation is total), and accept exactly the answer
tuples listed in `acc`, except that unequal answers on equal questions always
lose. -/
noncomputable def toGame (g : GameData) :
    SynchronousGame (Fin (g.nX + 1)) (Fin (g.nA + 1)) where
  μ x y :=
    if g.totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0)
    else (g.questionWeight x.val y.val : ℝ) / (g.totalWeight : ℝ)
  μ_nonneg x y := by
    split_ifs
    · norm_num
    · norm_num
    · positivity
  μ_sum_one := by
    by_cases h : g.totalWeight = 0
    · simp only [if_pos h]
      rw [Finset.sum_eq_single (0 : Fin (g.nX + 1))]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [if_neg h]
      have hT : (g.totalWeight : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      have hsum : ∑ x : Fin (g.nX + 1), ∑ y : Fin (g.nX + 1),
          (g.questionWeight x.val y.val : ℝ) = (g.totalWeight : ℝ) := by
        unfold totalWeight
        push_cast
        rfl
      simp_rw [← Finset.sum_div]
      rw [hsum, div_self hT]
  D x y a b := if x = y ∧ a ≠ b then false else decide ((x.val, y.val, a.val, b.val) ∈ g.acc)
  synchronous x a b hne := by
    simp [hne]

end GameData

/-! ## The halting problem and Theorem 12.2 -/

/-- The program `c` halts on the empty input. (`Nat.Partrec.Code` is
Mathlib's Gödel numbering of partial recursive functions, an equivalent
model of computation to Turing machines; the empty input is encoded by
`0`.) -/
def HaltsOnEmptyInput (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom

/-- **Theorem 12.2 of "MIP* = RE"** (arXiv:2001.04383), stated with respect
to the synchronous game value and with "polynomial-time" relaxed to
"computable": there is a computable map from Turing machines to nonlocal
games such that

1. (completeness) if the machine halts on the empty input then the game has
   synchronous value `1`, and
2. (soundness) if the machine does not halt on the empty input then the
   synchronous value of the game is at most `1/2`.

This is the statement. Its proof, `HaltingGameValue.halting_reduces_to_gameValue` in
`MIPRE/MainTheorem.lean`, needs the whole formalization, so it cannot live in this file, which
imports Mathlib only; that file proves exactly this proposition. -/
def HaltingReducesToGameValue : Prop :=
  ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
    ∀ c : Nat.Partrec.Code,
      (HaltsOnEmptyInput c → gameValue (g c).toGame = 1) ∧
      (¬HaltsOnEmptyInput c → gameValue (g c).toGame ≤ 1 / 2)

end HaltingGameValue

end

/- MIPRE.TailoredGameValue -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# A self-contained statement of `TMIP* = RE` (Bowen–Chapman–Vidick, paper II)

This file states the main theorem of L. Bowen, M. Chapman and T. Vidick, *The Aldous–Lyons
Conjecture II: Undecidability* (arXiv:2501.00173), Theorem `thm:tailored_MIP*=RE`: there is a
computable map from Turing machines to *tailored* non-local games that sends halting machines
to games with a perfect *Z-aligned permutation strategy commuting along edges* (ZPC) and
non-halting machines to games of value at most `1/2`. Together with paper I (*Subgroup Tests*,
arXiv:2408.00110) this refutes the Aldous–Lyons conjecture. The plan for proving it is
`planning/aldous-lyons-track.md`.

Like `MIPRE.HaltingGameValue`, whose games, strategies and value it reuses, the file depends on
Mathlib only. Its definitions, with the paper's (line numbers of the arXiv LaTeX source):

* `TailoredGameData` (paper: tailored games, II:1243): a first-order description of a game with
  vertices `Fin (nV + 1)`, at each vertex `x` a set `S_x` of `ℓ^R(x)` *readable* and `ℓ^L(x)`
  *linear* formal variables, edge weights, and *controlled linear constraints*: for an edge
  `xy` and a value `γ^R` of the readable variables, a list `L_xy(γ^R)` of vectors `c` over
  `S_x ⊔ S_y ⊔ {J}`.
* `TailoredGameData.toGame`: its interpretation as a `HaltingGameValue.SynchronousGame`. The
  answers are bit vectors of the maximal length `Λ`; an answer at `x` must vanish beyond
  `ℓ(x) = ℓ^R(x) + ℓ^L(x)`, and the answer pair `(a, b)` at `xy` is accepted by the paper's
  *canonical decider* (II:1757–1787): every `c ∈ L_xy(a^R b^R)` satisfies `⟨c, a b 1⟩ = 0`,
  where `J` is the affine coordinate, set to `1`. The empty list accepts and the list `[J]`
  rejects.
* `PermStrategy`, `HasPerfectZPC` (paper: II:1043–1057, II:1279–1283): a strategy whose
  observables are signed permutation matrices — one per formal variable, involutions,
  commuting at each vertex — with diagonal observables for the readable variables
  (*Z-aligned*), commuting across every edge of positive weight (*commuting along edges*); its
  measurements are the Fourier transforms `P^x_a = ∏_i (1 + (-1)^{a_i} U(x, i)) / 2`, and it
  is *perfect* when its value is `1`.
* `TailoredHaltingReduction`: the statement.

Two conventions differ from the paper's text and are equivalent to it:

* **Loops.** At a loop `xx` the paper's decision reads one answer, over `S_x`. Here, as in the
  paper's tailored normal form verifiers, whose canonical decider is always given two answers,
  it reads the pair `(a, a)` — unequal answers at a loop lose, which is what makes the game
  synchronous — so a constraint over `S_x ⊔ S_x ⊔ {J}` evaluated at `(a, a)`; a one-copy
  constraint `(c, c_J)` is the two-copy constraint `(c, 0, c_J)`, and a two-copy constraint
  `(c₁, c₂, c_J)` acts as the one-copy constraint `(c₁ + c₂, c_J)`.
* **One answer alphabet.** The paper's answers at `x` are `F₂^{S_x}`; here they are the bit
  vectors of length `Λ = max_x ℓ(x)` that vanish beyond `ℓ(x)`, and the generators beyond
  `ℓ(x)` of a permutation strategy act as the identity. A strategy for the paper's game and
  one for this game determine each other by padding with zeros and truncating, with the same
  value; a ZPC strategy and its padding by identities likewise.

Clause (3) of the paper's theorem reads `val*(G_M) < 1/2`; its proof (II:2046–2065) shows that
every finite-dimensional strategy has value `< 1/2`, which bounds the supremum by `1/2` only,
and paper I uses the theorem with `≤ 1/2` (I:2140). The statement below has `≤ 1/2`.
-/

namespace TailoredGameValue

open HaltingGameValue

/-! ## Descriptions of tailored games -/

/-- A first-order description of a tailored game (II:1243). The vertices are `Fin (nV + 1)`;
vertex `x` has `lenR.getD x 0` readable and `lenL.getD x 0` linear formal variables; the
question distribution is given, as in `HaltingGameValue.GameData`, by a list `w` of
unnormalized weights `(x, y, weight)`; and the controlled linear constraints by the list
`cons` of entries `(x, y, γ^R, c)`, read as "`c ∈ L_xy(γ^R)`". Here `γ^R` is the readable part
of the answer pair (the readable bits of the answer at `x`, then those at `y`) and `c` is a
vector over `S_x ⊔ S_y ⊔ {J}` (the coefficients on the variables at `x`, readable then linear,
then those at `y`, then the coefficient of `J`). -/
structure TailoredGameData where
  nV : ℕ
  lenR : List ℕ
  lenL : List ℕ
  w : List (ℕ × ℕ × ℕ)
  cons : List (ℕ × ℕ × List Bool × List Bool)

namespace TailoredGameData

/-- `TailoredGameData` is a tuple of naturals and lists. -/
def equivTuple : TailoredGameData ≃
    ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × List Bool × List Bool) where
  toFun g := (g.nV, g.lenR, g.lenL, g.w, g.cons)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

instance : Primcodable TailoredGameData := Primcodable.ofEquiv _ equivTuple

variable (g : TailoredGameData)

/-- The number `ℓ^R(x)` of readable variables at `x`. -/
def lenRAt (x : ℕ) : ℕ := g.lenR.getD x 0

/-- The number `ℓ^L(x)` of linear variables at `x`. -/
def lenLAt (x : ℕ) : ℕ := g.lenL.getD x 0

/-- The number `ℓ(x) = ℓ^R(x) + ℓ^L(x)` of variables at `x`. -/
def lenAt (x : ℕ) : ℕ := g.lenRAt x + g.lenLAt x

/-- The answer length `Λ = max_x ℓ(x)`. -/
def ansLen : ℕ := Finset.univ.sup fun x : Fin (g.nV + 1) => g.lenAt x.val

/-- Bit `i` of a bit vector, `false` beyond its length. -/
def bit {n : ℕ} (a : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then a ⟨i, h⟩ else false

/-- An answer at `x` is well formatted when it vanishes beyond `ℓ(x)`. -/
def WellFormatted (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) : Prop :=
  ∀ i : Fin g.ansLen, g.lenAt x.val ≤ i.val → a i = false

/-- The readable part `a^R` of an answer at `x`: its first `ℓ^R(x)` bits. -/
def readable (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) : List Bool :=
  (List.range (g.lenRAt x.val)).map (bit a)

/-- The full answer at `x`: its first `ℓ(x)` bits, readable then linear. -/
def full (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) : List Bool :=
  (List.range (g.lenAt x.val)).map (bit a)

/-- A vector `v` satisfies the linear constraint `c` when they have the same length and
`⟨c, v⟩ = 0` over `F₂`. A constraint of the wrong length is never satisfied, as the paper's
canonical decider rejects malformed constraints. -/
def Satisfies (c v : List Bool) : Prop :=
  c.length = v.length ∧ Even ((List.zipWith (· && ·) c v).count true)

instance (c v : List Bool) : Decidable (Satisfies c v) := by
  unfold Satisfies; infer_instance

/-- The canonical decider (II:1757–1787) at the question pair `(x, y)`: unequal answers at a
loop lose; both answers are well formatted; and every constraint `c ∈ L_xy(a^R b^R)` is
satisfied by `a b 1`, the two full answers followed by the coordinate `J = 1`. -/
def Accepts (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool) : Prop :=
  (x = y → a = b) ∧ g.WellFormatted x a ∧ g.WellFormatted y b ∧
    ∀ e ∈ g.cons, e.1 = x.val → e.2.1 = y.val → e.2.2.1 = g.readable x a ++ g.readable y b →
      Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true])

instance (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool) : Decidable (g.Accepts x y a b) := by
  unfold Accepts WellFormatted; infer_instance

/-- The question distribution: the weights `w` normalized as in `HaltingGameValue.GameData`. -/
noncomputable def weights : GameData := ⟨g.nV, 0, g.w, []⟩

/-- Interpret a `TailoredGameData` as a `SynchronousGame`: questions are vertices, answers are
bit vectors of length `Λ`, the distribution is that of the weights, and acceptance is the
canonical decider's. -/
noncomputable def toGame : SynchronousGame (Fin (g.nV + 1)) (Fin g.ansLen → Bool) where
  μ := g.weights.toGame.μ
  μ_nonneg := g.weights.toGame.μ_nonneg
  μ_sum_one := g.weights.toGame.μ_sum_one
  D x y a b := decide (g.Accepts x y a b)
  synchronous x a b hne := by
    simp [Accepts, hne]

end TailoredGameData

/-! ## Z-aligned permutation strategies commuting along edges -/

/-- The signed permutation matrix `e_j ↦ (-1)^{s j} e_{σ j}` (II:1043–1053): the action of the
signed permutation `(σ, s)` of `Ω_± = {±} × Fin m` on the anti-symmetric functions, in their
standard basis. -/
def signedPermMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if σ j = i then (if s j then -1 else 1) else 0

variable (g : TailoredGameData)

/-- A permutation strategy for a tailored game (II:1056, II:1115): on `ℂ^m`, one observable
`U x i` for each variable `i` at each vertex `x`, a signed permutation matrix and an
involution, the observables at a vertex commuting; the variables beyond `ℓ(x)` act as the
identity (§ "One answer alphabet" of the module docstring). It is *Z-aligned* when the
observables of the readable variables are diagonal and *commutes along edges* when the
observables at the two ends of every edge of positive weight commute (II:1279–1283). -/
structure PermStrategy where
  /-- The dimension. -/
  m : ℕ
  m_pos : 0 < m
  /-- The observables. -/
  U : Fin (g.nV + 1) → Fin g.ansLen → Matrix (Fin m) (Fin m) ℂ
  signedPerm : ∀ x i, ∃ σ s, U x i = signedPermMatrix σ s
  invol : ∀ x i, U x i * U x i = 1
  comm : ∀ x i j, U x i * U x j = U x j * U x i
  pad : ∀ x (i : Fin g.ansLen), g.lenAt x.val ≤ i.val → U x i = 1
  zAligned : ∀ x (i : Fin g.ansLen), i.val < g.lenRAt x.val → (U x i).IsDiag
  commEdges : ∀ x y, 0 < g.toGame.μ x y → ∀ i j, U x i * U y j = U y j * U x i

namespace PermStrategy

variable {g} (S : PermStrategy g)

/-- The measurement at `x`, the Fourier transform of the observables (II:974):
`P^x_a = ∏_i (1 + (-1)^{a_i} U(x, i)) / 2`. -/
noncomputable def proj (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    Matrix (Fin S.m) (Fin S.m) ℂ :=
  ((List.finRange g.ansLen).map fun i =>
    (1 / 2 : ℂ) • (1 + (if a i then (-1 : ℂ) else 1) • S.U x i)).prod

/-- The value of a permutation strategy, defined as `HaltingGameValue.strategyValue` defines
the value of a synchronous strategy: the players answer `(x, y)` with `(a, b)` with probability
`Tr(P^x_a P^y_b) / m`. -/
noncomputable def value : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    g.toGame.μ x y * (if g.toGame.D x y a b then 1 else 0) *
      ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ))

end PermStrategy

/-- The game has a perfect Z-aligned permutation strategy commuting along edges (II:1279). -/
def TailoredGameData.HasPerfectZPC : Prop := ∃ S : PermStrategy g, S.value = 1

/-! ## The halting problem and `TMIP* = RE` -/

/-- **`TMIP* = RE`**, Theorem `thm:tailored_MIP*=RE` of Bowen–Chapman–Vidick, paper II
(arXiv:2501.00173, II:1505), with "polynomial-time" relaxed to "computable" and `< 1/2` read as
`≤ 1/2` (module docstring): there is a computable map from Turing machines to tailored games
such that

1. (completeness) if the machine halts on the empty input then the game has a perfect
   Z-aligned permutation strategy commuting along edges, and
2. (soundness) if it does not then the synchronous value of the game is at most `1/2`.

This is the statement; nothing in this file proves it. -/
def TailoredHaltingReduction : Prop :=
  ∃ g : Nat.Partrec.Code → TailoredGameData, Computable g ∧
    ∀ c : Nat.Partrec.Code,
      (HaltsOnEmptyInput c → (g c).HasPerfectZPC) ∧
      (¬HaltsOnEmptyInput c → gameValue (g c).toGame ≤ 1 / 2)

end TailoredGameValue

end

/- MIPRE.Tailored.Sofic.Assoc -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The subgroup test associated with a tailored game

Paper I, Definition I:2086, for the tailored games of `MIPRE/TailoredGameValue.lean`. The test
`assocTest g` has the generators `J` (index `0`) and one generator `X(x, i)` for each vertex `x`
and each `i < Λ` (index `1 + x Λ + i`, `Λ = g.ansLen`); those with `i ≥ ℓ(x)` appear in no word.
It has one challenge per question pair `(x, y)`, weighted by the pair's weight in `g` (with the
game's convention when every weight vanishes: a single challenge at `(0, 0)`). The words `K` of
the challenge at `(x, y)` are, in order:

* the *fixed* words (`fixedLits`): `J` (required out of `H`), then `J²`, `[J, X]` for every
  variable `X` at `x` and at `y`, `X²` for the same, and `[X, X']` for the pairs of variables at
  `x` and at `y` (all required in `H`) — Checks 1 and 2;
* the *readable* words (`readWords`): for each readable variable at `x`, then at `y`, the pair
  `X`, `J X` — Check 3;
* the *constraint* words (`consWords`): the distinct words of the entries of `g.cons` at
  `(x, y)`, the word of a constraint `c` being `J^{c_J} ∏ X(x, i)^{c_i} ∏ X(y, i)^{c_{ℓ(x) + i}}`,
  or `J` when `c` has the wrong length (the game rejects it, and `J ∈ H` contradicts Check 1) —
  Check 4.

The decision is one clause per value `r` of the readable variables: the fixed literals, the
readable word of `r` at each readable variable (`X` when its bit is `0`, `J X` when `1`), and
the constraint words of the entries whose readable part is `r`. Exactly the subgroups the paper's
decision `D̃_{xy}` accepts satisfy some clause.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

/-! ## Words -/

/-- The inverse of a word. -/
def invW (w : Word) : Word := (w.map fun l => (l.1, !l.2)).reverse

/-- The commutator `[u, v] = u v u⁻¹ v⁻¹`. -/
def commW (u v : Word) : Word := u ++ v ++ invW u ++ invW v

/-- The one-letter word of a generator. -/
def genW (k : ℕ) : Word := [(k, false)]

/-- All bit lists of length `n`. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun r => [false :: r, true :: r]

variable (g : TailoredGameData)

/-- The generator of `J`. -/
def genJ : ℕ := 0

/-- The question weights of `g`, as a `GameData` (`g.weights`, computably). -/
def wts : HaltingGameValue.GameData := ⟨g.nV, 0, g.w, []⟩

theorem wts_eq : wts g = g.weights := rfl

/-- The generator `X(x, i)`. -/
def genX (x i : ℕ) : ℕ := 1 + x * g.ansLen + i

/-- The number of generators. -/
def nGen : ℕ := 1 + (g.nV + 1) * g.ansLen

/-- The word `J`. -/
def wJ : Word := genW genJ

/-- The word `X(x, i)`. -/
def wX (x i : ℕ) : Word := genW (genX g x i)

/-- The variables at `x`: `X(x, i)` for `i < ℓ(x)`. -/
def varsAt (x : ℕ) : List Word := (List.range (g.lenAt x)).map (wX g x)

/-! ## The words of a challenge -/

/-- The fixed words, Checks 1 and 2, with the membership each must have. -/
def fixedLits (x y : ℕ) : List (Word × Bool) :=
  let V := varsAt g x ++ varsAt g y
  [(wJ, false), (wJ ++ wJ, true)] ++ V.map (fun X => (commW wJ X, true)) ++
    V.map (fun X => (X ++ X, true)) ++
    (varsAt g x).flatMap (fun X => (varsAt g x).map fun X' => (commW X X', true)) ++
    (varsAt g y).flatMap (fun Y => (varsAt g y).map fun Y' => (commW Y Y', true))

/-- The readable variables at `x`, then at `y`. -/
def readVars (x y : ℕ) : List Word :=
  (List.range (g.lenRAt x)).map (wX g x) ++ (List.range (g.lenRAt y)).map (wX g y)

/-- The readable words: `X` then `J X` for each readable variable. -/
def readWords (x y : ℕ) : List Word := (readVars g x y).flatMap fun X => [X, wJ ++ X]

/-- The entries of `g.cons` at `(x, y)`. -/
def consAt (x y : ℕ) : List (ℕ × ℕ × List Bool × List Bool) :=
  g.cons.filter fun e => decide (e.1 = x ∧ e.2.1 = y)

/-- The word of a constraint `c` at `(x, y)`: `J^{c_J} ∏ X(x, i)^{c_i} ∏ X(y, i)^{c_{ℓ(x)+i}}`,
or `J` when `c` has the wrong length. -/
def consWord (x y : ℕ) (c : List Bool) : Word :=
  if c.length = g.lenAt x + g.lenAt y + 1 then
    (if c.getD (g.lenAt x + g.lenAt y) false then wJ else []) ++
      ((List.range (g.lenAt x)).filter (fun i => c.getD i false)).flatMap (wX g x) ++
      ((List.range (g.lenAt y)).filter (fun i => c.getD (g.lenAt x + i) false)).flatMap (wX g y)
  else wJ

/-- The constraint words at `(x, y)`: the distinct words of its entries. Distinct constraints of
the right length give at most `2^{ℓ(x) + ℓ(y) + 1}` words, which bounds the significance
(Proposition I:2283) however often `g.cons` repeats an entry. -/
def consWords (x y : ℕ) : List Word :=
  ((consAt g x y).map fun e => consWord g x y e.2.2.2).dedup

/-- The words `K` of the challenge at `(x, y)`. -/
def words (x y : ℕ) : List Word :=
  (fixedLits g x y).map Prod.fst ++ readWords g x y ++ consWords g x y

/-! ## The clauses -/

/-- The clause of the readable value `r`: the fixed literals, the readable words of `r`, and the
constraint words of the entries whose readable part is `r`. -/
def clause (x y : ℕ) (r : List Bool) : List (ℕ × Bool) :=
  let F := (fixedLits g x y).length
  let R := (readWords g x y).length
  ((fixedLits g x y).zipIdx.map fun p => (p.2, p.1.2)) ++
    ((List.range (readVars g x y).length).map fun t =>
      (F + 2 * t + (if r.getD t false then 1 else 0), true)) ++
    (((consAt g x y).filter fun e => decide (e.2.2.1 = r)).map fun e =>
      (F + R + (consWords g x y).idxOf (consWord g x y e.2.2.2), true))

/-- The clauses at `(x, y)`, one per readable value. -/
def clauses (x y : ℕ) : List (List (ℕ × Bool)) :=
  (allBits (g.lenRAt x + g.lenRAt y)).map (clause g x y)

/-! ## The test -/

/-- The challenge at `(x, y)`, with weight `w`. -/
def challenge (w x y : ℕ) : ℕ × List Word × List (List (ℕ × Bool)) :=
  (w, words g x y, clauses g x y)

/-- **The synchronous subgroup test associated with a tailored game** (Definition I:2086). -/
def assocTest : SubgroupTestData where
  nGen := nGen g
  challenges :=
    if (wts g).totalWeight = 0 then [challenge g 1 0 0]
    else (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
      challenge g ((wts g).questionWeight x y) x y

/-! ## Actions passing Checks 1–3 -/

/-- The permutation of the generator `k` under a finite action. -/
def genPerm {n : ℕ} (σ : FiniteAction n) (k : ℕ) : Equiv.Perm (Fin σ.N) := σ.letterPerm (k, false)

/-- **An action passing Checks 1–3 of the associated test at every point and every question
pair** (Proposition I:2279, the strategies it applies to): `J` is a fixed-point-free involution
commuting with every variable `X(x, i)`, `i < ℓ(x)`; these are involutions, commuting at each
vertex; and each readable variable acts at every point as the identity or as `J` (Z-alignment,
Definition I:2026). -/
structure Checks (σ : FiniteAction (nGen g)) : Prop where
  J_invol : ∀ p, genPerm σ genJ (genPerm σ genJ p) = p
  J_free : ∀ p, genPerm σ genJ p ≠ p
  J_comm : ∀ x i, x < g.nV + 1 → i < g.lenAt x →
    genPerm σ genJ * genPerm σ (genX g x i) = genPerm σ (genX g x i) * genPerm σ genJ
  X_invol : ∀ x i, x < g.nV + 1 → i < g.lenAt x → ∀ p,
    genPerm σ (genX g x i) (genPerm σ (genX g x i) p) = p
  X_comm : ∀ x i i', x < g.nV + 1 → i < g.lenAt x → i' < g.lenAt x →
    genPerm σ (genX g x i) * genPerm σ (genX g x i') =
      genPerm σ (genX g x i') * genPerm σ (genX g x i)
  readable : ∀ x i, x < g.nV + 1 → i < g.lenRAt x → ∀ p,
    genPerm σ (genX g x i) p = p ∨ genPerm σ (genX g x i) p = genPerm σ genJ p

end MIPRE.Tailored.Sofic

end

/- MIPRE.Foundations.Games -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Games, strategies, and values

This file contains the definitions of blueprint Section 2.1 ("Games, strategies, and
values") of the MIP* = RE formalization project: two-player one-round nonlocal games, the
three classes of strategies (tensor-product, synchronous, and commuting), the associated
values, and the entanglement requirement.

The three strategy classes are built on a common skeleton, which this file factors out:
a question-indexed family of projective measurements in a complex star algebra
(`MIPRE.ProjectiveMeasurement`). Tensor-product strategies instantiate it on two matrix
algebras joined by a state vector and the Born rule; synchronous strategies instantiate
it on one matrix algebra `ℂ^{d×d}`, evaluated against the dimension-normalized trace;
commuting strategies are the general case of an abstract unital C*-algebra with a
tracial state (`MIPRE.TracialState`), evaluated by the generic value
`MIPRE.tracialValue`. The inclusion of synchronous into commuting strategies is
`MIPRE.SyncStrategy.toCommutingStrategy`, which preserves the value definitionally; the
comparison of values (blueprint `lem:sync-le-valco`) follows.

The matrix-based definitions (`POVM`, `SynchronousGame`, and the synchronous value)
agree with those of `MIPRE.HaltingGameValue`, which is kept self-contained. The
synchronous strategy is packaged differently there (with `POVM`s in place of a
`ProjectiveMeasurement`); `MIPRE.SyncStrategy.ofPOVM` and `MIPRE.SyncStrategy.value_eq`
provide the correspondence.

## Main definitions

- `MIPRE.Game`: two-player one-round games (blueprint `def:game`).
- `MIPRE.SynchronousGame`: synchronous games, with the interpretation
  `MIPRE.SynchronousGame.toGame` (blueprint `def:sync-game`).
- `MIPRE.ProjectiveMeasurement`: question-indexed projective measurement families in a
  star ring, the common skeleton of the three strategy classes.
- `MIPRE.TracialState`: tracial states on a complex star algebra;
  `MIPRE.normalizedTrace` is the normalized matrix trace `Tr(·)/d`.
- `MIPRE.tracialValue`: the generic value of a projective measurement family against a
  tracial state.
- `MIPRE.POVM`: positive operator-valued measures, following the QuantumLib
  (Lean-QuantumInfo) definition; the vocabulary of the distance measures
  (`MIPRE.Foundations.Distances`) and of the correspondence with
  `MIPRE.HaltingGameValue`.
- `MIPRE.TensorProductStrategy`: finite-dimensional tensor-product strategies, with
  projective measurements on both factors (blueprint `def:tensor-strategy`).
- `MIPRE.quantumValue`: the quantum value `val*` of a game (blueprint `def:q-value`).
- `MIPRE.SyncStrategy`: synchronous strategies (blueprint `def:sync-strategy`), the
  instantiation of the skeleton at `ℂ^{d×d}` with the normalized trace.
- `MIPRE.SyncStrategy.IsPCC`: PCC (projective, consistent, and commuting) strategies
  (blueprint `def:pcc`).
- `MIPRE.syncValue`: the synchronous value of a synchronous game (blueprint
  `def:sync-value`).
- `MIPRE.CommutingStrategy`: commuting strategies, given by a unital C*-algebra with a
  tracial state (blueprint `def:commuting-strategy`).
- `MIPRE.commValue`: the commuting value of a synchronous game (blueprint
  `def:commuting-value`).
- `MIPRE.SyncStrategy.toCommutingStrategy`: a synchronous strategy is a commuting
  strategy, with the same value (`MIPRE.SyncStrategy.value_toCommutingStrategy`).
- `MIPRE.entRequirement`: the entanglement requirement `Ent(G, ν)` (blueprint `def:ent`).

## Main statements

- `MIPRE.tracialValue_nonneg` and `MIPRE.tracialValue_le_one`: the generic value lies in
  `[0, 1]`; the synchronous and commuting values inherit both bounds.
- `MIPRE.ProjectiveMeasurement.consistency`: against a tracial state, a projective
  family answers equal questions with equal answers (probability zero for `a ≠ b`).
- `MIPRE.syncValue_le_quantumValue`: the synchronous value lower-bounds the quantum value
  (blueprint `lem:sync-le-valstar`).
- `MIPRE.syncValue_le_commValue`: the synchronous value lower-bounds the commuting value
  (blueprint `lem:sync-le-valco`).

## Implementation notes

- Question distributions are bare real-valued functions with nonnegativity and
  normalization fields, rather than `PMF` (which is `ℝ≥0∞`-valued and would force
  coercions in the value definitions).
- Outcome probabilities are nonnegative reals, but proving so requires positivity
  arguments; as in `MIPRE.HaltingGameValue`, each value takes the real part `.re` of the
  relevant complex quantity so that the definitions carry no proof obligations.
- The shared layer (`ProjectiveMeasurement`, `TracialState`, `tracialValue`) requires no
  norm: the definitions and the basic lemmas hold over any complex star algebra. The
  C*-structure enters only in `CommutingStrategy`, following the blueprint. In
  particular the matrix-based strategies never need mathlib's (scoped) matrix
  operator-norm instances.
- Tensor-product strategies are defined with projective measurements, as in JNVWY
  (where strategies are assumed projective; by Naimark dilation this loses no
  generality, and allowing general POVMs would define the same quantum value — a fact
  we do not need and do not formalize). General POVMs remain as `POVM`, the vocabulary
  of the distance measures and rounding arguments.
- The algebra of a `CommutingStrategy` lives in universe `0`. This loses no generality:
  for a finite game, the GNS representation of the (separable) C*-subalgebra generated by
  the finitely many measurement operators realizes the same correlation, and it lives in
  universe `0`.
- `SyncStrategy.toCommutingStrategy` realizes the matrix algebra as
  `CStarMatrix (Fin d) (Fin d) ℂ`, mathlib's type synonym of `Matrix` carrying the
  (unscoped) operator-norm `CStarAlgebra` instance. All algebraic instances of
  `CStarMatrix` are definitionally those of `Matrix`, so the strategy transported along
  `CStarMatrix.ofMatrixStarAlgEquiv` has the same value by `rfl`.
- A commuting strategy whose algebra is finite-dimensional is *not* literally a
  synchronous strategy: a finite-dimensional C*-algebra is a direct sum of matrix
  blocks, and its tracial states are the convex combinations of the normalized traces
  of the blocks. The two notions give the same supremum of values (decompose the trace
  and pick the best block), but we do not need this fact; the inclusion
  `SyncStrategy.toCommutingStrategy` is the direction the project uses.
- `POVM` matches the QuantumLib (Lean-QuantumInfo) definition
  (`QuantumInfo.Finite.POVM`), with `selfAdjoint (Matrix d d ℂ)` spelled out for its
  definitionally equal `HermitianMat d ℂ`, so that the strategy layer can be upstreamed.
  `SyncStrategy.povm` and `SyncStrategy.ofPOVM` convert between the
  `ProjectiveMeasurement` packaging and the POVM packaging.

## References

- Ji, Natarajan, Vidick, Wright, Yuen, *MIP\* = RE*, arXiv:2001.04383.
-/

namespace MIPRE

/- The partial order on `ℂ` (for positivity of tracial states) and the Loewner order on
matrices (`0 ≤ A ↔ A.PosSemidef`, for POVM elements) are scoped. -/
open ComplexOrder Kronecker Matrix
open scoped MatrixOrder

/-! ## Games -/

/-- A two-player one-round game (blueprint `def:game`): finite question alphabets `X`,
`Y`, finite answer alphabets `A`, `B`, a probability distribution `μ` on `X × Y`, and a
decision predicate `D` (`true` = accept). -/
structure Game (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  /-- The probability that the players are asked the question pair `(x, y)`. -/
  μ : X → Y → ℝ
  /-- Question probabilities are nonnegative. -/
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  /-- Question probabilities sum to one. -/
  μ_sum_one : ∑ x, ∑ y, μ x y = 1
  /-- The decision predicate: `D x y a b = true` means the answers `(a, b)` to the
  questions `(x, y)` are accepted. -/
  D : X → Y → A → B → Bool

/-- A synchronous game (blueprint `def:sync-game`): both players receive questions from
the same alphabet and answer from the same alphabet; on equal questions, unequal answers
always lose. -/
structure SynchronousGame (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A] where
  /-- The probability that the players are asked the question pair `(x, y)`. -/
  μ : X → X → ℝ
  /-- Question probabilities are nonnegative. -/
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  /-- Question probabilities sum to one. -/
  μ_sum_one : ∑ x, ∑ y, μ x y = 1
  /-- The decision predicate: `D x y a b = true` means the answers `(a, b)` to the
  questions `(x, y)` are accepted. -/
  D : X → X → A → A → Bool
  /-- Unequal answers to equal questions are rejected. -/
  synchronous : ∀ x a b, a ≠ b → D x x a b = false

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A synchronous game is in particular a game, with `Y = X` and `B = A`. -/
def SynchronousGame.toGame [DecidableEq A] (G : SynchronousGame X A) : Game X X A A where
  μ := G.μ
  μ_nonneg := G.μ_nonneg
  μ_sum_one := G.μ_sum_one
  D := G.D

/-! ## Projective measurement families and tracial states

All strategy classes below are built on a common skeleton: a question-indexed family of
projective measurements in a complex star algebra. Tensor-product and synchronous
strategies instantiate it on matrix algebras; commuting strategies on an abstract unital
C*-algebra, evaluated against a tracial state. The skeleton is defined once, so that
the definitions and basic lemmas are shared. No norm is needed at this level of
generality. -/

/-- A question-indexed family of projective measurements with outcomes in a star ring
`𝒜`: for each question `x`, the operators `M x a` are self-adjoint idempotents (i.e.
orthogonal projections) that sum to one. This is the common skeleton of the strategy
classes: tensor-product strategies (`TensorProductStrategy`) and synchronous strategies
(`SyncStrategy`) instantiate it at matrix algebras, commuting strategies
(`CommutingStrategy`) at an abstract unital C*-algebra. -/
structure ProjectiveMeasurement (X A 𝒜 : Type*) [Fintype A] [Ring 𝒜] [StarRing 𝒜] where
  /-- The measurement operators, indexed by questions and answers. -/
  M : X → A → 𝒜
  /-- Each measurement operator is self-adjoint. -/
  selfAdjoint : ∀ x a, star (M x a) = M x a
  /-- Each measurement operator is idempotent, hence a projection. -/
  projective : ∀ x a, M x a * M x a = M x a
  /-- For each question, the measurement operators sum to one. -/
  normalized : ∀ x, ∑ a, M x a = 1

/-- A tracial state on a complex star algebra `𝒜`: a linear functional that is positive
(`0 ≤ τ (star m * m)`, in the order of `ℂ`), unital (`τ 1 = 1`), and tracial
(`τ (m * n) = τ (n * m)`). On a unital C*-algebra this is the standard notion of tracial
state (blueprint `def:commuting-strategy`). -/
structure TracialState (𝒜 : Type*) [Ring 𝒜] [StarRing 𝒜] [Module ℂ 𝒜] extends
    𝒜 →ₗ[ℂ] ℂ where
  /-- The functional is positive. -/
  nonneg' : ∀ m, 0 ≤ toLinearMap (star m * m)
  /-- The functional is unital. -/
  map_one' : toLinearMap 1 = 1
  /-- The functional is tracial. -/
  map_mul_comm' : ∀ m n, toLinearMap (m * n) = toLinearMap (n * m)

variable {𝒜 ℬ : Type*} [Ring 𝒜] [StarRing 𝒜] [Module ℂ 𝒜]
  [Ring ℬ] [StarRing ℬ] [Module ℂ ℬ]

namespace TracialState

instance : FunLike (TracialState 𝒜) 𝒜 ℂ where
  coe τ := ⇑τ.toLinearMap
  coe_injective τ σ h := by
    cases τ; cases σ; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (TracialState 𝒜) ℂ 𝒜 ℂ where
  map_add τ := map_add τ.toLinearMap
  map_smulₛₗ τ := map_smulₛₗ τ.toLinearMap

@[simp] theorem coe_toLinearMap (τ : TracialState 𝒜) : ⇑τ.toLinearMap = ⇑τ := rfl

@[simp] theorem coe_mk (f : 𝒜 →ₗ[ℂ] ℂ) (h₁ h₂ h₃) :
    ⇑(⟨f, h₁, h₂, h₃⟩ : TracialState 𝒜) = ⇑f := rfl

/-- A tracial state is positive. -/
theorem star_mul_self_nonneg (τ : TracialState 𝒜) (m : 𝒜) : 0 ≤ τ (star m * m) :=
  τ.nonneg' m

/-- A tracial state is unital. -/
@[simp] theorem map_one (τ : TracialState 𝒜) : τ 1 = 1 := τ.map_one'

/-- A tracial state is tracial. -/
theorem map_mul_comm (τ : TracialState 𝒜) (m n : 𝒜) : τ (m * n) = τ (n * m) :=
  τ.map_mul_comm' m n

/-- The trace of a product of two projections is nonnegative:
`τ (p * q) = τ (star (q * p) * (q * p))`. This is the positivity of outcome
probabilities for the strategies below. -/
theorem nonneg_mul (τ : TracialState 𝒜) {p q : 𝒜} (hps : star p = p) (hpp : p * p = p)
    (hqs : star q = q) (hqq : q * q = q) : 0 ≤ τ (p * q) := by
  have key : star (q * p) * (q * p) = p * q * p := by
    rw [star_mul, hps, hqs, mul_assoc p q (q * p), ← mul_assoc q q p, hqq, ← mul_assoc]
  calc (0 : ℂ) ≤ τ (star (q * p) * (q * p)) := τ.star_mul_self_nonneg _
    _ = τ (p * q * p) := by rw [key]
    _ = τ (p * q) := by rw [τ.map_mul_comm (p * q) p, ← mul_assoc, hpp]

/-- Real-part form of `TracialState.nonneg_mul`. -/
theorem re_nonneg_mul (τ : TracialState 𝒜) {p q : 𝒜} (hps : star p = p) (hpp : p * p = p)
    (hqs : star q = q) (hqq : q * q = q) : 0 ≤ (τ (p * q)).re := by
  simpa using (Complex.le_def.mp (τ.nonneg_mul hps hpp hqs hqq)).1

/-- Pull back a tracial state along a star-algebra equivalence. -/
def comp (τ : TracialState ℬ) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ) : TracialState 𝒜 where
  toLinearMap :=
    { toFun := fun m => τ (φ m)
      map_add' := fun m n => by simp [map_add]
      map_smul' := fun c m => by simp [map_smul] }
  nonneg' m := by
    show 0 ≤ τ (φ (star m * m))
    rw [map_mul φ, map_star φ]
    exact τ.star_mul_self_nonneg _
  map_one' := by
    show τ (φ 1) = 1
    rw [_root_.map_one φ, τ.map_one]
  map_mul_comm' m n := by
    show τ (φ (m * n)) = τ (φ (n * m))
    rw [map_mul φ, map_mul φ, τ.map_mul_comm]

@[simp] theorem comp_apply (τ : TracialState ℬ) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ) (m : 𝒜) :
    τ.comp φ m = τ (φ m) := rfl

end TracialState

namespace ProjectiveMeasurement

/-- Transport a projective measurement family along a star-algebra equivalence. -/
def map (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ) (P : ProjectiveMeasurement X A 𝒜) :
    ProjectiveMeasurement X A ℬ where
  M x a := φ (P.M x a)
  selfAdjoint x a := by rw [← map_star, P.selfAdjoint]
  projective x a := by rw [← map_mul, P.projective]
  normalized x := by rw [← map_sum, P.normalized, map_one]

omit [Fintype X] in
@[simp] theorem map_M (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ) (P : ProjectiveMeasurement X A 𝒜) (x : X)
    (a : A) : (P.map φ).M x a = φ (P.M x a) := rfl

variable [DecidableEq A]

omit [Fintype X] in
/-- Perfect consistency: against a tracial state, a projective measurement family
answers unequal answers to equal questions with probability zero. This is why the
"consistent" condition of a PCC strategy (blueprint `def:pcc`) is automatic for
synchronous strategies. -/
theorem consistency (P : ProjectiveMeasurement X A 𝒜) (τ : TracialState 𝒜) (x : X)
    {a b : A} (hab : a ≠ b) : τ (P.M x a * P.M x b) = 0 := by
  have hnn : ∀ a', 0 ≤ τ (P.M x a' * P.M x b) := fun a' =>
    τ.nonneg_mul (P.selfAdjoint x a') (P.projective x a') (P.selfAdjoint x b)
      (P.projective x b)
  -- the total over `a'` is `τ (M^x_b)`, and the term `a' = b` alone already reaches it
  have hsum : ∑ a', τ (P.M x a' * P.M x b) = τ (P.M x b) := by
    rw [← map_sum, ← Finset.sum_mul, P.normalized, one_mul]
  have herase : ∑ a' ∈ Finset.univ.erase b, τ (P.M x a' * P.M x b) = 0 := by
    have h := Finset.sum_erase_add Finset.univ
      (fun a' => τ (P.M x a' * P.M x b)) (Finset.mem_univ b)
    rw [hsum, P.projective x b] at h
    linear_combination h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hnn a').mp herase a
    (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)

end ProjectiveMeasurement

/-! ## POVMs -/

/-- A POVM is a (finite) collection of PSD matrices on the same Hilbert space that sum
to the identity. Here `X` indexes the matrices, and `d` is the space dimension.

This is the QuantumLib (Lean-QuantumInfo) definition of `POVM`, with
`selfAdjoint (Matrix d d ℂ)` spelled out for its definitionally equal
`HermitianMat d ℂ`; `0 ≤ mats x` is the Loewner order, i.e. positive semidefiniteness.

General POVMs are not part of the strategy definitions (strategies are projective, via
`ProjectiveMeasurement`); they are the vocabulary of the distance measures
(`MIPRE.Foundations.Distances`) and of the correspondence with
`MIPRE.HaltingGameValue` (`SyncStrategy.povm`, `SyncStrategy.ofPOVM`). -/
structure POVM (X : Type*) (d : Type*) [Fintype X] [Fintype d] [DecidableEq d] where
  /-- The measurement operators, one for each outcome. -/
  mats : X → selfAdjoint (Matrix d d ℂ)
  /-- Each measurement operator is positive semidefinite. -/
  nonneg : ∀ x, 0 ≤ mats x
  /-- The measurement operators sum to the identity. -/
  normalized : ∑ x, mats x = 1

/-! ## Tensor-product strategies and the quantum value -/

/-- A tensor-product strategy for a game `G` (blueprint `def:tensor-strategy`):
finite-dimensional Hilbert spaces `ℂ^dA` and `ℂ^dB`, a unit vector `ψ` in their tensor
product — realized as `Fin dA × Fin dB → ℂ` — and projective measurements `{A^x_a}` on
`ℂ^dA` and `{B^y_b}` on `ℂ^dB`, packaged as `ProjectiveMeasurement` families on the two
matrix algebras. Restricting to projective measurements follows JNVWY; by Naimark
dilation this loses no generality. Outcome probabilities are computed using the Born
rule (see `TensorProductStrategy.value`). -/
structure TensorProductStrategy (G : Game X Y A B) where
  /-- The dimension of the first player's Hilbert space. -/
  dA : ℕ
  /-- The dimension of the second player's Hilbert space. -/
  dB : ℕ
  /-- The shared state, a vector in the tensor product `ℂ^dA ⊗ ℂ^dB = ℂ^(dA × dB)`. -/
  ψ : Fin dA × Fin dB → ℂ
  /-- The shared state is a unit vector. (In particular `dA` and `dB` are positive,
  since a zero-dimensional space contains no unit vector.) -/
  ψ_unit : star ψ ⬝ᵥ ψ = 1
  /-- The first player's measurements: for each question `x`, a projective measurement
  on `ℂ^dA`. -/
  PA : ProjectiveMeasurement X A (Matrix (Fin dA) (Fin dA) ℂ)
  /-- The second player's measurements: for each question `y`, a projective measurement
  on `ℂ^dB`. -/
  PB : ProjectiveMeasurement Y B (Matrix (Fin dB) (Fin dB) ℂ)

/-- The value of a tensor-product strategy in `G` (blueprint `def:q-value`): the players
answer questions `(x, y)` with `(a, b)` with the Born-rule probability
`⟨ψ| A^x_a ⊗ B^y_b |ψ⟩`, the tensor product being realized by the Kronecker product.
The probability is a nonnegative real; we take the real part so that the definition
typechecks with no proof obligations. -/
noncomputable def TensorProductStrategy.value {G : Game X Y A B}
    (S : TensorProductStrategy G) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re

/-- The quantum value `val*(G)` of a game (blueprint `def:q-value`): the supremum of
strategy values over all tensor-product strategies. -/
noncomputable def quantumValue (G : Game X Y A B) : ℝ :=
  ⨆ S : TensorProductStrategy G, S.value

/-! ### Born-rule bounds

The quantum value is a supremum over a type that may be empty, so the comparison lemmas
below need the range of `TensorProductStrategy.value` to be bounded and `quantumValue` to
be nonnegative. Both come from the Born rule: for fixed questions the outcome
probabilities are nonnegative and sum to `⟨ψ|ψ⟩ = 1`.

(`MIPRE.Repetition` proves the same two bounds by transporting through the vendored
parallel-repetition development; those proofs are not available here, since
`MIPRE/Foundations/` cannot import `MIPRE/Background/`.) -/

/-- A Kronecker product of two projections is positive semidefinite: it is its own
`Pᴴ * P`. A candidate for `MIPRE/Mathlib/` if a second consumer appears. -/
theorem posSemidef_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {P : Matrix m m ℂ} {Q : Matrix n n ℂ} (hPs : star P = P)
    (hPp : P * P = P) (hQs : star Q = Q) (hQp : Q * Q = Q) : (P ⊗ₖ Q).PosSemidef := by
  have hPH : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose]; exact hPs
  have hQH : Qᴴ = Q := by rw [← Matrix.star_eq_conjTranspose]; exact hQs
  have h : (P ⊗ₖ Q)ᴴ * (P ⊗ₖ Q) = P ⊗ₖ Q := by
    rw [Matrix.conjTranspose_kronecker, hPH, hQH, ← Matrix.mul_kronecker_mul, hPp, hQp]
  have := Matrix.posSemidef_conjTranspose_mul_self (P ⊗ₖ Q)
  rwa [h] at this

namespace TensorProductStrategy

variable {G : Game X Y A B}

/-- A Born-rule probability of a tensor-product strategy is nonnegative: `A^x_a ⊗ B^y_b`
is a projection, hence positive semidefinite. -/
theorem re_dotProduct_nonneg (S : TensorProductStrategy G) (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re := by
  have hps := posSemidef_kronecker (S.PA.selfAdjoint x a) (S.PA.projective x a)
    (S.PB.selfAdjoint y b) (S.PB.projective y b)
  simpa using (Complex.le_def.mp (hps.dotProduct_mulVec_nonneg S.ψ)).1

/-- The value of a tensor-product strategy is nonnegative. -/
theorem value_nonneg (S : TensorProductStrategy G) : 0 ≤ S.value := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hind : (0 : ℝ) ≤ if G.D x y a b then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (G.μ_nonneg x y) hind) (S.re_dotProduct_nonneg x y a b)

/-- For each question pair the Born-rule probabilities sum to `⟨ψ|ψ⟩ = 1`: the measurement
operators sum to one on each side, and the Kronecker product is bilinear. -/
theorem sum_dotProduct_kronecker (S : TensorProductStrategy G) (x : X) (y : Y) :
    ∑ a, ∑ b, (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)) = 1 := by
  have hmat : ∑ a, ∑ b, (S.PA.M x a ⊗ₖ S.PB.M y b) = 1 := by
    have hsplit : ∑ a, ∑ b, (S.PA.M x a ⊗ₖ S.PB.M y b)
        = (∑ a, S.PA.M x a) ⊗ₖ (∑ b, S.PB.M y b) := by
      ext p q
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul_sum]
    rw [hsplit, S.PA.normalized, S.PB.normalized, Matrix.one_kronecker_one]
  calc ∑ a, ∑ b, (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ))
      = star S.ψ ⬝ᵥ ((∑ a, ∑ b, (S.PA.M x a ⊗ₖ S.PB.M y b)) *ᵥ S.ψ) := by
        simp_rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = star S.ψ ⬝ᵥ S.ψ := by rw [hmat, Matrix.one_mulVec]
    _ = 1 := S.ψ_unit

/-- The value of a tensor-product strategy is at most one. -/
theorem value_le_one (S : TensorProductStrategy G) : S.value ≤ 1 := by
  have key : ∀ x y, ∑ a, ∑ b,
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re = 1 := fun x y => by
    simpa [Complex.re_sum] using congrArg Complex.re (S.sum_dotProduct_kronecker x y)
  calc S.value
      ≤ ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b,
          (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        cases hD : G.D x y a b with
        | false =>
          simpa [hD] using mul_nonneg (G.μ_nonneg x y) (S.re_dotProduct_nonneg x y a b)
        | true => simp
    _ = ∑ x, ∑ y, G.μ x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [key, mul_one]
    _ = 1 := G.μ_sum_one

/-- The values of tensor-product strategies are bounded above (by one). -/
theorem bddAbove_range_value (G : Game X Y A B) :
    BddAbove (Set.range fun S : TensorProductStrategy G => S.value) := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, rfl⟩
  exact S.value_le_one

end TensorProductStrategy

/-- The quantum value is nonnegative. -/
theorem quantumValue_nonneg (G : Game X Y A B) : 0 ≤ quantumValue G :=
  Real.iSup_nonneg fun S => S.value_nonneg

/-! ## The generic tracial value -/

variable [DecidableEq A]

/-- The value of a projective measurement family `P` against a tracial state `τ` in a
synchronous game `G`: the players answer questions `(x, y)` with `(a, b)` with
probability `τ (M^x_a M^y_b)`, a nonnegative real by `TracialState.nonneg_mul`; we take
the real part so that the definition carries no proof obligations. The synchronous value
(blueprint `def:sync-value`) and the commuting value (blueprint `def:commuting-value`)
are instantiations. -/
noncomputable def tracialValue (G : SynchronousGame X A) (τ : TracialState 𝒜)
    (P : ProjectiveMeasurement X A 𝒜) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μ x y * (if G.D x y a b then 1 else 0) * (τ (P.M x a * P.M y b)).re

/-- The generic value is nonnegative. -/
theorem tracialValue_nonneg (G : SynchronousGame X A) (τ : TracialState 𝒜)
    (P : ProjectiveMeasurement X A 𝒜) : 0 ≤ tracialValue G τ P := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hre : 0 ≤ (τ (P.M x a * P.M y b)).re :=
    τ.re_nonneg_mul (P.selfAdjoint x a) (P.projective x a) (P.selfAdjoint y b)
      (P.projective y b)
  have hind : (0 : ℝ) ≤ if G.D x y a b then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (G.μ_nonneg x y) hind) hre

/-- The generic value is at most one: for each question pair the outcome probabilities
`τ (M^x_a M^y_b)` sum to `τ 1 = 1` over the answers. -/
theorem tracialValue_le_one (G : SynchronousGame X A) (τ : TracialState 𝒜)
    (P : ProjectiveMeasurement X A 𝒜) : tracialValue G τ P ≤ 1 := by
  have key : ∀ x y, ∑ a, ∑ b, (τ (P.M x a * P.M y b)).re = 1 := by
    intro x y
    have hsum : ∑ a, ∑ b, τ (P.M x a * P.M y b) = 1 := by
      have h1 : ∀ a, ∑ b, τ (P.M x a * P.M y b) = τ (P.M x a) := fun a => by
        rw [← map_sum, ← Finset.mul_sum, P.normalized, mul_one]
      simp_rw [h1]
      rw [← map_sum, P.normalized, τ.map_one]
    have := congrArg Complex.re hsum
    simpa [Complex.re_sum] using this
  calc tracialValue G τ P
      ≤ ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, (τ (P.M x a * P.M y b)).re := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hre : 0 ≤ (τ (P.M x a * P.M y b)).re :=
          τ.re_nonneg_mul (P.selfAdjoint x a) (P.projective x a) (P.selfAdjoint y b)
            (P.projective y b)
        cases hD : G.D x y a b with
        | false => simpa [hD] using mul_nonneg (G.μ_nonneg x y) hre
        | true => simp
    _ = ∑ x, ∑ y, G.μ x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [key, mul_one]
    _ = 1 := G.μ_sum_one

/-- The dimension-normalized trace `τ(m) = Tr(m)/n` is a tracial state on the matrix
algebra `ℂ^{n×n}` (in fact its unique tracial state, though we do not prove this). -/
noncomputable def normalizedTrace (n : Type*) [Fintype n] [DecidableEq n]
    [hn : Nonempty n] : TracialState (Matrix n n ℂ) where
  toLinearMap := (Fintype.card n : ℂ)⁻¹ • Matrix.traceLinearMap n ℂ ℂ
  nonneg' m := by
    show (0 : ℂ) ≤ (Fintype.card n : ℂ)⁻¹ * (star m * m).trace
    refine mul_nonneg ?_ ?_
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
    · have h := Matrix.posSemidef_conjTranspose_mul_self m
      rw [← Matrix.star_eq_conjTranspose] at h
      exact h.trace_nonneg
  map_one' := by
    show (Fintype.card n : ℂ)⁻¹ * (1 : Matrix n n ℂ).trace = 1
    rw [Matrix.trace_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  map_mul_comm' m₁ m₂ := by
    show (Fintype.card n : ℂ)⁻¹ * (m₁ * m₂).trace =
      (Fintype.card n : ℂ)⁻¹ * (m₂ * m₁).trace
    rw [Matrix.trace_mul_comm]

@[simp] theorem normalizedTrace_apply (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (m : Matrix n n ℂ) :
    normalizedTrace n m = (Fintype.card n : ℂ)⁻¹ * m.trace := rfl

/-! ## Synchronous strategies and the synchronous value -/

/-- A synchronous strategy for a synchronous game (blueprint `def:sync-strategy`): a
question-indexed projective measurement family on `ℂ^d` (`d > 0`). Measurements for
different questions need not commute. There is no state vector: outcome probabilities
are computed with the dimension-normalized trace `τ(M) = Tr(M)/d` (see
`SyncStrategy.value`). This is the instantiation of the commuting framework at the full
matrix algebra with its canonical tracial state, see
`SyncStrategy.toCommutingStrategy`. -/
structure SyncStrategy (G : SynchronousGame X A) where
  /-- The dimension of the Hilbert space. -/
  d : ℕ
  /-- The dimension is positive. -/
  d_pos : 0 < d
  /-- The measurements: for each question, a projective measurement on `ℂ^d`. -/
  P : ProjectiveMeasurement X A (Matrix (Fin d) (Fin d) ℂ)

namespace SyncStrategy

variable {G : SynchronousGame X A}

/-- The value of a synchronous strategy in `G` (blueprint `def:sync-value`): the generic
tracial value against the normalized trace `τ(M) = Tr(M)/d`. See `SyncStrategy.value_eq`
for the explicit form. -/
noncomputable def value (S : SyncStrategy G) : ℝ :=
  tracialValue G (normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)) S.P

/-- The value of a synchronous strategy, written out (the spelling of blueprint
`def:sync-value` and of `MIPRE.HaltingGameValue.strategyValue`): the players answer
questions `(x, y)` with `(a, b)` with probability `Tr(M^x_a M^y_b)/d`. -/
theorem value_eq (S : SyncStrategy G) :
    S.value = ∑ x, ∑ y, ∑ a, ∑ b,
      G.μ x y * (if G.D x y a b then 1 else 0) *
        ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ)) := by
  unfold value tracialValue
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  show ((Fintype.card (Fin S.d) : ℂ)⁻¹ * (S.P.M x a * S.P.M y b).trace).re = _
  rw [Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, inv_mul_eq_div]

/-- The value of a synchronous strategy is nonnegative. -/
theorem value_nonneg (S : SyncStrategy G) : 0 ≤ S.value :=
  tracialValue_nonneg G _ S.P

/-- The value of a synchronous strategy is at most one. -/
theorem value_le_one (S : SyncStrategy G) : S.value ≤ 1 :=
  tracialValue_le_one G _ S.P

/-- The measurements of a synchronous strategy, packaged as POVMs (positivity follows
from projectivity). This is the interface to the QuantumLib-compatible `POVM` layer. -/
def povm (S : SyncStrategy G) (x : X) : POVM A (Fin S.d) where
  mats a := ⟨S.P.M x a, selfAdjoint.mem_iff.mpr (S.P.selfAdjoint x a)⟩
  nonneg a := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (S.P.M x a)
    rw [← Matrix.star_eq_conjTranspose, S.P.selfAdjoint x a, S.P.projective x a] at h
    exact Subtype.coe_le_coe.mp h.nonneg
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact S.P.normalized x

/-- Build a synchronous strategy from POVM data with a projectivity certificate (the
packaging of `MIPRE.HaltingGameValue.SyncStrategy`). -/
def ofPOVM (d : ℕ) (d_pos : 0 < d) (povm : X → POVM A (Fin d))
    (projective : ∀ x a,
      ((povm x).mats a).val * ((povm x).mats a).val = ((povm x).mats a).val) :
    SyncStrategy G where
  d := d
  d_pos := d_pos
  P :=
    { M := fun x a => ((povm x).mats a).val
      selfAdjoint := fun x a => selfAdjoint.mem_iff.mp ((povm x).mats a).property
      projective := projective
      normalized := fun x => by
        have h := congrArg Subtype.val (povm x).normalized
        rwa [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_one] at h }

/-- A synchronous strategy is *PCC* (*projective, consistent, and commuting*, following
JNVWY Section 5.2; blueprint `def:pcc`) if the measurement operators associated with any
pair of questions asked with positive probability commute. Projectivity is part of
`SyncStrategy`, and consistency is automatic for synchronous strategies
(`ProjectiveMeasurement.consistency`), so only the commutation condition remains. -/
def IsPCC (S : SyncStrategy G) : Prop :=
  ∀ x y, 0 < G.μ x y → ∀ a b,
    S.P.M x a * S.P.M y b = S.P.M y b * S.P.M x a

end SyncStrategy

/-- The synchronous value of a synchronous game (blueprint `def:sync-value`): the
supremum of strategy values over all synchronous strategies. -/
noncomputable def syncValue (G : SynchronousGame X A) : ℝ :=
  ⨆ S : SyncStrategy G, S.value

/-! ## Commuting strategies and the commuting value -/

/-- A commuting strategy for a synchronous game (blueprint `def:commuting-strategy`): a
unital C*-algebra `alg` with a tracial state `τ`, together with a question-indexed
projective measurement family in `alg`. Outcome probabilities are computed with `τ` (see
`CommutingStrategy.value`).

The algebra lives in universe `0`; by the GNS representation this loses no generality
(see the module docstring). -/
structure CommutingStrategy (G : SynchronousGame X A) where
  /-- The underlying unital C*-algebra. -/
  alg : Type
  /-- The C*-algebra structure. -/
  [cstarAlgebra : CStarAlgebra alg]
  /-- The tracial state. -/
  τ : TracialState alg
  /-- The measurements: for each question, a projective measurement in `alg`. -/
  P : ProjectiveMeasurement X A alg

attribute [instance] CommutingStrategy.cstarAlgebra

namespace CommutingStrategy

variable {G : SynchronousGame X A}

/-- The value of a commuting strategy in `G` (blueprint `def:commuting-value`): the
generic tracial value; the players answer questions `(x, y)` with `(a, b)` with
probability `τ(M^x_a M^y_b)`. -/
noncomputable def value (S : CommutingStrategy G) : ℝ :=
  tracialValue G S.τ S.P

/-- The value of a commuting strategy is nonnegative. -/
theorem value_nonneg (S : CommutingStrategy G) : 0 ≤ S.value :=
  tracialValue_nonneg G S.τ S.P

/-- The value of a commuting strategy is at most one. -/
theorem value_le_one (S : CommutingStrategy G) : S.value ≤ 1 :=
  tracialValue_le_one G S.τ S.P

/-- The values of commuting strategies are bounded above (by one). -/
theorem bddAbove_range_value (G : SynchronousGame X A) :
    BddAbove (Set.range fun S : CommutingStrategy G => S.value) := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, rfl⟩
  exact S.value_le_one

end CommutingStrategy

/-- The commuting value of a synchronous game (blueprint `def:commuting-value`): the
supremum of strategy values over all commuting strategies. -/
noncomputable def commValue (G : SynchronousGame X A) : ℝ :=
  ⨆ S : CommutingStrategy G, S.value

/-- The commuting value is nonnegative. -/
theorem commValue_nonneg (G : SynchronousGame X A) : 0 ≤ commValue G :=
  Real.iSup_nonneg fun S => S.value_nonneg

/-! ## A synchronous strategy is a commuting strategy -/

/-- A synchronous strategy is a commuting strategy (the content of blueprint
`lem:sync-le-valco`): take the algebra of `d × d` complex matrices with the normalized
trace. The algebra is realized as `CStarMatrix (Fin d) (Fin d) ℂ` — mathlib's type
synonym of `Matrix` carrying the operator-norm `CStarAlgebra` instance — and the
measurements and the state are transported along the definitionally trivial
star-algebra equivalence `CStarMatrix.ofMatrixStarAlgEquiv`. The value is preserved:
`SyncStrategy.value_toCommutingStrategy`. -/
noncomputable def SyncStrategy.toCommutingStrategy {G : SynchronousGame X A}
    (S : SyncStrategy G) : CommutingStrategy G where
  alg := CStarMatrix (Fin S.d) (Fin S.d) ℂ
  τ := (normalizedTrace (Fin S.d) (hn := Fin.pos_iff_nonempty.mp S.d_pos)).comp
    CStarMatrix.ofMatrixStarAlgEquiv.symm
  P := S.P.map CStarMatrix.ofMatrixStarAlgEquiv

/-- `SyncStrategy.toCommutingStrategy` preserves the value — definitionally. -/
@[simp] theorem SyncStrategy.value_toCommutingStrategy {G : SynchronousGame X A}
    (S : SyncStrategy G) : S.toCommutingStrategy.value = S.value :=
  rfl

/-! ## Entanglement requirement -/

/-- The entanglement requirement `Ent(G, ν)` (blueprint `def:ent`): the least `d` such
that there exists a synchronous strategy with dimension at most `d` achieving value at
least `ν` in `G`, and `∞` if no synchronous strategy achieves `ν`. It is realized as the
infimum in `ℕ∞` of the dimensions of the achieving strategies, which takes the value
`⊤ = ∞` when there are none. -/
noncomputable def entRequirement (G : SynchronousGame X A) (ν : ℝ) : ℕ∞ :=
  ⨅ S : {S : SyncStrategy G // ν ≤ S.value}, (S.val.d : ℕ∞)

/-! ## Relationship lemmas -/

/-! ### The maximally entangled state

The transpose trick: on `ψ = d^{-1/2} ∑ᵢ |i⟩|i⟩` one has `⟨ψ| M ⊗ N |ψ⟩ = Tr(M Nᵀ)/d`, so
`N = (M')ᵀ` turns the Born rule into the normalized trace that defines the synchronous
value. Like `posSemidef_kronecker`, these three are candidates for `MIPRE/Mathlib/` once a
second consumer appears. -/

/-- The maximally entangled state `d^{-1/2} ∑ᵢ |i⟩|i⟩` on `ℂ^d ⊗ ℂ^d`, realized as a
vector on `Fin d × Fin d`. -/
noncomputable def maxEntangled (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d)⁻¹ : ℝ) else 0

/-- `d^{-1/2} · d^{-1/2} = d⁻¹`, in `ℂ`. -/
theorem ofReal_invSqrt_mul_self (d : ℕ) :
    ((((Real.sqrt d)⁻¹ : ℝ)) : ℂ) * ((((Real.sqrt d)⁻¹ : ℝ)) : ℂ) = (d : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The maximally entangled state is a unit vector. -/
theorem dotProduct_maxEntangled_self {d : ℕ} (hd : 0 < d) :
    star (maxEntangled d) ⬝ᵥ maxEntangled d = 1 := by
  classical
  simp only [dotProduct, maxEntangled, Pi.star_apply, Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ), map_zero, Complex.star_def, Complex.conj_ofReal,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ofReal_invSqrt_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')

/-- One entry of `(M ⊗ₖ N) *ᵥ ψ` against the maximally entangled state. -/
theorem kronecker_mulVec_maxEntangled {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d × Fin d) :
    ((M ⊗ₖ N) *ᵥ maxEntangled d) p
      = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ∑ k, M p.1 k * N p.2 k := by
  classical
  simp [mulVec, dotProduct, maxEntangled, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mul_sum, mul_comm, mul_assoc]

/-- The transpose trick: `⟨ψ| M ⊗ N |ψ⟩ = Tr(M Nᵀ)/d` on the maximally entangled state. -/
theorem dotProduct_kronecker_maxEntangled {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) :
    star (maxEntangled d) ⬝ᵥ ((M ⊗ₖ N) *ᵥ maxEntangled d) = (d : ℂ)⁻¹ * (M * Nᵀ).trace := by
  classical
  simp only [dotProduct, kronecker_mulVec_maxEntangled, maxEntangled, Pi.star_apply,
    Fintype.sum_prod_type, apply_ite (starRingEnd ℂ), map_zero, Complex.star_def,
    Complex.conj_ofReal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← mul_assoc, ofReal_invSqrt_mul_self, ← Finset.mul_sum, trace, diag_apply,
    mul_apply, transpose_apply]

/-! ### A synchronous strategy is a tensor-product strategy -/

/-- A synchronous strategy `{M^x_a}` on `ℂ^d` as a tensor-product strategy for the same
game (the content of blueprint `lem:sync-le-valstar`): `A^x_a = M^x_a`, `B^y_b = (M^y_b)ᵀ`,
and the maximally entangled state. Transposing preserves self-adjointness and
projectivity, and reverses products, so the transposed family is again a projective
measurement. -/
noncomputable def SyncStrategy.toTensorProductStrategy {G : SynchronousGame X A}
    (S : SyncStrategy G) : TensorProductStrategy G.toGame where
  dA := S.d
  dB := S.d
  ψ := maxEntangled S.d
  ψ_unit := dotProduct_maxEntangled_self S.d_pos
  PA := S.P
  PB :=
    { M := fun y b => (S.P.M y b)ᵀ
      selfAdjoint := fun y b => by
        rw [show star ((S.P.M y b)ᵀ) = (star (S.P.M y b))ᵀ from rfl, S.P.selfAdjoint y b]
      projective := fun y b => by
        rw [← Matrix.transpose_mul, S.P.projective y b]
      normalized := fun y => by
        rw [← Matrix.transpose_sum, S.P.normalized y, Matrix.transpose_one] }

/-- `SyncStrategy.toTensorProductStrategy` preserves the value: the Born-rule probability
`⟨ψ| M^x_a ⊗ (M^y_b)ᵀ |ψ⟩` is `Tr(M^x_a M^y_b)/d`, which is the probability computed by
`SyncStrategy.value` (see `SyncStrategy.value_eq`). -/
@[simp] theorem SyncStrategy.value_toTensorProductStrategy {G : SynchronousGame X A}
    (S : SyncStrategy G) : S.toTensorProductStrategy.value = S.value := by
  rw [S.value_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  show (star (maxEntangled S.d) ⬝ᵥ ((S.P.M x a ⊗ₖ (S.P.M y b)ᵀ) *ᵥ maxEntangled S.d)).re = _
  rw [dotProduct_kronecker_maxEntangled, Matrix.transpose_transpose,
    show ((S.d : ℂ))⁻¹ = (((S.d : ℝ)⁻¹ : ℝ) : ℂ) by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast],
    Complex.re_ofReal_mul, inv_mul_eq_div]

/-- The synchronous value lower-bounds the quantum value (blueprint
`lem:sync-le-valstar`): a synchronous strategy `{M^x_a}` on `ℂ^d` yields the
tensor-product strategy `A^x_a = M^x_a`, `B^y_b = (M^y_b)ᵀ`,
`ψ = d^{-1/2} ∑ᵢ |i⟩|i⟩` with the same value
(`SyncStrategy.value_toTensorProductStrategy`). -/
theorem syncValue_le_quantumValue (G : SynchronousGame X A) :
    syncValue G ≤ quantumValue G.toGame := by
  refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
  rw [← S.value_toTensorProductStrategy]
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value _) S.toTensorProductStrategy

/-- The synchronous value lower-bounds the commuting value (blueprint
`lem:sync-le-valco`): a synchronous strategy on `ℂ^d` is a commuting strategy with
`alg = ℂ^{d × d}` and `τ = Tr/d` (`SyncStrategy.toCommutingStrategy`), with the same
value. -/
theorem syncValue_le_commValue (G : SynchronousGame X A) :
    syncValue G ≤ commValue G := by
  refine Real.iSup_le (fun S => ?_) (commValue_nonneg G)
  rw [← S.value_toCommutingStrategy]
  exact le_ciSup (CommutingStrategy.bddAbove_range_value G) S.toCommutingStrategy

end MIPRE

end


