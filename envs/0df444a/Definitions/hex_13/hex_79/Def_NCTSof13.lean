-- Prove2me | Definitions.hex_13.hex_79.Def_NCTSof13
-- name    : NCTSof13
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:07.241919+00:00
-- url     : https://prove2.me/theorems/13798b0b-ea79-5616-bc1e-1cac40c427d4
-- title:
--   Resource bounded game descriptions
-- statement:
--   Bounded evaluation produces finite verifier descriptions with size and running time budgets. The value model and the interface for gap compression specify the completeness and soundness inequalities used by the halting reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Classes.lean
--   Companion modules in the same revision include MIPRE.Foundations.ValueModel, MIPRE.Foundations.ClassMIPStarComputable, MIPRE.Foundations.Cost.BoundedEval, MIPRE.Foundations.Halting.Descriptions, MIPRE.Foundations.Halting.CostBudget.

import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_3d.hex_6e.Def_NCTSof09
import Definitions.hex_ef.hex_51.Def_NCTSof10
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.ValueModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Value models: one interface for the tensor-product and the commuting-operator value

The halting reduction of `MIP* = RE` and the one of `MIP^co = coRE` (`planning/mipco-track.md`)
are the same argument in two values: `val*` (`MIPRE.quantumValue`) and the bipartite
commuting-operator value `ω_co` (`MIPRE.commutingOperatorValue`). What the argument uses of
the value is a short list — it is at most `1`, it dominates the tensor-product value, and it is
invariant under the presentations of a verifier's game that the reduction moves between:
relabeling of the alphabets, padding of the answers by always-rejected ones, the doubled
question set, and the frozen verifier — and the only place the two differ is the direction in
which the value is semidecidable: `val*` from below (`lem:value-lower-approx`), `ω_co` from
above (`lem:valco-upper-re`). `ValueModel` is that list, and the whole reduction is written
once against it:

* `ValueModel`: a value functional on finite games with the transport properties, and its two
  instances `ValueModel.tensor` (`val*`) and `ValueModel.commuting` (`ω_co`), whose fields are
  the transport lemmas of `GameTransport.lean` and `CommutingTransport.lean`. The values are
  definitionally `quantumValue` and `commutingOperatorValue` (`tensor_val`, `commuting_val`),
  so the tensor-product statements of the reduction are the generic ones at `tensor`.
* `ValueModel.LowerRE`, `ValueModel.UpperRE`: the value is recursively enumerable from below,
  respectively from above, in the threshold encoding of `lem:value-lower-approx` (a pair
  `(p, q)` stands for `p / q`, with `p / 0 = 0`). `ValueModel.tensor_lowerRE`
  (`ClassMIPStarComputable.lean`) and `ValueModel.commuting_upperRE` (`Tsirelson/UpperRE.lean`) are the
  two facts; neither model has the other direction, by the two theorems themselves.
* `ValueModel.HaltingReductionRE`, `ValueModel.HaltingReductionCoRE`: the two shapes of a
  halting reduction to the value — `1` on halting machines and at most `1/2` on the others,
  and the reverse — as propositions, which `Halting/CompressorProgram.lean` proves from a gap
  compression sound in the model and `Halting/Corollaries.lean` turns into `RE ⊆ MIPClass ω`,
  respectively `coRE ⊆ MIPClass ω`.

The universe of the alphabets is `Type`: the games of a verifier, their doubled forms and the
tabulated games all live there, and the fields need no more.
-/

namespace MIPRE

open HaltingGameValue (GameData HaltsOnEmptyInput)

section ExtendAnswers

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Enlarging the answer alphabets can only raise the quantum value: a strategy extends by zero
operators on the new answers. -/
theorem quantumValue_le_extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B']
    (G : Game X Y A B) (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B')
    (hμ : ∀ x y, G'.μ x y = G.μ x y) (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) :
    quantumValue G ≤ quantumValue G' := by
  refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
  rw [← S.value_extendAnswers G' ιA ιB hμ hD]
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value G') _

/-- Enlarging the answer alphabets can only raise the commuting-operator value. -/
theorem commutingOperatorValue_le_extendAnswers {A' B' : Type*} [Fintype A']
    [Fintype B'] (G : Game X Y A B) (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B')
    (hμ : ∀ x y, G'.μ x y = G.μ x y) (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) :
    commutingOperatorValue G ≤ commutingOperatorValue G' := by
  refine Real.iSup_le (fun S => ?_) (commutingOperatorValue_nonneg _)
  rw [← S.value_extendAnswers ιA ιB G G' hμ hD]
  exact (S.extendAnswers ιA ιB).value_le_commutingOperatorValue G'

end ExtendAnswers

/-- **A value model**: a value functional `val` on finite games — for `val*` and for `ω_co`,
the supremum of the value of a strategy over a class of strategies — together with the
properties of it that the halting reduction uses. The value is at most `1` and dominates the
tensor-product value (every model contains the tensor-product strategies), and it is invariant
under relabeling of the alphabets, monotone in the decision predicate, `0` on a game that
rejects everything, unchanged by padding the answer alphabets with always-rejected answers, and
unchanged by the doubling of the question set. -/
structure ValueModel where
  /-- The value of a game. -/
  val : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B], Game X Y A B → ℝ
  /-- The value is at most one. -/
  le_one : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B), val G ≤ 1
  /-- The value dominates the tensor-product value. -/
  quantumValue_le : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B), quantumValue G ≤ val G
  /-- Games related by equivalences of their alphabets, with matching distribution and
  decision predicate, have the same value. -/
  eq_of_equiv : ∀ {X Y A B X' Y' A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] (G : Game X Y A B) (G' : Game X' Y' A' B')
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B),
    (∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y')) →
    (∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) → val G' = val G
  /-- Accepting more answer tuples, on the same alphabets and distribution, raises the value. -/
  mono : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G G' : Game X Y A B),
    (∀ x y, G'.μ x y = G.μ x y) → (∀ x y a b, G.D x y a b = true → G'.D x y a b = true) →
    val G ≤ val G'
  /-- A game whose decision predicate rejects everything has value `0`. -/
  eq_zero_of_reject : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B), (∀ x y a b, G.D x y a b = false) → val G = 0
  /-- Enlarging the answer alphabets can only raise the value, whatever the decision predicate
  does on the new answers. -/
  le_extendAnswers : ∀ {X Y A B A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (G : Game X Y A B) (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B'),
    (∀ x y, G'.μ x y = G.μ x y) → (∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) →
    val G ≤ val G'
  /-- Enlarging the answer alphabets by always-rejected answers does not change the value. -/
  extendAnswers : ∀ {X Y A B A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B'),
    (∀ x y, G'.μ x y = G.μ x y) → (∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) →
    (∀ x y a' b', G'.D x y a' b' = true → (∃ a, ιA a = a') ∧ (∃ b, ιB b = b')) →
    val G' = val G
  /-- The doubled game has the value of the game it doubles. -/
  doubled : ∀ {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] (G : Game X X A A),
    val G.doubled.toGame = val G

namespace ValueModel

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The value is nonnegative: it dominates the tensor-product value. -/
theorem nonneg (ω : ValueModel) (G : Game X Y A B) : 0 ≤ ω.val G :=
  (quantumValue_nonneg G).trans (ω.quantumValue_le G)

/-! ## The two models -/

/-- **The tensor-product model**: `val*`, the quantum value. -/
noncomputable def tensor : ValueModel where
  val G := quantumValue G
  le_one G := quantumValue_le_one G
  quantumValue_le _ := le_rfl
  eq_of_equiv G G' eX eY eA eB hμ hD := quantumValue_eq_of_equiv G G' eX eY eA eB hμ hD
  mono G G' hμ hD := quantumValue_mono G G' hμ hD
  eq_zero_of_reject G hD := quantumValue_eq_zero_of_reject G hD
  le_extendAnswers G G' ιA ιB hμ hD := quantumValue_le_extendAnswers G G' ιA ιB hμ hD
  extendAnswers G G' ιA ιB hμ hD hD' := quantumValue_extendAnswers G G' ιA ιB hμ hD hD'
  doubled G := quantumValue_doubled G

@[simp] theorem tensor_val (G : Game X Y A B) : tensor.val G = quantumValue G := rfl

/-- **The commuting-operator model**: `ω_co`, the bipartite commuting-operator value. -/
noncomputable def commuting : ValueModel where
  val G := commutingOperatorValue G
  le_one G := commutingOperatorValue_le_one G
  quantumValue_le G := quantumValue_le_commutingOperatorValue G
  eq_of_equiv G G' eX eY eA eB hμ hD := commutingOperatorValue_eq_of_equiv G G' eX eY eA eB hμ hD
  mono G G' hμ hD := commutingOperatorValue_mono G G' hμ hD
  eq_zero_of_reject G hD := commutingOperatorValue_eq_zero_of_reject G hD
  le_extendAnswers G G' ιA ιB hμ hD := commutingOperatorValue_le_extendAnswers G G' ιA ιB hμ hD
  extendAnswers G G' ιA ιB hμ hD hD' := commutingOperatorValue_extendAnswers G G' ιA ιB hμ hD hD'
  doubled G := commutingOperatorValue_doubled G

@[simp] theorem commuting_val (G : Game X Y A B) : commuting.val G = commutingOperatorValue G :=
  rfl

/-! ## Semidecidability of the value, and the two shapes of a halting reduction -/

/-- **The value is r.e. from below**: the triples `(d, p, q)` with `p / q < val(G_d)` form an
r.e. set, in the threshold encoding of `lem:value-lower-approx` (`p / 0 = 0`). The
tensor-product model has it (`ValueModel.tensor_lowerRE`); the commuting-operator model does
not, by `MIP^co = coRE` itself. -/
def LowerRE (ω : ValueModel) : Prop :=
  REPred fun x : GameData × ℕ × ℕ => (x.2.1 : ℝ) / x.2.2 < ω.val x.1.game

/-- **The value is r.e. from above**: the triples `(d, p, q)` with `val(G_d) < p / q` form an
r.e. set. The commuting-operator model has it (`ValueModel.commuting_upperRE`, blueprint
`lem:valco-upper-re`); the tensor-product model does not, by `MIP* = RE` itself. -/
def UpperRE (ω : ValueModel) : Prop :=
  REPred fun x : GameData × ℕ × ℕ => ω.val x.1.game < (x.2.1 : ℝ) / x.2.2

/-- **A halting reduction to the value, `RE` shape**: a computable map from codes to game
descriptions whose value is `1` on codes that halt on the empty input and at most `1/2` on the
others. At `tensor` this is `cor:main-quantum`. -/
def HaltingReductionRE (ω : ValueModel) : Prop :=
  ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
    ∀ pc : Nat.Partrec.Code,
      (HaltsOnEmptyInput pc → ω.val (g pc).game = 1) ∧
      (¬ HaltsOnEmptyInput pc → ω.val (g pc).game ≤ 1 / 2)

/-- **A halting reduction to the value, `coRE` shape**: a computable map from codes to game
descriptions whose value is at most `1/2` on codes that halt on the empty input and `1` on the
others. At `commuting` this is `thm:halting-co`. -/
def HaltingReductionCoRE (ω : ValueModel) : Prop :=
  ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
    ∀ pc : Nat.Partrec.Code,
      (HaltsOnEmptyInput pc → ω.val (g pc).game ≤ 1 / 2) ∧
      (¬ HaltsOnEmptyInput pc → ω.val (g pc).game = 1)

end ValueModel

end MIPRE

end

/- MIPRE.Foundations.ClassMIPStarComputable -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The classes `RE`, `coRE` and `MIPClass ω`, and the inclusions `MIP* ⊆ RE`, `MIP^co ⊆ coRE`

Blueprint `def:re`, `def:core`, `def:mipstar-computable`, `def:mipco`, and the easy halves of
`thm:mipstar-eq-re` and `thm:mipco-eq-core`, written once in a value model `ω` (`ValueModel`):

* `IsRE L`: the language `L ⊆ {0,1}*` is recursively enumerable — membership is an `REPred`,
  the domain of a partial computable function; equivalently (`isRE_iff`) the halting set of a
  well-scoped program of the ambient model on encoded strings. `IsCoRE L`: its complement is.
* `MIPClass ω L`: there is a computable map from strings to game descriptions (`GameData`,
  `def:game-description`) with value `1` in the model for `x ∈ L` and at most `1/2` for `x ∉ L`.
  `MIPStarComputable` is `MIPClass ValueModel.tensor` and `MIPCo` is `MIPClass ValueModel.commuting`.
  These are the *computable* versions of the classes, with games given as explicit
  descriptions. The paper's definition asks for a polynomial-time verifier (a sampler and a
  decider running in time polynomial in `|x|`); the class it defines is contained in this one,
  since a polynomial-time verifier is in particular a computable map to the finite game it
  describes (`MIPStar.toComputable`, `ClassMIPStarTab.lean`). The computable version is the
  one the Lean main statement uses (`HaltingGameValue.halting_reduces_to_gameValue`), and the
  inclusion in `RE` proved here for the larger class implies it for the smaller.
* `MIPClass.isRE`: `MIPClass ω ⊆ RE` when the value is r.e. from below (`ValueModel.LowerRE`),
  at the threshold `1/2`: under the promise, `x ∈ L ↔ val(G_x) > 1/2`. At `tensor`
  (`ValueModel.tensor_lowerRE`, from `lem:value-lower-approx`) this is `MIP* ⊆ RE`.
* `MIPClass.isCoRE`: `MIPClass ω ⊆ coRE` when the value is r.e. from above
  (`ValueModel.UpperRE`), at the threshold `1`: under the promise, `x ∉ L ↔ val(G_x) < 1`. At
  `commuting` (`ValueModel.commuting_upperRE`, `Tsirelson/UpperRE.lean`) this is
  `MIP^co ⊆ coRE`, the role Lin's proof gives to the NPA hierarchy (`Lin25`).
* `exists_semidecider_lt_quantumValue`: the `Prog` form — for a computable family of game
  descriptions, a well-scoped program of the ambient model halting exactly on the `x` with
  `p/q < val*(G_x)`; the hypothesis `hS` of `Cost.compressibility_criterion` for `B` the strings
  whose game has value at most `p/q`.
-/

namespace MIPRE

open HaltingGameValue (GameData)
open MIPRE.Cost

/-- **`def:re`.** A language is recursively enumerable if membership is the domain of a partial
computable function (Mathlib's `REPred`). -/
def IsRE (L : Set BitStr) : Prop := REPred (· ∈ L)

/-- **`def:core`.** A language is co-recursively enumerable if its complement is. -/
def IsCoRE (L : Set BitStr) : Prop := IsRE Lᶜ

theorem isCoRE_iff (L : Set BitStr) : IsCoRE L ↔ REPred (· ∉ L) := Iff.rfl

/-- **The class of a value model**, computable version (`def:mipstar-computable` at
`ValueModel.tensor`, `def:mipco` at `ValueModel.commuting`). A language `L` is in `MIPClass ω`
if there is a computable map from strings to game descriptions such that the game of `x` has
value `1` in the model when `x ∈ L` and at most `1/2` when `x ∉ L`. -/
def MIPClass (ω : ValueModel) (L : Set BitStr) : Prop :=
  ∃ g : BitStr → GameData, Computable g ∧
    ∀ x, (x ∈ L → ω.val (g x).game = 1) ∧ (x ∉ L → ω.val (g x).game ≤ 1 / 2)

/-- **`def:mipstar`**, computable version: `MIPClass` at the tensor-product value. -/
abbrev MIPStarComputable : Set BitStr → Prop := MIPClass .tensor

/-- **`def:mipco`**, computable version: `MIPClass` at the commuting-operator value. -/
abbrev MIPCo : Set BitStr → Prop := MIPClass .commuting

/-- Precomposition of an r.e. predicate with a computable function. -/
theorem REPred.comp' {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : REPred p)
    {g : α → β} (hg : Computable g) : REPred fun a => p (g a) :=
  Partrec.comp hp hg

/-- `lem:value-lower-approx` along a computable family of game descriptions: the `x` with
`p / q < val*(G_{g x})` form an r.e. set. -/
theorem rePred_lt_quantumValue_comp {α : Type*} [Primcodable α] {g : α → GameData}
    (hg : Computable g) (p q : ℕ) :
    REPred fun x => (p : ℝ) / q < quantumValue (g x).game :=
  REPred.comp' ValueApprox.rePred_lt_quantumValue (hg.pair (Computable.const (p, q)))

/-- **The tensor-product value is r.e. from below** (blueprint `lem:value-lower-approx`). -/
theorem ValueModel.tensor_lowerRE : ValueModel.tensor.LowerRE :=
  ValueApprox.rePred_lt_quantumValue

/-- A lower semidecider for the value along a computable family of game descriptions: the `x`
with `p / q < val(G_{g x})` form an r.e. set. -/
theorem ValueModel.LowerRE.comp {ω : ValueModel} (hlow : ω.LowerRE) {α : Type*} [Primcodable α]
    {g : α → GameData} (hg : Computable g) (p q : ℕ) :
    REPred fun x => (p : ℝ) / q < ω.val (g x).game :=
  REPred.comp' hlow (hg.pair (Computable.const (p, q)))

/-- An upper semidecider for the value along a computable family of game descriptions: the `x`
with `val(G_{g x}) < p / q` form an r.e. set. -/
theorem ValueModel.UpperRE.comp {ω : ValueModel} (hup : ω.UpperRE) {α : Type*} [Primcodable α]
    {g : α → GameData} (hg : Computable g) (p q : ℕ) :
    REPred fun x => ω.val (g x).game < (p : ℝ) / q :=
  REPred.comp' hup (hg.pair (Computable.const (p, q)))

/-- **`MIPClass ω ⊆ RE`** when the value is r.e. from below (the easy half of
`thm:mipstar-eq-re`): enumerate the witnesses of `val(G_x) > 1/2`. -/
theorem MIPClass.isRE {ω : ValueModel} (hlow : ω.LowerRE) {L : Set BitStr} (h : MIPClass ω L) :
    IsRE L := by
  obtain ⟨g, hg, hgap⟩ := h
  refine (hlow.comp hg 1 2).of_eq fun x => ?_
  simp only [Nat.cast_one, Nat.cast_ofNat]
  constructor
  · intro hlt
    by_contra hx
    exact absurd ((hgap x).2 hx) (not_le.2 hlt)
  · intro hx
    rw [(hgap x).1 hx]
    norm_num

/-- **`MIPClass ω ⊆ coRE`** when the value is r.e. from above (the easy half of
`thm:mipco-eq-core`): the complement of `L` is the preimage of the r.e. set of descriptions with
`val < 1` under the computable map. -/
theorem MIPClass.isCoRE {ω : ValueModel} (hup : ω.UpperRE) {L : Set BitStr}
    (h : MIPClass ω L) : IsCoRE L := by
  obtain ⟨g, hg, hgap⟩ := h
  refine (hup.comp hg 1 1).of_eq fun x => ?_
  simp only [Nat.cast_one, div_one]
  show _ ↔ x ∉ L
  constructor
  · intro hlt hx
    rw [(hgap x).1 hx] at hlt
    exact lt_irrefl _ hlt
  · intro hx
    have := (hgap x).2 hx
    linarith

/-- **`MIP* ⊆ RE`** (the easy half of `thm:mipstar-eq-re`): enumerate strategies of the game of
`x` and accept upon finding one of value greater than `1/2`. -/
theorem MIPStarComputable.isRE {L : Set BitStr} (h : MIPStarComputable L) : IsRE L :=
  MIPClass.isRE ValueModel.tensor_lowerRE h

/-- Recursive enumerability in the ambient model: a language is r.e. iff it is the halting set
of a well-scoped program on encoded strings. -/
theorem isRE_iff (L : Set BitStr) :
    IsRE L ↔ ∃ S : Prog, S.WellScoped 1 ∧ ∀ x : BitStr, Halts S (encode x) ↔ x ∈ L :=
  ⟨fun h => Cost.exists_semidecider h, fun ⟨S, _, hS⟩ => (Cost.rePred_halts S).of_eq hS⟩

/-- A language in `MIPClass ω`, for a value r.e. from below, is the halting set of a program of
the ambient model. -/
theorem MIPClass.exists_semidecider {ω : ValueModel} (hlow : ω.LowerRE) {L : Set BitStr}
    (h : MIPClass ω L) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ x : BitStr, Halts S (encode x) ↔ x ∈ L :=
  Cost.exists_semidecider (h.isRE hlow)

/-- The complement of a language in `MIPClass ω`, for a value r.e. from above, is the halting
set of a program of the ambient model. -/
theorem MIPClass.exists_cosemidecider {ω : ValueModel} (hup : ω.UpperRE) {L : Set BitStr}
    (h : MIPClass ω L) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ x : BitStr, Halts S (encode x) ↔ x ∉ L :=
  Cost.exists_semidecider (h.isCoRE hup)

/-- A language in `MIP*` is the halting set of a program of the ambient model. -/
theorem MIPStarComputable.exists_semidecider {L : Set BitStr} (h : MIPStarComputable L) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ x : BitStr, Halts S (encode x) ↔ x ∈ L :=
  MIPClass.exists_semidecider ValueModel.tensor_lowerRE h

/-- **The semidecider of the compressibility criterion.** For a computable family of game
descriptions and a threshold `p / q`, a well-scoped program halting on `encode x` exactly when
`p / q < val*(G_{g x})`: the hypothesis `hS` of `Cost.compressibility_criterion`, with `B` the
strings whose game has value at most `p / q`. -/
theorem exists_semidecider_lt_quantumValue {g : BitStr → GameData} (hg : Computable g)
    (p q : ℕ) :
    ∃ S : Prog, S.WellScoped 1 ∧
      ∀ x : BitStr, Halts S (encode x) ↔ (p : ℝ) / q < quantumValue (g x).game :=
  Cost.exists_semidecider (rePred_lt_quantumValue_comp hg p q)

end MIPRE

end

/- MIPRE.Foundations.Cost.BoundedEval -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Running a program under a cost budget, computably

`Machine.evalData` runs a program to completion and is only *partial* recursive; and
`Cost.evalWithin`, which reads off the result of a run within a budget, is `noncomputable` —
it picks a witness out of an existential with `Classical.choice`. Neither can be used to
*compute* anything, and the tabulation of a verifier's game (blueprint
`rem:compression-abstract`, item 3) has to compute: it runs the decider on every answer tuple
under the decider's own time bound and fills in an acceptance table.

`Machine.runForD p x k` is the computable version: iterate the machine's step function
`3 k` times from the initial configuration and read off the result if the configuration
reached is final. Three facts make it right:

* a derivation of cost `t` is a machine run of at most `3 t` steps
  (`Machine.eval_steps_count` — the free steps, entering a loop and returning to a `cons` or
  `let` frame, are each matched with a paid one), so the budget `3 k` is enough for every run
  of cost at most `k`;
* final configurations are fixed by the step function (`Machine.step_final`), so iterating
  past the end is harmless and no exact step count is needed;
* the step function is primitive recursive on the encoded configurations
  (`Machine.primrec_stepData`), so the whole is (`Machine.primrec_runForD`).

`runForD_eq_some` and `runs_of_runForD` are the two directions of its correctness, and
`runForD_isSome_iff` the decision procedure they add up to: **for a program that halts within
the budget on the input, whether it returns a given value is decidable**, which is what
boundedness buys the tabulation.
-/

namespace MIPRE.Cost

namespace Machine

/-- Finality of a configuration as a `Bool`, so that the budgeted run is a plain branch. -/
def isFinalB (d : Data) : Bool := decide (IsFinalD d)

@[simp] theorem isFinalB_iff (d : Data) : isFinalB d = true ↔ IsFinalD d := by
  simp [isFinalB]

theorem primrec_isFinalB : Primrec isFinalB := by
  obtain ⟨inst, h⟩ := primrec_isFinalD
  exact h.of_eq fun d => Bool.eq_iff_iff.2 (by simp [isFinalB])

/-- **Running `p` on `x` under a cost budget `k`**: iterate the step function `3 k` times and
read off the result if the configuration reached is final. Total and computable. -/
def runForD (pd x : Data) (k : ℕ) : Option Data :=
  let d := stepData^[3 * k] (initData pd x)
  if isFinalB d then some (resultD d) else none

theorem stepData_iterate (c : Cfg) (n : ℕ) : stepData^[n] c.toData = (step^[n] c).toData := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepData_toData, ih]

/-- **Completeness.** A run of cost at most the budget is found. -/
theorem runForD_eq_some {p : Prog} {x r : Data} {t k : ℕ} (h : p.Runs x r t) (hk : t ≤ k) :
    runForD (encode p) x k = some r := by
  obtain ⟨N, e, hs, hN⟩ := eval_steps_count h []
  obtain ⟨m, hm⟩ : ∃ m, 3 * k = m + N := ⟨3 * k - N, by omega⟩
  have hiter : step^[3 * k] (⟨.ev p, [x], []⟩ : Cfg) = ⟨.ret r, e, []⟩ := by
    rw [hm, Function.iterate_add_apply, hs.1, step_final]
  show (if isFinalB (stepData^[3 * k] (initData (encode p) x)) then _ else _) = _
  rw [show initData (encode p) x = (⟨.ev p, [x], []⟩ : Cfg).toData from initData_eq p x,
    stepData_iterate, hiter,
    if_pos ((isFinalB_iff _).2 ((isFinalD_toData _).2 ⟨r, e, rfl⟩)), resultD_toData]

/-- **Soundness.** Whatever is found is a genuine run. -/
theorem runs_of_runForD {p : Prog} {x r : Data} {k : ℕ} (h : runForD (encode p) x k = some r) :
    ∃ t, p.Runs x r t := by
  rw [show runForD (encode p) x k =
      if isFinalB (stepData^[3 * k] (initData (encode p) x))
        then some (resultD (stepData^[3 * k] (initData (encode p) x))) else none from rfl,
    show initData (encode p) x = (⟨.ev p, [x], []⟩ : Cfg).toData from initData_eq p x,
    stepData_iterate] at h
  by_cases hfin : isFinalB (step^[3 * k] (⟨.ev p, [x], []⟩ : Cfg)).toData = true
  · obtain ⟨r', e, he⟩ := (isFinalD_toData _).1 ((isFinalB_iff _).1 hfin)
    rw [if_pos hfin, he, resultD_toData] at h
    exact Option.some.inj h ▸ (halts_iff p x r').2 ⟨3 * k, e, he⟩
  · rw [if_neg hfin] at h
    exact absurd h (by simp)

/-- **The decision procedure.** For a program that halts within the budget, whether it returns
a given value is decidable. -/
theorem runForD_eq_some_iff {p : Prog} {x r : Data} {k : ℕ}
    (hb : HaltsWithin p x k) : runForD (encode p) x k = some r ↔ ∃ t, p.Runs x r t := by
  obtain ⟨r₀, t₀, ht₀, h₀⟩ := hb
  refine ⟨runs_of_runForD, fun ⟨t, h⟩ => ?_⟩
  obtain ⟨rfl, -⟩ := h₀.deterministic h
  exact runForD_eq_some h₀ ht₀

/-! ## Computability -/

theorem primrec_runForD : Primrec fun q : (Data × Data) × ℕ => runForD q.1.1 q.1.2 q.2 := by
  have hinit : Primrec fun q : (Data × Data) × ℕ => initData q.1.1 q.1.2 :=
    primrec_initData.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hiter : Primrec fun q : (Data × Data) × ℕ =>
      stepData^[3 * q.2] (initData q.1.1 q.1.2) :=
    Primrec.nat_iterate (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd) hinit
      (primrec_stepData.comp Primrec.snd).to₂
  have hfin : PrimrecPred fun q : (Data × Data) × ℕ =>
      isFinalB (stepData^[3 * q.2] (initData q.1.1 q.1.2)) = true :=
    ⟨inferInstance, (primrec_isFinalB.comp hiter).of_eq fun q => Bool.eq_iff_iff.2 (by simp)⟩
  exact Primrec.ite hfin (Primrec.option_some.comp (primrec_resultD.comp hiter))
    (Primrec.const none)

end Machine

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Descriptions -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Descriptions as bit strings: the postorder serialization of data

Blueprint `rem:compression-abstract`, item 1: the strings of the compressibility criterion are
*descriptions*, pairs `(λ, decider)` of a parameter and a decider program. This file fixes how
such a pair travels as a bit string.

A pair is data (`cons (encode λ) (encode decider)`), and data is serialized in **postorder**:
`nil ↦ 0`, `cons a b ↦ a · b · 1` (`Data.toBitsPost`). Postorder, rather than the preorder
`Data.toBits`, because it is read back by a *stack machine* (`Data.stackStep`): a `0` pushes
`nil`, a `1` pops two entries and pushes their pair. A loop of the ambient model can run a stack
machine on a bit string, whereas a recursive-descent reader would need recursion; the ambient
program is in `Halting/Lists.lean`, this file has the mathematics and the primitive recursive
versions.

* `Data.toBitsPost`, `Data.stackRun`, `Data.parse`: the serialization, the stack machine and
  the total reader (the top of the final stack, `nil` for an empty stack), with the round trip
  `Data.parse_toBitsPost`.
* `Data.normBin`: a total normalization of the parameter, the identity on canonical binary
  numerals (`encode n` for `n : ℕ`) and `nil` (`encode 0`) elsewhere; `Data.natOf` reads it.
  Every string thereby names a parameter and a decider (`descLam`, `descDecD`), and the
  wrapper decider of `Halting/Wrapper.lean` interprets the raw data the same way, so that no
  validity condition on strings is needed anywhere.

Each of these is also given in primitive recursive form, `Data.parse` and `Data.natOf` among
them, together with `Data.primrec_size`: the level at which the halting reduction runs is
`2 ^ (K + 1 + esize e)`, so the size of an encoding has to be computable.
-/

namespace MIPRE.Cost.Data

/-! ## Postorder serialization -/

/-- Postorder serialization of data: `nil ↦ 0`, `cons a b ↦ a · b · 1`. -/
def toBitsPost : Data → BitStr
  | nil => [false]
  | cons a b => a.toBitsPost ++ b.toBitsPost ++ [true]

@[simp] theorem length_toBitsPost (d : Data) : d.toBitsPost.length = d.size := by
  induction d with
  | nil => rfl
  | cons a b iha ihb =>
    simp only [toBitsPost, List.length_append, List.length_singleton, iha, ihb, size_cons]

/-- One step of the stack machine: a `0` pushes `nil`; a `1` pops `b` then `a` and pushes
`cons a b`, and does nothing on a stack with fewer than two entries. -/
def stackStep (s : List Data) (bit : Bool) : List Data :=
  if bit then
    if 2 ≤ s.length then cons (s.tail.head?.getD nil) (s.head?.getD nil) :: s.tail.tail else s
  else nil :: s

@[simp] theorem stackStep_false (s : List Data) : stackStep s false = nil :: s := rfl

@[simp] theorem stackStep_true_cons_cons (b a : Data) (s : List Data) :
    stackStep (b :: a :: s) true = cons a b :: s := by
  simp [stackStep]

/-- Running the stack machine over a bit string from a stack. -/
def stackRun (x : BitStr) (s : List Data) : List Data := x.foldl stackStep s

@[simp] theorem stackRun_nil (s : List Data) : stackRun [] s = s := rfl

@[simp] theorem stackRun_cons (bit : Bool) (x : BitStr) (s : List Data) :
    stackRun (bit :: x) s = stackRun x (stackStep s bit) := rfl

/-- The stack machine reads a serialization by pushing the datum. -/
theorem stackRun_toBitsPost (d : Data) (rest : BitStr) (s : List Data) :
    stackRun (d.toBitsPost ++ rest) s = stackRun rest (d :: s) := by
  induction d generalizing rest s with
  | nil => rfl
  | cons a b iha ihb =>
    simp only [toBitsPost, List.append_assoc, iha, ihb, List.singleton_append, stackRun_cons,
      stackStep_true_cons_cons]

/-- The total reader: the top of the final stack, `nil` for an empty stack. -/
def parse (x : BitStr) : Data := (stackRun x []).headD nil

@[simp] theorem parse_toBitsPost (d : Data) : parse d.toBitsPost = d := by
  have := stackRun_toBitsPost d [] []
  simp only [List.append_nil, stackRun_nil] at this
  simp [parse, this]

/-! ## Primitive recursiveness -/

theorem primrec_stackStep : Primrec₂ stackStep := by
  have hlen : PrimrecPred fun p : List Data × Bool => 2 ≤ p.1.length :=
    Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.fst)
  have hhead : Primrec fun p : List Data × Bool => p.1.head?.getD nil :=
    Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) (Primrec.const nil)
  have htail : Primrec fun p : List Data × Bool => p.1.tail := Primrec.list_tail.comp Primrec.fst
  have hhead2 : Primrec fun p : List Data × Bool => p.1.tail.head?.getD nil :=
    Primrec.option_getD.comp (Primrec.list_head?.comp htail) (Primrec.const nil)
  have htail2 : Primrec fun p : List Data × Bool => p.1.tail.tail := Primrec.list_tail.comp htail
  have hpush : Primrec fun p : List Data × Bool =>
      cons (p.1.tail.head?.getD nil) (p.1.head?.getD nil) :: p.1.tail.tail :=
    Primrec.list_cons.comp (primrec_cons.comp hhead2 hhead) htail2
  have hnil : Primrec fun p : List Data × Bool => (nil : Data) :: p.1 :=
    Primrec.list_cons.comp (Primrec.const nil) Primrec.fst
  exact (Primrec.cond Primrec.snd (Primrec.ite hlen hpush Primrec.fst) hnil).of_eq fun p => by
    obtain ⟨s, bit⟩ := p
    cases bit <;> simp [stackStep]

theorem primrec_parse : Primrec parse := by
  have h : Primrec fun x : BitStr => stackRun x [] :=
    (Primrec.list_foldl Primrec.id (Primrec.const []) (primrec_stackStep.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => rfl
  exact (Primrec.option_getD.comp (Primrec.list_head?.comp h) (Primrec.const nil)).of_eq fun x => by
    simp [parse, List.headD_eq_head?_getD]

/-! ## The parameter: canonical binary numerals -/

/-- A datum is a bit: `nil` or `cons nil nil`. -/
def isBit : Data → Bool
  | nil => true
  | cons nil nil => true
  | _ => false

@[simp] theorem isBit_ofBool (b : Bool) : isBit (ofBool b) = true := by cases b <;> rfl

theorem isBit_iff (d : Data) : isBit d = true ↔ ∃ b, d = ofBool b := by
  rcases d with _ | ⟨_ | ⟨a, b⟩, _ | ⟨c, e⟩⟩ <;> simp [isBit, ofBool]

/-- A datum is a canonical binary numeral: a list of bits, empty or ending in `true`. -/
def isCanonBin (d : Data) : Bool :=
  match (decode d : Option BitStr) with
  | some l => l = [] ∨ l.getLast? = some true
  | none => false

/-- Decoding a bit string succeeds only on its encoding. -/
theorem encode_of_decode_bitStr {d : Data} {l : BitStr}
    (h : (decode d : Option BitStr) = some l) : (encode l : Data) = d := by
  induction d generalizing l with
  | nil =>
    simp only [SizedEncoding.decode, toList?, Option.some.injEq] at h
    subst h; rfl
  | cons a b _ ihb =>
    change toList? toBool? (cons a b) = some l at h
    change ∀ {l : BitStr}, toList? toBool? b = some l → encode l = b at ihb
    simp only [toList?] at h
    rw [toBool?_eq] at h
    split_ifs at h with ha ha'
    · subst ha
      rcases hb : toList? toBool? b with _ | l'
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp at h
        subst h
        change cons (ofBool _) (encode l') = _
        rw [ihb hb]; rfl
    · subst ha'
      rcases hb : toList? toBool? b with _ | l'
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp at h
        subst h
        change cons (ofBool _) (encode l') = _
        rw [ihb hb]; rfl
    · simp at h

/-- `Nat.bits` is canonical: empty or ending in `true`. -/
theorem bits_getLast (n : ℕ) : n.bits = [] ∨ n.bits.getLast? = some true := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    right
    rcases ih with h | h
    · have hn0 : n = 0 := by
        have := Nat.foldr_bit_bits n
        rw [h] at this
        simpa using this.symm
      rw [h, hn hn0]
      rfl
    · rcases hb : n.bits with _ | ⟨c, l⟩
      · rw [hb] at h; simp at h
      · rw [hb] at h
        rw [List.getLast?_cons_cons]
        exact h

theorem isCanonBin_encode (n : ℕ) : isCanonBin (encode n) = true := by
  simp only [isCanonBin]
  show (match (decode (encode n.bits) : Option BitStr) with
    | some l => decide (l = [] ∨ l.getLast? = some true)
    | none => false) = true
  rw [SizedEncoding.decode_encode]
  simpa using bits_getLast n

/-- A canonical bit string is the binary expansion of the number it denotes. -/
theorem bits_foldr_of_canon (l : BitStr) (hl : l = [] ∨ l.getLast? = some true) :
    (l.foldr Nat.bit 0).bits = l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases hl with h | h
    · cases h
    · have hl' : l = [] ∨ l.getLast? = some true := by
        rcases l with _ | ⟨c, l⟩
        · exact Or.inl rfl
        · right; rw [List.getLast?_cons_cons] at h; exact h
      have h0 : l.foldr Nat.bit 0 = 0 → b = true := by
        intro hzero
        rcases hl' with hnil | hlast
        · subst hnil
          simpa using h
        · exfalso
          have := ih (Or.inr hlast)
          rw [hzero, Nat.zero_bits] at this
          rw [← this] at hlast
          simp at hlast
      rw [List.foldr_cons, Nat.bits_append_bit _ _ h0, ih hl']

/-- Total normalization of a parameter: canonical binary numerals are kept, everything else
reads as `0`. -/
def normBin (d : Data) : Data := if isCanonBin d then d else nil

/-- The parameter a datum denotes, after normalization. -/
def natOf (d : Data) : ℕ := ((decode (normBin d) : Option ℕ)).getD 0

@[simp] theorem normBin_encode (n : ℕ) : normBin (encode n) = encode n := by
  simp [normBin, isCanonBin_encode]

@[simp] theorem natOf_encode (n : ℕ) : natOf (encode n) = n := by
  simp [natOf, SizedEncoding.decode_encode]

/-- The normalized parameter is the encoding of the number it denotes. -/
theorem encode_natOf (d : Data) : (encode (natOf d) : Data) = normBin d := by
  unfold natOf normBin
  split_ifs with h
  · unfold isCanonBin at h
    rcases hdec : (decode d : Option BitStr) with _ | l
    · rw [hdec] at h; simp at h
    · rw [hdec] at h
      have hl : l = [] ∨ l.getLast? = some true := by simpa using h
      have hdn : (decode d : Option ℕ) = some (l.foldr Nat.bit 0) := by
        show ((decode d : Option BitStr).map fun l => l.foldr Nat.bit 0) = _
        rw [hdec]; rfl
      rw [hdn, Option.getD_some]
      show encode (l.foldr Nat.bit 0).bits = d
      rw [bits_foldr_of_canon l hl]
      exact encode_of_decode_bitStr hdec
  · rfl

/-! ## How large a parameter a short string can denote

The bound a string of length `L` places on the number it denotes. Obligation O4 of the
halting reduction needs it: the answer budget the classes are read with at level `n` grows
with the described string's own compression parameter (`MIPRE.Halting.ansBound`), while the
compression theorem's completeness clause supplies strategies at a budget fixed by the
compressor's output, so the two can only be related through a bound on that parameter. -/

/-- Normalization does not grow a datum: it is either the datum or `nil`. -/
theorem size_normBin_le (d : Data) : (normBin d).size ≤ d.size := by
  unfold normBin
  split
  · exact le_rfl
  · have := d.size_pos
    simp only [size_nil]
    omega

/-- **A datum denotes a number smaller than `2` to its size.** Through
`encode_natOf`, the normalized datum *is* the binary encoding of the number it denotes, so
the number has at most `d.size` binary digits. -/
theorem natOf_lt (d : Data) : natOf d < 2 ^ d.size := by
  refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.size (natOf d) ≤ esize (natOf d) := size_le_esize_nat _
    _ = (normBin d).size := by
        show (encode (natOf d) : Data).size = _
        rw [encode_natOf]
    _ ≤ d.size := size_normBin_le d

/-- One step of the stack machine adds at most one to the total size on the stack: a `0`
pushes `nil`, and a `1` replaces two entries by one node above them. -/
theorem size_sum_stackStep_le (s : List Data) (bit : Bool) :
    ((stackStep s bit).map size).sum ≤ (s.map size).sum + 1 := by
  cases bit
  · simp only [stackStep_false, List.map_cons, List.sum_cons, size_nil]
    omega
  · by_cases h : 2 ≤ s.length
    · obtain ⟨b, a, t, rfl⟩ : ∃ b a t, s = b :: a :: t := by
        match s with
        | [] => simp at h
        | [_] => simp at h
        | b :: a :: t => exact ⟨b, a, t, rfl⟩
      simp only [stackStep_true_cons_cons, List.map_cons, List.sum_cons, size_cons]
      omega
    · simp [stackStep, h]

/-- So the whole run adds at most the length of the string. -/
theorem size_sum_stackRun_le (x : BitStr) (s : List Data) :
    ((stackRun x s).map size).sum ≤ (s.map size).sum + x.length := by
  induction x generalizing s with
  | nil => simp
  | cons bit x ih =>
    rw [stackRun_cons]
    have h1 := ih (stackStep s bit)
    have h2 := size_sum_stackStep_le s bit
    simp only [List.length_cons]
    omega

/-- **What a string of length `L` can parse to**: a datum of size at most `L`, or `nil` when
the run leaves the stack empty. -/
theorem size_parse_le (x : BitStr) : (parse x).size ≤ max 1 x.length := by
  have h := size_sum_stackRun_le x []
  simp only [List.map_nil, List.sum_nil, Nat.zero_add] at h
  unfold parse
  rcases hs : stackRun x [] with _ | ⟨d, t⟩
  · simp
  · rw [hs] at h
    simp only [List.map_cons, List.sum_cons] at h
    simp only [List.headD_cons]
    exact le_max_of_le_right (by omega)

theorem primrec_isCanonBin : Primrec isCanonBin := by
  have hA : PrimrecPred fun l : BitStr => l = [] :=
    PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const [])
  obtain ⟨instB, hB⟩ : PrimrecPred fun l : BitStr => l.reverse.head? = some true :=
    PrimrecRel.comp Primrec.eq (Primrec.list_head?.comp Primrec.list_reverse)
      (Primrec.const (some true))
  have h1 : Primrec fun l : BitStr => decide (l = [] ∨ l.getLast? = some true) := by
    refine (Primrec.ite hA (Primrec.const true) hB).of_eq fun l => ?_
    by_cases h : l = [] <;> by_cases h2 : l.getLast? = some true <;>
      simp [h, h2, List.head?_reverse]
  refine (Primrec.option_casesOn primrec_decode_bitStr (Primrec.const false)
    (h1.comp Primrec.snd).to₂).of_eq fun d => ?_
  simp only [isCanonBin]
  cases (decode d : Option BitStr) <;> rfl

theorem primrec_normBin : Primrec normBin := by
  have hc : PrimrecPred fun d : Data => isCanonBin d = true :=
    ⟨inferInstance, primrec_isCanonBin.of_eq fun d => by cases h : isCanonBin d <;> simp [h]⟩
  exact (Primrec.ite hc Primrec.id (Primrec.const nil)).of_eq fun d => rfl

theorem primrec_decode_nat : Primrec fun d : Data => (decode d : Option ℕ) := by
  have hbit : Primrec₂ fun (b : Bool) (n : ℕ) => Nat.bit b n := by
    refine (Primrec.cond Primrec.fst
      (Primrec.succ.comp (Primrec.nat_double.comp Primrec.snd))
      (Primrec.nat_double.comp Primrec.snd)).of_eq fun p => ?_
    obtain ⟨b, n⟩ := p
    cases b <;> simp [Nat.bit]
  have hfold : Primrec fun l : BitStr => l.foldr Nat.bit 0 :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (hbit.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun l => rfl
  exact (Primrec.option_map primrec_decode_bitStr (hfold.comp Primrec.snd).to₂).of_eq fun d => rfl

theorem primrec_natOf : Primrec natOf :=
  Primrec.option_getD.comp (primrec_decode_nat.comp primrec_normBin) (Primrec.const 0)

/-! ## The size of data -/

/-- The size of data is a tree recursion. -/
theorem size_eq_recD (d : Data) : d.size = recD 1 (fun _ _ ra rb => ra + rb + 1) d := by
  induction d with
  | nil => rfl
  | cons a b iha ihb => rw [size_cons, recD_cons, iha, ihb]

/-- The size of data is primitive recursive, hence so is `esize` of anything whose encoding
is: `Cost.esize a = (encode a).size`. The halting reduction needs it for the level
`2 ^ (K + 1 + esize e)` at which the recursion runs. -/
theorem primrec_size : Primrec Data.size :=
  (primrec_recD 1 _ (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.const 1))).of_eq fun d => (size_eq_recD d).symm

end MIPRE.Cost.Data

end

/- MIPRE.Foundations.Halting.CostBudget -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Deciding a cost budget

`Machine.runForD` runs a program for a *step* budget, and that is all the tabulation of a game
needs: a program obeying a time bound halts, so one long-enough run settles what it returns.
Obligation **O3** needs the other question — whether a program halts *within a given cost* —
and needs it both ways, because `Obligations.sem_spec` is an equivalence: the semidecider has
to halt on every string whose verifier violates its time bound, and on no other.

That question is not answered by a step budget. A derivation of cost `t` takes at most `3 t`
machine steps (`Machine.eval_steps_count`), but a step is not a unit of cost: reading a
variable or a constant is charged the size of the value (`Machine.stepCost`), so a run of
`3 k` steps can cost far more than `k`, and `runForD` returning a value says only that the
program halted — not that it halted in budget.

So this file carries the cost along the run. `Machine.stepCostD` is `Machine.stepCost` on
encoded configurations — the same seven program tags and four frame tags that
`Machine.stepEv` and `Machine.stepRet` dispatch on — and `Machine.costStep` is the step
function paired with the running total. Then

* `Machine.evalForCostD p x k` iterates it `3 k + 1` times and returns the result only if the
  configuration reached is final *and* the accumulated cost is at most `k`;
* `Machine.haltsWithin_iff_evalForCostD` is its correctness, in both directions: the budget
  `3 k + 1` is enough for every run of cost at most `k` (`eval_steps_count`), and the cost the
  iteration accumulates at a final configuration is the cost of the derivation that reached it
  (`eval_of_steps`, with `costSum_final` absorbing the steps after the end);
* `Machine.primrec_haltsWithinB` and `Cost.decidableHaltsWithin` are what comes out:
  **`Prog.HaltsWithin` is a primitive recursive predicate of the program, the input and the
  budget**, hence decidable. This is the `noncomputable` `Cost.evalWithin` made computable,
  as `runForD` is for `Machine.evalData`.

The file lives under `Halting/` only because it needs `Data.primrec_size`, which
`Halting/Descriptions.lean` proves; nothing in it knows about verifiers or descriptions.
-/

namespace MIPRE.Cost

namespace Machine

/-! ## The cost charged at a step, on encoded configurations -/

/-- The cost charged at an "evaluate `p`" step with environment `env`: the tags are those of
`Prog.toData`, so `0` is `var` (charged the size of the value read), `5` is `loop` (free, its
rules being charged when the body's value is dispatched), `6` and above are `const` (charged
the size of the constant), and `1`–`4` are the remaining rules, each charged one. -/
def stepCostEvD (p env : Data) : ℕ :=
  if Data.unaryToNat p.left = 0 then (Data.getList env (Data.unaryToNat p.right)).size + 1
  else if Data.unaryToNat p.left = 5 then 0
  else if Data.unaryToNat p.left ≤ 5 then 1
  else p.right.size

/-- The cost charged at a "return" step: one when the frame on top is a `loop1` (tag `3`), and
nothing otherwise — in particular nothing at a final configuration, whose stack is empty. -/
def stepCostRetD (kont : Data) : ℕ :=
  if kont = .nil then 0
  else if Data.unaryToNat kont.left.left = 3 then 1
  else 0

/-- `Machine.stepCost` on encoded configurations. -/
def stepCostD (d : Data) : ℕ :=
  if d.left.left = .nil then stepCostEvD d.left.right d.right.left
  else stepCostRetD d.right.right

theorem stepCostD_toData (c : Cfg) : stepCostD c.toData = stepCost c := by
  obtain ⟨ctrl, env, kont⟩ := c
  cases ctrl with
  | ev p =>
    cases p with
    | var i => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData,
        Data.getList_list, stepCost]
    | nil => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData, stepCost]
    | const d => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData, stepCost]
    | cons h t => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData, stepCost]
    | elim i n c => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData,
        stepCost]
    | let_ e b => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData, stepCost]
    | loop b => simp [stepCostD, Cfg.toData, Ctrl.toData, evD, stepCostEvD, Prog.toData, stepCost]
  | ret v =>
    cases kont with
    | nil => simp [stepCostD, Cfg.toData, Ctrl.toData, retD, stepCostRetD, stepCost]
    | cons f rest =>
      cases f with
      | cons1 t e => simp [stepCostD, Cfg.toData, Ctrl.toData, retD, stepCostRetD, Frame.toData,
          stepCost]
      | cons2 a => simp [stepCostD, Cfg.toData, Ctrl.toData, retD, stepCostRetD, Frame.toData,
          stepCost]
      | let1 b e => simp [stepCostD, Cfg.toData, Ctrl.toData, retD, stepCostRetD, Frame.toData,
          stepCost]
      | loop1 b e => simp [stepCostD, Cfg.toData, Ctrl.toData, retD, stepCostRetD, Frame.toData,
          stepCost]

open Primrec in
theorem primrec_stepCostEv : Primrec fun q : Data × Data => stepCostEvD q.1 q.2 := by
  have htag : Primrec fun q : Data × Data => Data.unaryToNat q.1.left := primrec_tag.comp fst
  have heq : ∀ n : ℕ, PrimrecPred fun q : Data × Data => Data.unaryToNat q.1.left = n :=
    fun n => PrimrecRel.comp Primrec.eq htag (const n)
  have hle : PrimrecPred fun q : Data × Data => Data.unaryToNat q.1.left ≤ 5 :=
    PrimrecRel.comp Primrec.nat_le htag (const 5)
  have hvar : Primrec fun q : Data × Data =>
      (Data.getList q.2 (Data.unaryToNat q.1.right)).size + 1 :=
    Primrec.succ.comp (Data.primrec_size.comp
      (Data.primrec_getList.comp snd (Data.primrec_unaryToNat.comp (Data.primrec_right.comp fst))))
  exact Primrec.ite (heq 0) hvar (Primrec.ite (heq 5) (const 0) (Primrec.ite hle (const 1)
    (Data.primrec_size.comp (Data.primrec_right.comp fst))))

open Primrec in
theorem primrec_stepCostRet : Primrec stepCostRetD := by
  have hnil : PrimrecPred fun d : Data => d = Data.nil :=
    PrimrecRel.comp Primrec.eq Primrec.id (const Data.nil)
  have htag : Primrec fun d : Data => Data.unaryToNat d.left.left :=
    Data.primrec_unaryToNat.comp (Data.primrec_left.comp Data.primrec_left)
  have heq : PrimrecPred fun d : Data => Data.unaryToNat d.left.left = 3 :=
    PrimrecRel.comp Primrec.eq htag (const 3)
  exact Primrec.ite hnil (const 0) (Primrec.ite heq (const 1) (const 0))

open Primrec in
theorem primrec_stepCostD : Primrec stepCostD := by
  have hnil : PrimrecPred fun d : Data => d.left.left = Data.nil :=
    PrimrecRel.comp Primrec.eq (Data.primrec_left.comp Data.primrec_left) (const Data.nil)
  exact Primrec.ite hnil
    (primrec_stepCostEv.comp ((Data.primrec_right.comp Data.primrec_left).pair
      (Data.primrec_left.comp Data.primrec_right)))
    (primrec_stepCostRet.comp (Data.primrec_right.comp Data.primrec_right))

/-! ## The run with its accumulated cost -/

/-- One step of the machine, carrying the cost accumulated so far. -/
def costStep (q : Data × ℕ) : Data × ℕ := (stepData q.1, q.2 + stepCostD q.1)

open Primrec in
theorem primrec_costStep : Primrec costStep :=
  (primrec_stepData.comp fst).pair (Primrec.nat_add.comp snd (primrec_stepCostD.comp fst))

theorem costStep_iterate (c : Cfg) (s n : ℕ) :
    costStep^[n] (c.toData, s) = ((step^[n] c).toData, s + costSum c n) := by
  induction n generalizing c s with
  | zero => simp [costSum]
  | succ n ih =>
    rw [Function.iterate_succ_apply, show costStep (c.toData, s) = ((step c).toData,
      s + stepCost c) from by rw [costStep, stepData_toData, stepCostD_toData], ih,
      Function.iterate_succ_apply, costSum, Nat.add_assoc]

/-- The configuration reached after `3 k + 1` cost-carrying steps, with the cost accumulated
along the way. -/
def costRun (pd x : Data) (k : ℕ) : Data × ℕ := costStep^[3 * k + 1] (initData pd x, 0)

theorem costRun_eq (p : Prog) (x : Data) (k : ℕ) :
    costRun (encode p) x k =
      ((step^[3 * k + 1] (⟨.ev p, [x], []⟩ : Cfg)).toData,
        costSum (⟨.ev p, [x], []⟩ : Cfg) (3 * k + 1)) := by
  rw [costRun, show initData (encode p) x = (⟨.ev p, [x], []⟩ : Cfg).toData from initData_eq p x,
    costStep_iterate, Nat.zero_add]

/-- **Running `p` on `x` under a cost budget `k`**: iterate the cost-carrying step `3 k + 1`
times and read off the result if the configuration reached is final and the accumulated cost is
within the budget. Total and primitive recursive. -/
def evalForCostD (pd x : Data) (k : ℕ) : Option Data :=
  if isFinalB (costRun pd x k).1 ∧ (costRun pd x k).2 ≤ k
    then some (resultD (costRun pd x k).1) else none

/-- **Completeness.** A run of cost at most the budget is found. -/
theorem evalForCostD_eq_some {p : Prog} {x r : Data} {t k : ℕ} (h : p.Runs x r t) (hk : t ≤ k) :
    evalForCostD (encode p) x k = some r := by
  obtain ⟨N, e, hs, hN⟩ := eval_steps_count h []
  obtain ⟨m, hm⟩ : ∃ m, 3 * k + 1 = m + N := ⟨3 * k + 1 - N, by omega⟩
  have hm' : 3 * k + 1 = N + m := by omega
  have hfin : step^[3 * k + 1] (⟨.ev p, [x], []⟩ : Cfg) = ⟨.ret r, e, []⟩ := by
    rw [hm, Function.iterate_add_apply, hs.1, step_final]
  have hcost : costSum (⟨.ev p, [x], []⟩ : Cfg) (3 * k + 1) = t := by
    rw [hm', costSum_add, hs.1, hs.2, costSum_final, Nat.add_zero]
  rw [evalForCostD, costRun_eq, hfin, hcost]
  rw [if_pos ⟨(isFinalB_iff _).2 ((isFinalD_toData _).2 ⟨r, e, rfl⟩), hk⟩, resultD_toData]

/-- **Soundness.** Whatever is found is a genuine run of cost at most the budget. -/
theorem haltsWithin_of_evalForCostD {p : Prog} {x r : Data} {k : ℕ}
    (h : evalForCostD (encode p) x k = some r) : HaltsWithin p x k := by
  rw [evalForCostD, costRun_eq] at h
  by_cases hc : isFinalB (step^[3 * k + 1] (⟨.ev p, [x], []⟩ : Cfg)).toData = true ∧
      costSum (⟨.ev p, [x], []⟩ : Cfg) (3 * k + 1) ≤ k
  · obtain ⟨r', e', he⟩ := (isFinalD_toData _).1 ((isFinalB_iff _).1 hc.1)
    obtain ⟨r'', t, M, e'', N', hN, hev, hst⟩ := eval_of_steps (3 * k + 1) p [x] [] r' e' he
    have hcost : costSum (⟨.ev p, [x], []⟩ : Cfg) (3 * k + 1) = t := by
      rw [hN, costSum_add, hst.1, hst.2, costSum_final, Nat.add_zero]
    exact ⟨r'', t, by omega, hev⟩
  · rw [if_neg hc] at h
    exact absurd h (by simp)

/-- **The decision procedure.** Halting within a cost budget is exactly what the cost-carrying
iteration reports. -/
theorem haltsWithin_iff_evalForCostD (p : Prog) (x : Data) (k : ℕ) :
    HaltsWithin p x k ↔ (evalForCostD (encode p) x k).isSome := by
  refine ⟨fun ⟨r, t, ht, h⟩ => ?_, fun h => ?_⟩
  · rw [evalForCostD_eq_some h ht]; rfl
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
    exact haltsWithin_of_evalForCostD hr

/-! ## Computability -/

open Primrec in
theorem primrec_costRun : Primrec fun q : (Data × Data) × ℕ => costRun q.1.1 q.1.2 q.2 := by
  have hinit : Primrec fun q : (Data × Data) × ℕ => ((initData q.1.1 q.1.2 : Data), (0 : ℕ)) :=
    (primrec_initData.comp (fst.comp fst) (snd.comp fst)).pair (const 0)
  exact Primrec.nat_iterate (Primrec.succ.comp (Primrec.nat_mul.comp (const 3) snd)) hinit
    (primrec_costStep.comp snd).to₂

open Primrec in
theorem primrec_evalForCostD :
    Primrec fun q : (Data × Data) × ℕ => evalForCostD q.1.1 q.1.2 q.2 := by
  have hcfg : Primrec fun q : (Data × Data) × ℕ => (costRun q.1.1 q.1.2 q.2).1 :=
    fst.comp primrec_costRun
  have hcost : Primrec fun q : (Data × Data) × ℕ => (costRun q.1.1 q.1.2 q.2).2 :=
    snd.comp primrec_costRun
  have hcond : PrimrecPred fun q : (Data × Data) × ℕ =>
      isFinalB (costRun q.1.1 q.1.2 q.2).1 = true ∧ (costRun q.1.1 q.1.2 q.2).2 ≤ q.2 :=
    PrimrecPred.and
      ⟨inferInstance, (primrec_isFinalB.comp hcfg).of_eq fun q => Bool.eq_iff_iff.2 (by simp)⟩
      (PrimrecRel.comp Primrec.nat_le hcost snd)
  exact Primrec.ite hcond (Primrec.option_some.comp (primrec_resultD.comp hcfg)) (const none)

/-- Halting within a cost budget, as a `Bool`. -/
def haltsWithinB (pd x : Data) (k : ℕ) : Bool := (evalForCostD pd x k).isSome

theorem primrec_haltsWithinB :
    Primrec fun q : (Data × Data) × ℕ => haltsWithinB q.1.1 q.1.2 q.2 :=
  Primrec.option_isSome.comp primrec_evalForCostD

theorem haltsWithinB_iff (p : Prog) (x : Data) (k : ℕ) :
    haltsWithinB (encode p) x k = true ↔ HaltsWithin p x k :=
  (haltsWithin_iff_evalForCostD p x k).symm

end Machine

/-- **Halting within a cost budget is decidable.** -/
instance decidableHaltsWithin (p : Prog) (x : Data) (k : ℕ) : Decidable (HaltsWithin p x k) :=
  decidable_of_iff _ (Machine.haltsWithinB_iff p x k)

end MIPRE.Cost

end

/- MIPRE.Foundations.GapCompression -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Gap-preserving compression, as a hypothesis

Blueprint `thm:compression` (paper `recursive.tex`, `thm:compression`; ledger nodes `1.5`,
`1.5.7`) and `lem:compress-sampler-indep` (node `1.5.1`), stated as the data a compression
procedure provides: the structure `GapCompression`. Its inhabitation is the theorem, to be
proved by the chain introspection → oracularization → answer reduction → repetition of
chapter 6 of the blueprint; nothing here proves it. The halting reduction (`thm:halting`)
consumes an instance through the per-level compressibility criterion
(`MIPRE.Cost.compressibility_criterion_levels`, blueprint `rem:compression-abstract`).

The reading of the paper's statement in the vocabulary of `MIPRE.Verifier`:

* `Compress` is a polynomial-time function of the pair of programs `(S̄, D̄)` of the input
  verifier and of `λ`, returning the program of the compressed decider. The compressed sampler
  `S^compr_λ` depends only on `λ`, is a valid 7-level sampler for every `λ`, and its program is
  computable from `λ` in time polynomial in the length of `λ` (the paper's `polylog(λ)`).
* On every input, well-formed or not, the output is a normal form verifier: `output` packages
  the compressed sampler and decider as a `Verifier 7`. Its sampler and decider run within
  `bound (n + λ)` at index `n`, at the degree `deg` in the size of the input that
  `TimeBoundAt` carries, the paper's `poly(n, λ)`; the compressed sampler has dimension at most `bound (n + λ)`, the
  paper's `s(n) ≤ TIME_S(n)`; and the compressed decider accepts no answer longer than
  `bound (n + λ)` (`output_rejects_long`), the property of the paper's repeated decider that
  its amended proof of `lem:dhalt-values` relies on — it accepts only after fully parsing the
  answers, so an answer longer than its time bound forces a timeout. In the ambient model,
  where the running time scales with the input, this is a demand on the construction (an
  explicit length check), recorded as a field.
* For a `λ`-bounded 7-level input `V`, at every `n ≥ C₀` and with `N = 2 ^ n`: a value-`1`
  PCC strategy for `V_N` yields one for `V^compr_n` (completeness), and `val*(V_N) ≤ 1/2`
  implies `val*(V^compr_n) ≤ 1/2` (soundness, in value form).

Answer alphabets: `V_N` is taken with answers of length at most `N ^ λ`, the bound that
`λ`-boundedness puts on the running time of its decider, and `V^compr_n` with answers of
length at most `bound (n + λ)`, the bound on the running time of the compressed decider,
beyond which it rejects (`output_rejects_long`), so that by `Verifier.valStar_eq_of_rejects`
its value is the same with any larger alphabet; the paper's alphabets are cut at the exact
running times, which are not functions of the verifier in this formalization (see
`Verifier.game`). The level count is `7`, the blueprint's (direct repetition); the paper's is
`9`, with anchoring.
-/

namespace MIPRE

open Cost

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- **`𝒱_n` on the doubled question set.** Alice is asked `(false, x)`, Bob `(true, y)`; every
other pair carries no weight and is rejected (`MIPRE.Game.doubled`). A synchronous game for
*every* verifier, with no hypothesis on the decider, because the distribution puts no weight on
the diagonal. -/
noncomputable def doubledGame (n T : ℕ) : SynchronousGame (Bool × V.Questions n) (Answers T) :=
  (V.game n T).doubled

/-- **The doubled game has the value it doubles**, with no synchronicity hypothesis. -/
theorem quantumValue_doubledGame (n T : ℕ) :
    quantumValue (V.doubledGame n T).toGame = V.valStar n T :=
  quantumValue_doubled (V.game n T)

/-- `𝒱_n`, with answers of length at most `T`, has a value-`1` PCC strategy: some PCC
synchronous strategy (blueprint `def:pcc`) for the game on the doubled question set wins it
with certainty — a single family of projective measurements, played by both players, commuting
on the support of the question distribution.

Read on the doubled game rather than on `𝒱_n` itself (issue #77): a synchronous game has to
reject unequal answers to equal questions, which is a property of the *decider*
(`IsSynchronousAt`) that the paper's completeness clause does not supply and the paper does not
state — there, synchronous is a property of a strategy — while the doubled game is synchronous
for every verifier. What the paper's clause supplies, identical measurement operators for the
two players commuting on the support, is exactly a PCC strategy of the doubled game. -/
def HasPerfectPCC (n T : ℕ) : Prop :=
  ∃ S : SyncStrategy (V.doubledGame n T), S.IsPCC ∧ S.value = 1

end Verifier

/-- **Gap-preserving compression** (blueprint `thm:compression`): the data of a compression
procedure together with the guarantees of the theorem. An instance of this structure is the
theorem; the pipeline of chapter 6 is its proof. -/
structure GapCompression where
  /-- The universal constant `C₀` above which the guarantees hold. -/
  C₀ : ℕ
  /-- The compressed sampler `S^compr_λ`, depending only on `λ`
  (blueprint `lem:compress-sampler-indep`). -/
  sampler : ℕ → CL.Sampler 7
  /-- Its program is computable from `λ`, in time polynomial in the length of `λ`
  (the paper's `ComputeSampler`). -/
  samplerProg : PolyTimeFun ℕ Prog
  samplerProg_eq : ∀ lam : ℕ, samplerProg lam = (sampler lam).prog
  /-- `Compress`: from the programs of a verifier and `λ`, the program of the compressed
  decider, in polynomial time. -/
  compress : PolyTimeFun ((Prog × Prog) × ℕ) Prog
  /-- The output on any input is a normal form verifier, with the compressed sampler and the
  compressed decider. -/
  output : Prog × Prog → ℕ → Verifier 7
  output_sampler : ∀ (V : Prog × Prog) (lam : ℕ), (output V lam).sampler = sampler lam
  output_decider : ∀ (V : Prog × Prog) (lam : ℕ), (output V lam).decider.prog = compress (V, lam)
  /-- The polynomial `poly(n, λ)` bounding the running times of the output at index `n`, the
  dimension of the compressed sampler, and the length of the answers the compressed decider
  can accept. -/
  bound : Polynomial ℕ
  /-- The degree, in the size of the input, of the running times of the output: a universal
  constant of the construction (see the module docstring of `MIPRE.Foundations.Verifier`). -/
  deg : ℕ
  sampler_time : ∀ lam n : ℕ, (sampler lam).TimeBoundAt n (bound.eval (n + lam)) deg
  /-- `s(n) ≤ poly(n, λ)` for the compressed sampler (in the paper, from its running time). -/
  sampler_dim : ∀ lam n : ℕ, (sampler lam).dim n ≤ bound.eval (n + lam)
  decider_time : ∀ (V : Prog × Prog) (lam n : ℕ),
    (output V lam).decider.TimeBoundAt n (bound.eval (n + lam)) deg
  /-- The compressed decider accepts no answer longer than its time bound: the paper's
  repeated decider accepts only after fully parsing the answers. -/
  output_rejects_long : ∀ (V : Prog × Prog) (lam n : ℕ) (x y a b : BitStr),
    bound.eval (n + lam) < a.length ∨ bound.eval (n + lam) < b.length →
      ¬ (output V lam).decider.Accepts n x y a b
  /-- **Completeness.** For a `λ`-bounded input and `n ≥ C₀`: a value-`1` PCC strategy for
  `V_{2^n}` gives one for `V^compr_n`. -/
  completeness : ∀ (V : Verifier 7) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.HasPerfectPCC (2 ^ n) ((2 ^ n) ^ lam) →
    (output (V.sampler.prog, V.decider.prog) lam).HasPerfectPCC n (bound.eval (n + lam))
  /-- **Soundness**, value form. For a `λ`-bounded input and `n ≥ C₀`: `val*(V_{2^n}) ≤ 1/2`
  implies `val*(V^compr_n) ≤ 1/2`. -/
  soundness : ∀ (V : Verifier 7) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.valStar (2 ^ n) ((2 ^ n) ^ lam) ≤ 1 / 2 →
    (output (V.sampler.prog, V.decider.prog) lam).valStar n (bound.eval (n + lam)) ≤ 1 / 2

end MIPRE

end

/- MIPRE.Foundations.VerifierValue -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The games of a verifier: congruence, answer padding, perfect PCC strategies

Bookkeeping for `Verifier.game n T` needed by the instantiation of the compressibility
criterion (blueprint `rem:compression-abstract`), in any value model `ω` (`ValueModel`) — the
tensor-product value `val*` and the commuting-operator value `ω_co` are its two instances — all
consequences of the transport properties a model carries:

* **Same sampler, comparable deciders.** Two verifiers with the same sampler whose deciders
  accept the same tuples at index `n` have the same value and the same perfect PCC strategies
  there (`val_congr`, `hasPerfectPCC_congr`); accepting more raises the value
  (`val_le_of_accepts_imp`).
* **Answer padding.** Enlarging the answer-length bound `T` can only raise the value
  (`val_le_of_le`) and preserves perfect PCC strategies (`hasPerfectPCC_of_le`); when the
  decider rejects every answer longer than `T`, it does not change the value at all
  (`val_eq_of_rejects`). This is what lets the game of a verifier be compared across the
  answer bounds `N ^ λ` and `poly(n, λ)` of `GapCompression` and the bound a class of
  descriptions is defined with.
* A perfect PCC strategy gives `val* = 1` (`valStar_eq_one_of_hasPerfectPCC`), through
  `syncValue_le_quantumValue` on the doubled game and `quantumValue_doubledGame`, hence value
  `1` in every model (`val_eq_one_of_hasPerfectPCC`), the model dominating `val*`.

`Verifier.val ω n T` is the value of `𝒱_n` in the model; `Verifier.valStar` is its
tensor-product instance, definitionally, and the `valStar_*` lemmas below are the generic ones
at `ValueModel.tensor`. `Verifier.HasPerfectPCC` is a PCC strategy of value `1` on the *doubled*
game (`Verifier.doubledGame`, `Foundations/GapCompression.lean`), so none of the lemmas here asks
the decider to be synchronous at `n`. The file ends with `GapCompression.Sound ω`, the soundness
clause of gap compression read in the model: `soundness` is `Sound ValueModel.tensor`, and the
commuting-operator case is the hypothesis of the conditional `MIP^co = coRE`.
-/

namespace MIPRE

open Cost

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- The embedding of the answers of length at most `T` into those of length at most `T'`. -/
def Answers.castLE {T T' : ℕ} (h : T ≤ T') : Answers T ↪ Answers T' :=
  ⟨fun a => ⟨a.1, a.2.trans h⟩, fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩

@[simp] theorem Answers.castLE_val {T T' : ℕ} (h : T ≤ T') (a : Answers T) :
    (Answers.castLE h a).1 = a.1 := rfl

instance (T : ℕ) : Nonempty (Answers T) := ⟨⟨[], Nat.zero_le T⟩⟩

theorem game_D (n T : ℕ) (x y : V.Questions n) (a b : Answers T) :
    ((V.game n T).D x y a b = true) ↔
      V.decider.Accepts n (CL.toBits x) (CL.toBits y) a.1 b.1 := by
  classical
  exact decide_eq_true_iff

/-! ## The value of `𝒱_n` in a model -/

/-- The value of `𝒱_n` in the model `ω`, with answers of length at most `T`. -/
noncomputable def val (ω : ValueModel) (n T : ℕ) : ℝ := ω.val (V.game n T)

@[simp] theorem val_tensor (n T : ℕ) : V.val .tensor n T = V.valStar n T := rfl

@[simp] theorem val_commuting (n T : ℕ) :
    V.val .commuting n T = commutingOperatorValue (V.game n T) := rfl

/-- Every model dominates `val*`. -/
theorem valStar_le_val (ω : ValueModel) (n T : ℕ) : V.valStar n T ≤ V.val ω n T :=
  ω.quantumValue_le _

theorem val_le_one (ω : ValueModel) (n T : ℕ) : V.val ω n T ≤ 1 := ω.le_one _

/-! ## Same sampler, comparable deciders -/

/-- With the same sampler, a decider accepting more at index `n` gives a larger value. -/
theorem val_le_of_accepts_imp (ω : ValueModel) {V W : Verifier ℓ} {n T : ℕ}
    (hS : W.sampler = V.sampler)
    (h : ∀ x y a b, V.decider.Accepts n x y a b → W.decider.Accepts n x y a b) :
    V.val ω n T ≤ W.val ω n T := by
  obtain ⟨SW, DW, hW⟩ := W
  obtain ⟨SV, DV, hV⟩ := V
  simp only at hS
  subst hS
  refine ω.mono _ _ (fun _ _ => rfl) fun x y a b hd => ?_
  rw [game_D] at hd ⊢
  exact h _ _ _ _ hd

/-- With the same sampler, deciders accepting the same tuples at index `n` give the same
value. -/
theorem val_congr (ω : ValueModel) {V W : Verifier ℓ} {n T : ℕ} (hS : W.sampler = V.sampler)
    (h : ∀ x y a b, V.decider.Accepts n x y a b ↔ W.decider.Accepts n x y a b) :
    V.val ω n T = W.val ω n T :=
  le_antisymm (val_le_of_accepts_imp ω hS fun x y a b => (h x y a b).1)
    (val_le_of_accepts_imp ω hS.symm fun x y a b => (h x y a b).2)

theorem valStar_congr {V W : Verifier ℓ} {n T : ℕ} (hS : W.sampler = V.sampler)
    (h : ∀ x y a b, V.decider.Accepts n x y a b ↔ W.decider.Accepts n x y a b) :
    V.valStar n T = W.valStar n T :=
  val_congr .tensor hS h

/-- With the same sampler, deciders accepting the same tuples at index `n` have the same
perfect PCC strategies. -/
theorem hasPerfectPCC_of_accepts_iff {V W : Verifier ℓ} {n T : ℕ} (hS : W.sampler = V.sampler)
    (h : ∀ x y a b, V.decider.Accepts n x y a b ↔ W.decider.Accepts n x y a b)
    (hV : V.HasPerfectPCC n T) : W.HasPerfectPCC n T := by
  obtain ⟨SW, DW, hW⟩ := W
  obtain ⟨SV, DV, hV'⟩ := V
  simp only at hS
  subst hS
  obtain ⟨S, hpcc, hval⟩ := hV
  have hD : ∀ p q a b, ((⟨SW, DW, hW⟩ : Verifier ℓ).doubledGame n T).D p q a b =
      ((⟨SW, DV, hV'⟩ : Verifier ℓ).doubledGame n T).D p q a b := by
    intro p q a b
    classical
    simp only [doubledGame, Game.doubled_D]
    split_ifs
    · exact decide_eq_decide.2 (h _ _ _ _).symm
    · rfl
  refine ⟨S.copy _, S.isPCC_copy hpcc _ (fun _ _ => rfl), ?_⟩
  rw [S.value_copy (Verifier.doubledGame ⟨SW, DW, hW⟩ n T) (fun _ _ => rfl) hD, hval]

theorem hasPerfectPCC_congr {V W : Verifier ℓ} {n T : ℕ} (hS : W.sampler = V.sampler)
    (h : ∀ x y a b, V.decider.Accepts n x y a b ↔ W.decider.Accepts n x y a b) :
    V.HasPerfectPCC n T ↔ W.HasPerfectPCC n T :=
  ⟨hasPerfectPCC_of_accepts_iff hS h,
    hasPerfectPCC_of_accepts_iff hS.symm fun x y a b => (h x y a b).symm⟩

/-! ## Answer padding -/

/-- Enlarging the answer-length bound can only raise the value. -/
theorem val_le_of_le (ω : ValueModel) {n T T' : ℕ} (hT : T ≤ T') :
    V.val ω n T ≤ V.val ω n T' :=
  ω.le_extendAnswers (V.game n T) (V.game n T') (Answers.castLE hT) (Answers.castLE hT)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)

/-- **The decider rejects every answer longer than `T` at index `n`.** The property a compressed
decider has beyond its time bound (`GapCompression.output_rejects_long`), and the third clause
of membership in the classes of the halting reduction (`Verifier.InClassA`, `InClassB`): it is
what lets the answer bound a class is read with be raised without moving the value
(`val_eq_of_rejects`), which the soundness direction of the compressor's obligation needs.
The paper's `V^halt` has it by construction, Step 6 of its decider `F` being an explicit length
check; the classes here range over arbitrary strings and have to ask for it. -/
def RejectsLong (n T : ℕ) : Prop :=
  ∀ x y a b, T < a.length ∨ T < b.length → ¬ V.decider.Accepts n x y a b

/-- When the decider rejects every answer longer than `T` at index `n`, enlarging the
answer-length bound does not change the value. -/
theorem val_eq_of_rejects (ω : ValueModel) {n T T' : ℕ} (hT : T ≤ T') (hrej : V.RejectsLong n T) :
    V.val ω n T' = V.val ω n T := by
  refine ω.extendAnswers (V.game n T) (V.game n T') (Answers.castLE hT) (Answers.castLE hT)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_
  intro x y a' b' h
  rw [game_D] at h
  by_cases hlen : T < a'.1.length ∨ T < b'.1.length
  · exact absurd h (hrej _ _ _ _ hlen)
  · rw [not_or, not_lt, not_lt] at hlen
    exact ⟨⟨⟨a'.1, hlen.1⟩, Subtype.ext rfl⟩, ⟨⟨b'.1, hlen.2⟩, Subtype.ext rfl⟩⟩

theorem valStar_eq_of_rejects {n T T' : ℕ} (hT : T ≤ T') (hrej : V.RejectsLong n T) :
    V.valStar n T' = V.valStar n T :=
  V.val_eq_of_rejects .tensor hT hrej

/-- A decider that accepts nothing at index `n` gives value `0`. -/
theorem val_eq_zero_of_rejects_all (ω : ValueModel) {n T : ℕ}
    (hrej : ∀ x y a b, ¬ V.decider.Accepts n x y a b) : V.val ω n T = 0 := by
  classical
  refine ω.eq_zero_of_reject _ fun x y a b => ?_
  exact decide_eq_false (hrej _ _ _ _)

/-- Enlarging the answer-length bound preserves perfect PCC strategies. -/
theorem hasPerfectPCC_of_le {n T T' : ℕ} (hT : T ≤ T') (h : V.HasPerfectPCC n T) :
    V.HasPerfectPCC n T' := by
  obtain ⟨S, hpcc, hval⟩ := h
  refine ⟨S.extend (V.doubledGame n T') (Answers.castLE hT),
    S.isPCC_extend hpcc _ _ (fun _ _ => rfl), ?_⟩
  rw [S.value_extend (V.doubledGame n T') (Answers.castLE hT) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl), hval]

/-! ## Perfect PCC strategies and the value -/

/-- A perfect PCC strategy gives quantum value `1`. -/
theorem valStar_eq_one_of_hasPerfectPCC {n T : ℕ} (h : V.HasPerfectPCC n T) :
    V.valStar n T = 1 := by
  obtain ⟨S, -, hval⟩ := h
  refine le_antisymm (quantumValue_le_one _) ?_
  have h1 := le_ciSup (TensorProductStrategy.bddAbove_range_value
    (V.doubledGame n T).toGame) S.toTensorProductStrategy
  rw [SyncStrategy.value_toTensorProductStrategy, hval] at h1
  rw [← V.quantumValue_doubledGame n T]
  exact h1

/-- A perfect PCC strategy gives value `1` in every model: the model dominates `val*`. -/
theorem val_eq_one_of_hasPerfectPCC (ω : ValueModel) {n T : ℕ} (h : V.HasPerfectPCC n T) :
    V.val ω n T = 1 :=
  le_antisymm (V.val_le_one ω n T)
    ((V.valStar_eq_one_of_hasPerfectPCC h).symm.le.trans (V.valStar_le_val ω n T))

/-! ## The doubled game -/

/-- The doubled game has the value it doubles, in every model. -/
theorem val_doubledGame (ω : ValueModel) (n T : ℕ) :
    ω.val (V.doubledGame n T).toGame = V.val ω n T :=
  ω.doubled (V.game n T)

end Verifier

/-- **Soundness of gap compression in a value model** (blueprint `def:compression-co-sound`):
for a `λ`-bounded input and `n ≥ C₀`, a value at most `1/2` of `𝒱_{2^n}` in the model gives a
value at most `1/2` of `𝒱^compr_n`, at the answer bounds of `GapCompression.soundness`. That
field is `Sound ValueModel.tensor` (`GapCompression.sound_tensor`); `Sound ValueModel.commuting`
is the model-`co` case of the soundness clause of Lin's gap compression theorem (`Lin25`,
`thm:gappedcompression`) and the one hypothesis of the conditional `MIP^co = coRE`
(`planning/mipco-track.md`). -/
def GapCompression.Sound (G : GapCompression) (ω : ValueModel) : Prop :=
  ∀ (V : Verifier 7) (lam n : ℕ), V.IsBounded lam → G.C₀ ≤ n →
    V.val ω (2 ^ n) ((2 ^ n) ^ lam) ≤ 1 / 2 →
    (G.output (V.sampler.prog, V.decider.prog) lam).val ω n (G.bound.eval (n + lam)) ≤ 1 / 2

/-- The soundness clause of gap compression is soundness in the tensor-product model. -/
theorem GapCompression.sound_tensor (G : GapCompression) : G.Sound .tensor :=
  fun V lam n hb hn h => G.soundness V lam n hb hn h

end MIPRE

end

/- MIPRE.Foundations.Halting.Freeze -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Freezing a verifier at an index

Blueprint `rem:compression-abstract`, item 2: the recursion of the compressibility criterion
goes `n → 2n + 1`, while gap-preserving compression relates the game at index `2 ^ n` to the
output at index `n`; the two are reconciled by *freezing* the described verifier at index
`2n + 1` before compressing it. The frozen verifier answers at every index as the original
does at the frozen index, so its game at index `2 ^ n` is the original's game at level
`2n + 1`.

* `Cost.Prog.freezeProg k p`: on input `cons N d`, run `p` on `cons (encode k) d`. Its cost
  is that of `p` plus the cost of copying the input, which is what the reading of the time
  bounds a polynomial in the size of the input (`Decider.TimeBoundAt`) allows.
* `CL.Sampler.freeze`, `Decider.freeze`, `Verifier.freeze`: the frozen sampler, decider and
  verifier, with the transfer of the query clauses, of acceptance (`Decider.freeze_accepts`),
  of the values and perfect PCC strategies (`Verifier.freeze_valStar`,
  `Verifier.freeze_hasPerfectPCC`), of the time bounds, and of `λ`-boundedness
  (`Verifier.freeze_isBounded`): the frozen verifier is `λ`-bounded as soon as the original's
  dimension, running times and size at the frozen index fit under `2 ^ λ` and `λ`.
-/

namespace MIPRE

open Cost

namespace Cost.Prog

/-- Freeze the index: on input `cons N d`, run `p` on `cons (encode k) d`. -/
def freezeProg (k : ℕ) (p : Prog) : Prog :=
  .let_ (.elim 0 .nil (.cons (.const (encode k)) (.var 1))) p

theorem freezeProg_wellScoped {p : Prog} (hp : p.WellScoped 1) (k : ℕ) :
    (freezeProg k p).WellScoped 1 :=
  ⟨by simp [WellScoped], hp.mono (by omega) _⟩

/-- The run of the index-replacing prefix of `freezeProg`. -/
theorem freezeProg_prefix_eval (k : ℕ) (N d : Data) :
    Eval [.cons N d] (.elim 0 .nil (.cons (.const (encode k)) (.var 1))) (.cons (encode k) d)
      ((encode k : Data).size + (d.size + 1) + 1 + 1) :=
  Eval.elim_cons (i := 0) (a := N) (b := d) (by simp)
    (Eval.cons (Eval.const _ _) (Eval.var_of_get (i := 1) (v := d) (by simp)))

/-- Forward transfer: a run of `p` at the frozen index gives a run of `freezeProg k p` at any
index, at the additional cost of copying the input. -/
theorem freezeProg_runs {p : Prog} (hp : p.WellScoped 1) {k : ℕ} {N d r : Data} {t : ℕ}
    (h : p.Runs (.cons (encode k) d) r t) :
    (freezeProg k p).Runs (.cons N d) r (t + esize k + d.size + 4) :=
  (Eval.let_ (freezeProg_prefix_eval k N d) (Eval.append_of_wellScoped h hp [.cons N d])).cast_cost
    (by unfold esize; omega)

/-- Backward transfer: a run of `freezeProg k p` is a run of `p` at the frozen index. -/
theorem freezeProg_runs_rev {p : Prog} (hp : p.WellScoped 1) {k : ℕ} {N d r : Data} {t : ℕ}
    (h : (freezeProg k p).Runs (.cons N d) r t) :
    ∃ t' ≤ t, p.Runs (.cons (encode k) d) r t' := by
  change Eval [.cons N d] (.let_ _ p) r t at h
  cases h with
  | let_ h₁ h₂ =>
    obtain ⟨rfl, -⟩ := h₁.deterministic (freezeProg_prefix_eval k N d)
    exact ⟨_, by omega,
      Eval.of_append_of_wellScoped (env := [.cons (encode k) d]) (extra := [.cons N d]) h₂ hp⟩

/-- The frozen program halts on `cons N d` exactly when `p` halts on `cons (encode k) d`,
with the same result. -/
theorem freezeProg_runs_iff {p : Prog} (hp : p.WellScoped 1) (k : ℕ) (N d r : Data) :
    (∃ t, (freezeProg k p).Runs (.cons N d) r t) ↔ ∃ t, p.Runs (.cons (encode k) d) r t :=
  ⟨fun ⟨_, h⟩ => let ⟨t', _, h'⟩ := freezeProg_runs_rev hp h; ⟨t', h'⟩,
    fun ⟨_, h⟩ => ⟨_, freezeProg_runs hp h⟩⟩

/-- The description of the frozen program: that of `p`, plus the index, plus `53` nodes. -/
theorem esize_freezeProg (k : ℕ) (p : Prog) : esize (freezeProg k p) = esize p + esize k + 53 := by
  rw [esize_eq_size_toData, esize_eq_size_toData]
  unfold esize
  simp only [freezeProg, Prog.toData, Data.size_cons, Data.size_ofNat, Data.size_nil]
  omega

end Cost.Prog

/-- The arithmetic shared by the two freezing time bounds: the frozen program's cost fits
under the same polynomial with the coefficient shifted by the cost of copying, once the
degree is at least one. -/
theorem freeze_cost_le {T j e t s : ℕ} (ht : t ≤ T * (s + 1) ^ j) :
    t + e + s + 4 ≤ (T + e + 4) * (s + 1) ^ max j 1 := by
  have h1 : (s + 1) ^ j ≤ (s + 1) ^ max j 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : s + 1 ≤ (s + 1) ^ max j 1 := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ (s + 1) ^ max j 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : (T + e + 4) * (s + 1) ^ max j 1 =
      T * (s + 1) ^ max j 1 + (e + 4) * (s + 1) ^ max j 1 := by ring
  have h4 : (e + 4) * (s + 1) ≤ (e + 4) * (s + 1) ^ max j 1 := Nat.mul_le_mul_left _ h2
  have h5 : T * (s + 1) ^ j ≤ T * (s + 1) ^ max j 1 := Nat.mul_le_mul_left _ h1
  nlinarith

/-! ## The frozen sampler -/

namespace CL.Sampler

variable {ℓ : ℕ} (S : Sampler ℓ)

/-- The sampler frozen at index `k`: at every index it presents the CL functions of `S` at
index `k`, its program being `freezeProg k S.prog`. -/
def freeze (k : ℕ) : Sampler ℓ where
  prog := Prog.freezeProg k S.prog
  closed := Prog.freezeProg_wellScoped S.closed k
  dim _ := S.dim k
  cl _ w := S.cl k w
  cl_exactlyOn _ w := S.cl_exactlyOn k w
  runs_dimension _ :=
    let ⟨_, h⟩ := S.runs_dimension k
    ⟨_, Prog.freezeProg_runs S.closed h⟩
  runs_marginal _ w j z h₁ h₂ hz :=
    let ⟨_, h⟩ := S.runs_marginal k w j z h₁ h₂ hz
    ⟨_, Prog.freezeProg_runs S.closed h⟩
  runs_linear _ w j u y h₁ h₂ hu hy :=
    let ⟨_, h⟩ := S.runs_linear k w j u y h₁ h₂ hu hy
    ⟨_, Prog.freezeProg_runs S.closed h⟩
  runs_factor _ w j u h₁ h₂ hu :=
    let ⟨_, h⟩ := S.runs_factor k w j u h₁ h₂ hu
    ⟨_, Prog.freezeProg_runs S.closed h⟩
  halts _ d :=
    let ⟨r, _, h⟩ := S.halts k d
    ⟨r, _, Prog.freezeProg_runs S.closed h⟩

@[simp] theorem freeze_prog (k : ℕ) : (S.freeze k).prog = Prog.freezeProg k S.prog := rfl

@[simp] theorem freeze_dim (k n : ℕ) : (S.freeze k).dim n = S.dim k := rfl

@[simp] theorem freeze_cl (k n : ℕ) (w : Player) : (S.freeze k).cl n w = S.cl k w := rfl

theorem freeze_size (k : ℕ) : (S.freeze k).size = S.size + esize k + 53 :=
  Prog.esize_freezeProg k S.prog

/-- The frozen sampler's running time at any index is that of `S` at the frozen index, up
to the cost of copying the input. -/
theorem freeze_timeBoundAt {k T j : ℕ} (h : S.TimeBoundAt k T j) (n : ℕ) :
    (S.freeze k).TimeBoundAt n (T + esize k + 4) (max j 1) := by
  intro d
  obtain ⟨r, t, ht, hrun⟩ := h d
  exact ⟨r, t + esize k + d.size + 4, freeze_cost_le ht, Prog.freezeProg_runs S.closed hrun⟩

end CL.Sampler

/-! ## The frozen decider -/

namespace Decider

variable (D : Decider)

/-- The decider frozen at index `k`: at every index it decides as `D` does at index `k`. -/
def freeze (k : ℕ) : Decider :=
  ⟨Prog.freezeProg k D.prog, Prog.freezeProg_wellScoped D.closed k⟩

@[simp] theorem freeze_prog (k : ℕ) : (D.freeze k).prog = Prog.freezeProg k D.prog := rfl

theorem freeze_accepts (k n : ℕ) (x y a b : BitStr) :
    (D.freeze k).Accepts n x y a b ↔ D.Accepts k x y a b :=
  Prog.freezeProg_runs_iff D.closed k (encode n) (encode (x, y, a, b)) (encode true)

theorem freeze_size (k : ℕ) : (D.freeze k).size = D.size + esize k + 53 :=
  Prog.esize_freezeProg k D.prog

theorem freeze_timeBoundAt {k T j : ℕ} (h : D.TimeBoundAt k T j) (n : ℕ) :
    (D.freeze k).TimeBoundAt n (T + esize k + 4) (max j 1) := by
  intro d
  obtain ⟨r, t, ht, hrun⟩ := h d
  exact ⟨r, t + esize k + d.size + 4, freeze_cost_le ht, Prog.freezeProg_runs D.closed hrun⟩

end Decider

/-! ## The frozen verifier -/

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- The verifier frozen at index `k`: its game at every index is the game of `V` at index
`k`. -/
def freeze (k : ℕ) : Verifier ℓ where
  sampler := V.sampler.freeze k
  decider := V.decider.freeze k
  accepts_length _ x y a b h := V.accepts_length k x y a b ((V.decider.freeze_accepts k _ x y a b).1 h)

@[simp] theorem freeze_sampler (k : ℕ) : (V.freeze k).sampler = V.sampler.freeze k := rfl

@[simp] theorem freeze_decider (k : ℕ) : (V.freeze k).decider = V.decider.freeze k := rfl

theorem freeze_size (k : ℕ) : (V.freeze k).size = V.size + esize k + 53 := by
  simp only [size, freeze_sampler, freeze_decider, CL.Sampler.freeze_size, Decider.freeze_size]
  omega

/-- The frozen verifier rejects long answers at any index exactly when `V` does at the frozen
index. -/
theorem freeze_rejectsLong (k n T : ℕ) :
    (V.freeze k).RejectsLong n T ↔ V.RejectsLong k T := by
  simp only [RejectsLong, freeze_decider, Decider.freeze_accepts]

/-- The value of the frozen verifier at any index is the value of `V` at the frozen index, in
every value model. -/
theorem freeze_val (ω : ValueModel) (k n T : ℕ) : (V.freeze k).val ω n T = V.val ω k T := by
  unfold val
  refine ω.eq_of_equiv (V.game k T) ((V.freeze k).game n T) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ _ => rfl) fun x y a b => ?_
  exact decide_eq_decide.2 (V.decider.freeze_accepts k n _ _ _ _)

/-- The value of the frozen verifier at any index is the value of `V` at the frozen index. -/
theorem freeze_valStar (k n T : ℕ) : (V.freeze k).valStar n T = V.valStar k T :=
  V.freeze_val .tensor k n T

/-- The frozen verifier has a perfect PCC strategy at any index exactly when `V` has one at
the frozen index. -/
theorem freeze_hasPerfectPCC (k n T : ℕ) :
    (V.freeze k).HasPerfectPCC n T ↔ V.HasPerfectPCC k T := by
  have hD : ∀ p q a b, ((V.freeze k).doubledGame n T).D p q a b
      = (V.doubledGame k T).D p q a b := by
    intro p q a b
    change (if p.1 = false ∧ q.1 = true then ((V.freeze k).game n T).D p.2 q.2 a b else false)
      = (if p.1 = false ∧ q.1 = true then (V.game k T).D p.2 q.2 a b else false)
    split_ifs
    · exact decide_eq_decide.2 (V.decider.freeze_accepts k n _ _ _ _)
    · rfl
  constructor
  · rintro ⟨S, hpcc, hval⟩
    refine ⟨S.copy (V.doubledGame k T), S.isPCC_copy hpcc _ (fun _ _ => rfl), ?_⟩
    exact (S.value_copy (V.doubledGame k T) (fun _ _ => rfl) fun p q a b =>
      (hD p q a b).symm).trans hval
  · rintro ⟨S, hpcc, hval⟩
    refine ⟨S.copy ((V.freeze k).doubledGame n T), S.isPCC_copy hpcc _ (fun _ _ => rfl), ?_⟩
    exact (S.value_copy ((V.freeze k).doubledGame n T) (fun _ _ => rfl) hD).trans hval

/-- **`λ`-boundedness of the frozen verifier.** The frozen verifier is `λ`-bounded when the
dimension and the running times of `V` at the frozen index, shifted by the cost of freezing,
fit under `2 ^ λ`, and its size, shifted by the size of the index, fits under `λ`. -/
theorem freeze_isBounded (k lam TS TD jS jD : ℕ) (hS : V.sampler.TimeBoundAt k TS jS)
    (hD : V.decider.TimeBoundAt k TD jD) (hdim : V.sampler.dim k ≤ 2 ^ lam)
    (hTS : TS + esize k + 4 ≤ 2 ^ lam) (hTD : TD + esize k + 4 ≤ 2 ^ lam)
    (hjS : max jS 1 ≤ lam) (hjD : max jD 1 ≤ lam)
    (hsize : V.size + esize k + 53 ≤ lam) : (V.freeze k).IsBounded lam := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have h2 : 2 ^ lam ≤ n ^ lam := Nat.pow_le_pow_left hn lam
    refine ⟨?_, ?_, ?_⟩
    · exact (V.sampler.freeze_dim k n).le.trans (hdim.trans h2)
    · exact (V.sampler.freeze_timeBoundAt hS n).mono (hTS.trans h2) hjS
    · exact (V.decider.freeze_timeBoundAt hD n).mono (hTD.trans h2) hjD
  · rw [V.freeze_size k]; exact hsize

end Verifier

end MIPRE

end

/- MIPRE.Foundations.Halting.Classes -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The classes of the compressibility criterion, at the level of verifiers

Blueprint `rem:compression-abstract`, item 1: the classes the criterion is instantiated with
are, at level `n`, the strings whose verifier is `n`-bounded, rejects every answer longer than
the answer bound at index `n`, and has a value-`1` PCC strategy there (`A n`), and those that
are `n`-bounded, reject long answers, and have value at most `1/2` there (`B n`) — in a value
model `ω` (`ValueModel`): `val*` for the halting reduction of `MIP* = RE`, `ω_co` for the one of
`MIP^co = coRE` (`planning/mipco-track.md`). This file is the part that does not depend on how
a string is read as a verifier: the two conditions themselves (`Verifier.InClassA`,
`Verifier.InClassB`), their disjointness, and the two distinguished verifiers the criterion
needs.

The rejection clause (`Verifier.RejectsLong`) is what the paper's `V^halt` has by construction
— Step 6 of its decider is an explicit length check, and the amended proof of
`lem:dhalt-values` spends it to identify the answer alphabets of `V^halt_n` and `V^compr_n`.
Over arbitrary strings it has to be asked for: without it the soundness direction of the
compressor's obligation cannot raise the answer bound from the one a class is read with to
the one `GapCompression.soundness` takes its hypothesis at (`Verifier.val_eq_of_rejects`
is the step, and `val_le_of_le` goes the wrong way). `planning/h4-assembly.md` §4 item 4
has the argument, and the choice to put the clause in the classes rather than through the
criterion.

* `Verifier.InClassA n T`, `Verifier.InClassB ω n T` and `not_inClassB_of_inClassA`: the
  classes are disjoint in every model, because a perfect PCC strategy gives value `1`
  (`Verifier.val_eq_one_of_hasPerfectPCC`).
* `Verifier.hasPerfectPCC_of_accepts_diagonal`: a decider that accepts the constant answer `a₀`
  on every question pair has a value-`1` PCC strategy there — the paper's "trivial strategy:
  for all questions the players return a fixed answer", which is where `y_yes` comes from.
  `HasPerfectPCC` lives on the doubled game, so nothing is asked of the decider on the
  diagonal; `y_yes` still accepts only the empty answers, which keeps it rejecting long ones.
* `Verifier.valStar_eq_zero_of_rejects_all`: a decider that
  accepts nothing at `n` gives value `0` in every model, where `y_no` comes from.

What remains for the classes is the reading of a string as a verifier — the wrapper decider
around the string's own decider — and the two strings realizing these verifiers
(`planning/formalization-plan.md`, H4).
-/

namespace MIPRE

open Cost

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-! ## The classes -/

/-- The class `A` at level `n`, with answer-length bound `T`: the verifier is `n`-bounded, its
decider rejects every answer longer than `T` at index `n`, and its `n`-th game has a value-`1`
PCC strategy. -/
def InClassA (n T : ℕ) : Prop := V.IsBounded n ∧ V.RejectsLong n T ∧ V.HasPerfectPCC n T

/-- The class `B` at level `n` in the value model `ω`, with answer-length bound `T`: the verifier
is `n`-bounded, its decider rejects every answer longer than `T` at index `n`, and its `n`-th
game has value at most `1/2` in the model. -/
def InClassB (ω : ValueModel) (n T : ℕ) : Prop :=
  V.IsBounded n ∧ V.RejectsLong n T ∧ V.val ω n T ≤ 1 / 2

/-- The two classes are disjoint: a perfect PCC strategy gives value `1` in every model. -/
theorem not_inClassB_of_inClassA (ω : ValueModel) {n T : ℕ} (h : V.InClassA n T) :
    ¬ V.InClassB ω n T := by
  rintro ⟨-, -, hle⟩
  rw [V.val_eq_one_of_hasPerfectPCC ω h.2.2] at hle
  norm_num at hle

/-! ## The trivially accepting verifier -/

/-- A decider that accepts the constant answer `a₀` on every question pair at index `n` has a
value-`1` PCC strategy: the players always answer `a₀`. No synchronicity is asked of the
decider: `HasPerfectPCC` lives on the doubled game, where the diagonal carries no weight. -/
theorem hasPerfectPCC_of_accepts_diagonal {n T : ℕ} (a₀ : Answers T)
    (hacc : ∀ x y : V.Questions n, V.decider.Accepts n (CL.toBits x) (CL.toBits y) a₀.1 a₀.1) :
    V.HasPerfectPCC n T := by
  classical
  refine ⟨SyncStrategy.const (V.doubledGame n T) a₀, SyncStrategy.isPCC_const _ _, ?_⟩
  rw [SyncStrategy.value_const]
  have hD : ∀ x y : V.Questions n, ((V.game n T).D x y a₀ a₀ = true) := fun x y =>
    decide_eq_true (hacc x y)
  calc ∑ p, ∑ q, (V.doubledGame n T).μ p q *
        (if (V.doubledGame n T).D p q a₀ a₀ then (1 : ℝ) else 0)
      = ∑ p, ∑ q, (V.doubledGame n T).μ p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : p.1 = false ∧ q.1 = true
        · simp [doubledGame, h, hD]
        · simp [doubledGame, h]
    _ = 1 := (V.doubledGame n T).μ_sum_one

/-! ## The trivially rejecting verifier -/

/-- A decider that accepts nothing at index `n` gives quantum value `0`. -/
theorem valStar_eq_zero_of_rejects_all {n T : ℕ}
    (hrej : ∀ x y a b, ¬ V.decider.Accepts n x y a b) : V.valStar n T = 0 :=
  V.val_eq_zero_of_rejects_all .tensor hrej

/-- A verifier that accepts nothing at index `n` and is `n`-bounded is in the class `B` of every
model. -/
theorem inClassB_of_rejects_all (ω : ValueModel) {n T : ℕ} (hb : V.IsBounded n)
    (hrej : ∀ x y a b, ¬ V.decider.Accepts n x y a b) : V.InClassB ω n T := by
  refine ⟨hb, fun x y a b _ => hrej x y a b, ?_⟩
  rw [V.val_eq_zero_of_rejects_all ω hrej]
  norm_num

/-- A verifier that is `n`-bounded, rejects long answers, and accepts a constant answer
everywhere is in the class `A`. -/
theorem inClassA_of_accepts_diagonal {n T : ℕ} (hb : V.IsBounded n) (hrej : V.RejectsLong n T)
    (a₀ : Answers T)
    (hacc : ∀ x y : V.Questions n, V.decider.Accepts n (CL.toBits x) (CL.toBits y) a₀.1 a₀.1) :
    V.InClassA n T :=
  ⟨hb, hrej, V.hasPerfectPCC_of_accepts_diagonal a₀ hacc⟩

/-! ## Transport along the frozen verifier -/

theorem freeze_inClassB (ω : ValueModel) {k n T : ℕ} (hb : (V.freeze k).IsBounded n)
    (hrej : V.RejectsLong k T) (h : V.val ω k T ≤ 1 / 2) : (V.freeze k).InClassB ω n T :=
  ⟨hb, (V.freeze_rejectsLong k n T).2 hrej, by rw [V.freeze_val ω k n T]; exact h⟩

end Verifier

end MIPRE

end


