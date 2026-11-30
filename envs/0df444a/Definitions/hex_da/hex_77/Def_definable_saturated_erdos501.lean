-- Prove2me | Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
-- name    : definable_saturated_erdos501
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T02:57:36.838805+00:00
-- url     : https://prove2.me/theorems/da779980-8cda-4c66-b0bf-049aed9e072e
-- title:
--   Definable saturated arithmetic: first-order ZFC translation and axioms (Erdos501)
-- statement:
--   First-order ZFC axiom bridge (`Erdos501.FOL`) connecting Mathlib's `FirstOrder.Language` satisfiability (`DefinableSaturated.consistent_with_ch`) with Flypitch4's Boolean-valued ZFC models.
--
--   Includes modules: Erdos501.FOL.FolLemmas, Erdos501.FOL.Statement, Erdos501.FOL.Translate, Erdos501.FOL.Collection, Erdos501.FOL.Axioms.
--
--   **Formalization Note.** Reuses `Def_definable_saturated_fol` verbatim; ported under Apache-2.0 from Elliot Glazer's `erdos501` (`218d1c1e46f77d4db80e566d1721782e85b94a17`).
-- source:
--   https://github.com/elliotglazer/erdos501/tree/218d1c1e46f77d4db80e566d1721782e85b94a17/Erdos501/FOL

import Definitions.hex_f0.hex_4a.Def_definable_saturated_fol
import Definitions.hex_59.hex_95.Def_definable_saturated_flypitch_12
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Erdos501_FOL_FolLemmas
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Two-valued lift and substitution lemmas for Flypitch's bounded formulas

Two-valued analogues of `Flypitch4/Bfol.lean`'s `boolean_realize_bounded_formula_insert_lift`,
`boolean_realize_formula_insert_lift2` and `boolean_realize_subst_formula0`, and of the private
`realize_lift2_at2` / `realize_lift3_at2` of `Flypitch4/Zfc.lean`.  They are needed to unfold the
two-valued semantics of Flypitch's strong collection scheme `axiom_of_collection`.
-/

namespace Fol

variable {L : Language} {S : Structure L}

lemma realize_bounded_formula_eq' {n} {v₁ : DVec S n} (x : S) {l} (f : bounded_preformula L n l)
    (xs : DVec S l) :
    realize_bounded_formula v₁ f xs ↔
      realize_formula (fun k => if h : k < n then v₁.nth k h else x) f.fst xs :=
  realize_bounded_formula_iff (fun k hk => by simp [hk]) f xs

lemma realize_bounded_term_eq' {n} {v₁ : DVec S n} (x : S) {l} (t : bounded_preterm L n l)
    (xs : DVec S l) :
    realize_bounded_term v₁ t xs =
      realize_term (fun k => if h : k < n then v₁.nth k h else x) t.fst xs :=
  realize_bounded_term_eq (fun k hk => by simp [hk]) t xs

/-- Inserting a variable at position `m` of the context and lifting the formula accordingly does not
change its realization. -/
lemma realize_bounded_formula_insert_lift {n l} (v : DVec S n) (x : S) (m : ℕ) (hm : m ≤ n)
    (f : bounded_preformula L n l) (xs : DVec S l) :
    realize_bounded_formula (v.insert x m) (f ↑ᶠᵇ' 1 # m) xs ↔ realize_bounded_formula v f xs := by
  rw [realize_bounded_formula_eq' (v₁ := v.insert x m) x, realize_bounded_formula_eq' (v₁ := v) x]
  simp only [lift_bounded_formula_fst]
  rw [show (fun k => if h : k < n + 1 then (v.insert x m).nth k h else x) =
          subst_realize (fun k => if h : k < n then v.nth k h else x) x m from by
        funext k
        simp only [subst_realize]
        by_cases hkm : k < m
        · have hkn : k < n := Nat.lt_of_lt_of_le hkm hm
          have hkn1 : k < n + 1 := Nat.lt_succ_of_le (Nat.le_of_lt hkn)
          simp only [hkm, ite_true, hkn1, hkn, dite_true]
          simp [DVec.insert_nth_lt x v (by exact hkn) hkn1 (by exact hkm)]
        · by_cases hkm' : k = m
          · subst hkm'
            simp [DVec.insert_nth]
          · have hkm2 : m < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hkm) (Ne.symm hkm')
            simp only [Nat.lt_asymm hkm2, hkm2, ite_false, ite_true]
            by_cases hkn1 : k < n + 1
            · have hk1 : k - 1 < n := by omega
              simp only [hkn1, hk1, dite_true]
              rw [DVec.insert_nth_gt_simp x v hkn1 hkm2]
            · have hk1 : ¬(k - 1 < n) := by omega
              simp only [hkn1, hk1, dite_false] ]
  exact Iff.of_eq (realize_formula_subst_lift _ _ _ _ _)

@[simp] lemma realize_formula_insert_lift2 {n} (v : DVec S n) (x y z : S)
    (f : bounded_formula L (n + 2)) :
    realize_bounded_formula (DVec.cons x (DVec.cons y (DVec.cons z v))) (f ↑ᶠᵇ' 1 # 2) DVec.nil ↔
      realize_bounded_formula (DVec.cons x (DVec.cons y v)) f DVec.nil :=
  realize_bounded_formula_insert_lift (DVec.cons x (DVec.cons y v)) z 2 (by omega) f DVec.nil

lemma lift2_helper' {n l} (f : bounded_preformula L n l) {k} (m : ℕ) :
    (f ↑ᶠᵇ' (k + 2) # m).fst = ((f ↑ᶠᵇ' (k + 1) # m) ↑ᶠᵇ' 1 # m).fst := by
  simp only [lift_bounded_formula_fst]
  rw [lift_formula_at2_medium] <;> omega

lemma realize_lift2_at2 {n} (ϕ : bounded_formula L (n + 2)) (v : DVec S n) (x y z₁ z₂ : S) :
    realize_bounded_formula
        (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ v)))) (ϕ ↑ᶠᵇ' 2 # 2) DVec.nil ↔
      realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper' ϕ (k := 0) 2)]
  rw [realize_formula_insert_lift2 (DVec.cons z₂ v) x y z₁ (ϕ ↑ᶠᵇ' 1 # 2)]
  exact realize_formula_insert_lift2 v x y z₂ ϕ

lemma realize_lift3_at2 {n} (ϕ : bounded_formula L (n + 2)) (v : DVec S n) (x y z₁ z₂ z₃ : S) :
    realize_bounded_formula
        (DVec.cons x (DVec.cons y (DVec.cons z₁ (DVec.cons z₂ (DVec.cons z₃ v)))))
        (ϕ ↑ᶠᵇ' 3 # 2) DVec.nil ↔
      realize_bounded_formula (DVec.cons x (DVec.cons y v)) ϕ DVec.nil := by
  rw [bounded_preformula.eq (lift2_helper' ϕ (k := 1) 2)]
  rw [realize_formula_insert_lift2 (DVec.cons z₂ (DVec.cons z₃ v)) x y z₁ (ϕ ↑ᶠᵇ' 2 # 2)]
  exact realize_lift2_at2 ϕ v x y z₂ z₃

/-- Substituting a term for the innermost variable. -/
lemma realize_subst_formula0_erdos [Nonempty S] {n} (f : bounded_formula L (n + 1))
    (t : bounded_term L n) (v : DVec S n) :
    realize_bounded_formula v (subst0_bounded_formula f t) DVec.nil ↔
      realize_bounded_formula (DVec.cons (realize_bounded_term v t DVec.nil) v) f DVec.nil := by
  obtain ⟨y⟩ := ‹Nonempty S›
  rw [realize_bounded_formula_eq' (v₁ := v) y, realize_bounded_formula_eq' (v₁ := DVec.cons _ v) y]
  simp only [subst0_bounded_formula_fst]
  rw [← realize_formula_subst0]
  apply realize_formula_congr
  intro k
  simp only [subst_realize]
  rw [← realize_bounded_term_eq' y]
  by_cases hk : k < n + 1
  · by_cases hk0 : k = 0
    · subst hk0
      simp [DVec.nth]
    · have hk' : k - 1 < n := by omega
      have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      simp only [hk, hk0', hk', dite_true, ite_true, Nat.not_lt_zero, ite_false]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp [DVec.nth]
  · have hk' : ¬ (k - 1 < n) := by omega
    have hk0' : 0 < k := by omega
    simp only [hk, hk0', hk', dite_false, ite_true, Nat.not_lt_zero, ite_false]

end Fol
end Mod_Erdos501_FOL_FolLemmas

section Mod_Erdos501_FOL_Statement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The statement definitions of `Challenge.lean` (verbatim copy)

GENERATED FILE — do not edit.  This is Part A of `Challenge.lean` (the language `L`, the theory
`ZFC`, the sentence `Erdos501` and the `L`-structure on `ZFSet`), reproduced verbatim by
`scripts/sync-statement.py` so that the Solution — which must not import the Challenge — can
prove statements about *literally* the same constants.  The comparator checks that the two copies
define identical declarations; `scripts/sync-statement.py --check` (run in CI) checks the text.
-/

open MeasureTheory
open scoped Cardinal FirstOrder
open FirstOrder FirstOrder.Language

namespace Erdos501.FOL

/-! ### The language `L` of set theory -/

/-! ### Depth-polymorphic formulas

Formulas of Mathlib's `ModelTheory` are `L.BoundedFormula Empty n` with `n` bound
variables `&0, …, &(n-1)`; a quantifier `∀'`/`∃'` binds the *last* variable
`&n`.  So `&ℓ` is the variable of de Bruijn *level* `ℓ` (`0` = outermost).  We
build formulas through *depth-polymorphic* formulas `Fm := ∀ n, L.BoundedFormula Empty n`
and terms `Tm := ∀ n, L.Term (Empty ⊕ Fin n)`: `allF fun x => φ x` binds a new
variable and passes its level `x` to the body, so that scoping is checked by
Lean and no lifting is ever needed; a sentence is obtained by evaluating at
depth `0` (`toSentence`). -/

/-! ### The theory `ZFC` -/

/-! ### The sentence `Erdos501`

We follow DeepMind's formalization of the first question and render it as
follows.

* **The real numbers.**  Rather than constructing `ℝ` inside set theory, the
  sentence quantifies over *all* complete ordered fields `(R, +, ·, <, 0, 1)`
  given as sets (`+`, `·` as sets of triples `((x, y), z)`, `<` as a set of pairs)
  and asserts the Erdős property for each of them.  ZFC proves that any two
  complete ordered fields are isomorphic and the Erdős property is invariant
  under isomorphism, so this is ZFC-equivalent to the property for `ℝ`.
* **Bounded.**  `∃ m₁ m₂ ∈ R, ∀ y ∈ A_x, m₁ < y < m₂` (`boundedF`).
* **Outer measure `< 1`.**  Lebesgue outer measure is the infimum of `∑ (bₙ - aₙ)`
  over covers by countably many open intervals; it is `< 1` iff there is a cover
  `(aₙ, bₙ)ₙ∈ω` with all partial sums `sₙ = ∑_{k<n} (b_k - a_k)` (defined by
  `s₀ = 0`, `s_{n+1} + aₙ = sₙ + bₙ`) bounded by some `r < 1`
  (`outerMeasureLtOneF`).
* **Infinite.**  `ω` injects into `X` (`infiniteF`; ZFC-equivalent to "not
  finite" by choice).
* **Independent.**  `∀ x y ∈ X, x ≠ y → x ∉ A(y)` (`independentF`). -/

/-- `x < y`, for an order relation `lt` given as a set of ordered pairs. -/
def ltF (lt x y : Tm) : Fm := memF (pairT x y) lt

/-- `x ≤ y`, i.e. `x < y ∨ x = y`. -/
def leF (lt x y : Tm) : Fm := orF (ltF lt x y) (eqF x y)

/-- `op` is a binary operation on `R`: every pair `(x, y) ∈ R × R` has exactly one
`op`-value, and it lies in `R`. -/
def isOp2F (R op : Tm) : Fm :=
  allIn R fun x => allIn R fun y => exIn R fun z =>
    andF (app2F op (varT x) (varT y) (varT z))
      (allF fun z' => impF (app2F op (varT x) (varT y) (varT z')) (eqF (varT z') (varT z)))

/-- `(R, plus, times, lt, zero, one)` is a complete ordered field: `plus`, `times`
are binary operations on `R`, `zero, one ∈ R`, the field axioms, the axioms of a
total order compatible with `+` and `·`, and Dedekind completeness (every
nonempty subset of `R` with an upper bound has a least upper bound). -/
def completeOrderedFieldF (R plus times lt zero one : Tm) : Fm :=
  andsF [
    isOp2F R plus,
    isOp2F R times,
    memF zero R,
    memF one R,
    -- `+` is associative: x + y = u → u + z = v → y + z = w → x + w = w' → v = w'
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F plus (varT x) (varT y) (varT u)) <| impF (app2F plus (varT u) (varT z) (varT v)) <|
        impF (app2F plus (varT y) (varT z) (varT w)) <| impF (app2F plus (varT x) (varT w) (varT w')) <|
        eqF (varT v) (varT w'),
    -- `+` is commutative
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F plus (varT x) (varT y) (varT u)) (app2F plus (varT y) (varT x) (varT u)),
    -- x + 0 = x
    allIn R fun x => app2F plus (varT x) zero (varT x),
    -- additive inverses
    allIn R fun x => exIn R fun y => app2F plus (varT x) (varT y) zero,
    -- `·` is associative
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun w' =>
        impF (app2F times (varT x) (varT y) (varT u)) <| impF (app2F times (varT u) (varT z) (varT v)) <|
        impF (app2F times (varT y) (varT z) (varT w)) <| impF (app2F times (varT x) (varT w) (varT w')) <|
        eqF (varT v) (varT w'),
    -- `·` is commutative
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (app2F times (varT x) (varT y) (varT u)) (app2F times (varT y) (varT x) (varT u)),
    -- x · 1 = x
    allIn R fun x => app2F times (varT x) one (varT x),
    -- multiplicative inverses of nonzero elements
    allIn R fun x => impF (notF (eqF (varT x) zero)) (exIn R fun y => app2F times (varT x) (varT y) one),
    -- 0 ≠ 1
    notF (eqF zero one),
    -- distributivity: y + z = u → x · u = v → x · y = w → x · z = t → w + t = t' → v = t'
    allIn R fun x => allIn R fun y => allIn R fun z =>
      allF fun u => allF fun v => allF fun w => allF fun t => allF fun t' =>
        impF (app2F plus (varT y) (varT z) (varT u)) <| impF (app2F times (varT x) (varT u) (varT v)) <|
        impF (app2F times (varT x) (varT y) (varT w)) <| impF (app2F times (varT x) (varT z) (varT t)) <|
        impF (app2F plus (varT w) (varT t) (varT t')) <| eqF (varT v) (varT t'),
    -- `<` is irreflexive
    allIn R fun x => notF (ltF lt (varT x) (varT x)),
    -- `<` is transitive
    allIn R fun x => allIn R fun y => allIn R fun z =>
      impF (ltF lt (varT x) (varT y)) <| impF (ltF lt (varT y) (varT z)) <| ltF lt (varT x) (varT z),
    -- `<` is total
    allIn R fun x => allIn R fun y =>
      orF (ltF lt (varT x) (varT y)) (orF (eqF (varT x) (varT y)) (ltF lt (varT y) (varT x))),
    -- `<` is compatible with `+`: x < y → x + z = u → y + z = v → u < v
    allIn R fun x => allIn R fun y => allIn R fun z => allF fun u => allF fun v =>
      impF (ltF lt (varT x) (varT y)) <| impF (app2F plus (varT x) (varT z) (varT u)) <|
      impF (app2F plus (varT y) (varT z) (varT v)) <| ltF lt (varT u) (varT v),
    -- products of positive elements are positive: 0 < x → 0 < y → x · y = u → 0 < u
    allIn R fun x => allIn R fun y => allF fun u =>
      impF (ltF lt zero (varT x)) <| impF (ltF lt zero (varT y)) <|
      impF (app2F times (varT x) (varT y) (varT u)) <| ltF lt zero (varT u),
    -- Dedekind completeness: every nonempty bounded-above `S ⊆ R` has a least upper bound
    allIn (powT R) fun S =>
      impF (notF (eqF (varT S) empT)) <|
      impF (exIn R fun b => allIn (varT S) fun s => leF lt (varT s) (varT b)) <|
      exIn R fun u =>
        andF (allIn (varT S) fun s => leF lt (varT s) (varT u))
          (allIn R fun v => impF (allIn (varT S) fun s => leF lt (varT s) (varT v))
            (leF lt (varT u) (varT v)))
  ]

/-- `S` is bounded (above and below) in `(R, <)`: `∃ m₁ m₂ ∈ R, ∀ y ∈ S, m₁ < y < m₂`.
This renders `Bornology.IsBounded (A x)`. -/
def boundedF (R lt S : Tm) : Fm :=
  exIn R fun m₁ => exIn R fun m₂ => allIn S fun y =>
    andF (ltF lt (varT m₁) (varT y)) (ltF lt (varT y) (varT m₂))

/-- The Lebesgue outer measure of `S ⊆ R` is `< 1`: there are sequences
`a, b : ω → R` with `aₙ < bₙ`, such that the open intervals `(aₙ, bₙ)` cover `S`,
and whose total length `∑ₙ (bₙ - aₙ)` is `< 1`; the total length is expressed
through the partial sums `s : ω → R`, `s 0 = 0`, `s (n+1) + aₙ = s n + bₙ`, all of
which are `≤ r` for some `r < 1`.  This renders `volume.toOuterMeasure (A x) < 1`. -/
def outerMeasureLtOneF (R plus lt zero one S : Tm) : Fm :=
  exF fun a => exF fun b => exF fun s => andsF [
    isFunF omT R (varT a),
    isFunF omT R (varT b),
    isFunF omT R (varT s),
    -- the intervals are nondegenerate: ∀ n ∈ ω, aₙ < bₙ
    allIn omT fun n => allF fun u => allF fun v =>
      impF (appF (varT a) (varT n) (varT u)) <| impF (appF (varT b) (varT n) (varT v)) <|
      ltF lt (varT u) (varT v),
    -- they cover `S`: ∀ y ∈ S, ∃ n ∈ ω, aₙ < y < bₙ
    allIn S fun y => exIn omT fun n => exF fun u => exF fun v =>
      andF (appF (varT a) (varT n) (varT u)) <| andF (appF (varT b) (varT n) (varT v)) <|
      andF (ltF lt (varT u) (varT y)) (ltF lt (varT y) (varT v)),
    -- s 0 = 0
    appF (varT s) empT zero,
    -- s (n+1) + aₙ = s n + bₙ
    allIn omT fun n => allF fun m => impF (succF (varT n) (varT m)) <|
      allF fun u => allF fun v => allF fun w => allF fun w' => allF fun t => allF fun t' =>
        impF (appF (varT a) (varT n) (varT u)) <| impF (appF (varT b) (varT n) (varT v)) <|
        impF (appF (varT s) (varT n) (varT w)) <| impF (appF (varT s) (varT m) (varT w')) <|
        impF (app2F plus (varT w') (varT u) (varT t)) <| impF (app2F plus (varT w) (varT v) (varT t')) <|
        eqF (varT t) (varT t'),
    -- the partial sums are bounded by some r < 1
    exIn R fun r => andF (ltF lt (varT r) one)
      (allIn omT fun n => allF fun w => impF (appF (varT s) (varT n) (varT w)) (leF lt (varT w) (varT r)))
  ]

/-- `X` is infinite: `ω` injects into `X`.  This renders `X.Infinite`. -/
def infiniteF (X : Tm) : Fm :=
  exF fun f => andF (isFunF omT X (varT f))
    (allIn omT fun n => allIn omT fun m => allF fun u =>
      impF (appF (varT f) (varT n) (varT u)) <| impF (appF (varT f) (varT m) (varT u)) <|
      eqF (varT n) (varT m))

/-- `X` is independent for the family `A`: `∀ x y ∈ X, x ≠ y → x ∉ A(y)`.
This renders `X.Pairwise (fun x y => x ∉ A y)`. -/
def independentF (A X : Tm) : Fm :=
  allIn X fun x => allIn X fun y => impF (notF (eqF (varT x) (varT y)))
    (allF fun Ay => impF (appF A (varT y) (varT Ay)) (notF (memF (varT x) (varT Ay))))

/-- The Erdős property for the complete ordered field `(R, plus, times, lt, zero, one)`:
for every function `A : R → 𝒫(R)` such that every `A(x)` is bounded and has outer
measure `< 1`, there is an infinite independent `X ⊆ R`. -/
def erdosPropertyF (R plus lt zero one : Tm) : Fm :=
  allF fun A => impF (isFunF R (powT R) (varT A)) <|
    impF (allIn R fun x => allF fun Ax => impF (appF (varT A) (varT x) (varT Ax))
      (andF (boundedF R lt (varT Ax)) (outerMeasureLtOneF R plus lt zero one (varT Ax)))) <|
    exIn (powT R) fun X => andF (infiniteF (varT X)) (independentF (varT A) (varT X))

set_option linter.dupNamespace false in
/-- **Erdős problem #501, first question, as a sentence of `L`**: for every complete
ordered field `(R, +, ·, <, 0, 1)`, every family `⟨A_x : x ∈ R⟩` of bounded subsets
of `R` of outer measure `< 1` has an infinite independent set. -/
def Erdos501 : L.Sentence :=
  toSentence <|
    allF fun R => allF fun plus => allF fun times => allF fun lt => allF fun zeroR => allF fun oneR =>
      impF (completeOrderedFieldF (varT R) (varT plus) (varT times) (varT lt) (varT zeroR) (varT oneR))
        (erdosPropertyF (varT R) (varT plus) (varT lt) (varT zeroR) (varT oneR))

/-! ### The standard interpretation in Mathlib's `ZFSet` -/

/-- Mathlib's `ZFSet` as an `L`-structure: `∅ ↦ ∅`, `ω ↦ ω`, `𝒫 ↦ powerset`,
`⋃ ↦ sUnion`, `(·,·) ↦ Kuratowski pair`, `∈ ↦ ∈`. -/
noncomputable instance zfsetStructure : L.Structure ZFSet.{0} where
  funMap {n} f xs :=
    match n, f, xs with
    | _, Func.emptyset, _ => ∅
    | _, Func.omega, _ => ZFSet.omega
    | _, Func.powerset, xs => ZFSet.powerset (xs 0)
    | _, Func.union, xs => ZFSet.sUnion (xs 0)
    | _, Func.pair, xs => ZFSet.pair (xs 0) (xs 1)
  RelMap {n} r xs :=
    match n, r, xs with
    | _, Rel.mem, xs => xs 0 ∈ xs 1

end Erdos501.FOL
end Mod_Erdos501_FOL_Statement

section Mod_Erdos501_FOL_Translate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# From Mathlib's first-order logic to Flypitch's

The Challenge states the results in Mathlib's `ModelTheory` (language `Erdos501.FOL.L`), while the
proofs live in the Flypitch development (language `L_ZFC`, `Fol.bounded_formula`, `Fol.Structure`).
This file translates:

* `trT`, `tr` — Mathlib terms/formulas over `L` (variables by de Bruijn *level*, `Fin.snoc`-style
  contexts) into Flypitch bounded terms/formulas over `L_ZFC` (variables by de Bruijn *index*,
  `DVec.cons`-style contexts, index `0` innermost): level `ℓ` at depth `n` becomes index `n - 1 - ℓ`;
* `toM S` — a Flypitch structure `S : Fol.Structure L_ZFC` as an `L`-structure on `S.carrier`;
* `realize_tr` — realization commutes with the translation:
  `φ.Realize xs ↔ realize_bounded_formula (dvecOfCtx xs) (tr φ)`.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL

/-! ### Symbols -/

/-- Function symbols of `L` as function symbols of Flypitch's `L_ZFC`. -/
def funcToF : ∀ {n : ℕ}, Func n → L_ZFC.functions n
  | _, Func.emptyset => ZFC_func.emptyset
  | _, Func.omega => ZFC_func.ω
  | _, Func.powerset => ZFC_func.P
  | _, Func.union => ZFC_func.Union
  | _, Func.pair => ZFC_func.pr

/-- The relation symbol `∈` of `L` as the relation symbol `∈` of `L_ZFC`. -/
def relToF : ∀ {n : ℕ}, Rel n → L_ZFC.relations n
  | _, Rel.mem => ZFC_rel.ε

/-! ### Vectors -/

/-- A `Fin n`-indexed family as a `DVec`, in order (head = index `0`).  Used for the arguments of
function and relation symbols. -/
def dvecOfFn {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → DVec α n
  | 0, _ => DVec.nil
  | _ + 1, xs => DVec.cons (xs 0) (dvecOfFn (xs ∘ Fin.succ))

/-- A variable context `xs : Fin n → α` (Mathlib style, `xs i` = the variable of level `i`) as a
Flypitch context (`DVec.cons`-style, head = the innermost variable): the *reversed* vector
`[xs (n-1), …, xs 0]`. -/
def dvecOfCtx {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → DVec α n
  | 0, _ => DVec.nil
  | n + 1, xs => DVec.cons (xs (Fin.last n)) (dvecOfCtx (xs ∘ Fin.castSucc))

@[simp] lemma dvecOfCtx_zero {α : Type*} (xs : Fin 0 → α) : dvecOfCtx xs = DVec.nil := rfl

@[simp] lemma dvecOfCtx_snoc {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) :
    dvecOfCtx (Fin.snoc xs a) = DVec.cons a (dvecOfCtx xs) := by
  simp [dvecOfCtx, Fin.snoc_last]

lemma dvecOfCtx_nth {α : Type*} : ∀ {n : ℕ} (xs : Fin n → α) (ℓ : ℕ) (h : ℓ < n),
    (dvecOfCtx xs).nth (n - 1 - ℓ) (by omega) = xs ⟨ℓ, h⟩
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, xs, ℓ, h => by
    rcases Nat.lt_or_ge ℓ n with hℓ | hℓ
    · have e : n + 1 - 1 - ℓ = (n - 1 - ℓ) + 1 := by omega
      simp only [dvecOfCtx, e, DVec.nth]
      rw [dvecOfCtx_nth (xs ∘ Fin.castSucc) ℓ hℓ]
      simp [Fin.castSucc]
    · have e : ℓ = n := by omega
      subst e
      simp [dvecOfCtx, DVec.nth, Fin.last]

@[simp] lemma dvecOfFn_zero {α : Type*} (xs : Fin 0 → α) : dvecOfFn xs = DVec.nil := rfl
@[simp] lemma dvecOfFn_one {α : Type*} (xs : Fin 1 → α) : dvecOfFn xs = DVec.cons (xs 0) DVec.nil :=
  rfl
@[simp] lemma dvecOfFn_two {α : Type*} (xs : Fin 2 → α) :
    dvecOfFn xs = DVec.cons (xs 0) (DVec.cons (xs 1) DVec.nil) := rfl

/-! ### The translation of terms and formulas -/

/-- Translation of terms: variables of level `ℓ` at depth `n` become variables of index `n - 1 - ℓ`;
function symbols are translated symbol by symbol. -/
def trT {n : ℕ} : L.Term (Empty ⊕ Fin n) → bounded_term L_ZFC n
  | Term.var (Sum.inl e) => e.elim
  | Term.var (Sum.inr ⟨ℓ, _⟩) => bd_var ⟨n - 1 - ℓ, by omega⟩
  | Term.func Func.emptyset _ => ∅'
  | Term.func Func.omega _ => ω'
  | Term.func Func.powerset ts => Powerset (trT (ts 0))
  | Term.func Func.union ts => union' (trT (ts 0))
  | Term.func Func.pair ts => pair' (trT (ts 0)) (trT (ts 1))

/-- Translation of formulas (structural). -/
def tr : ∀ {n : ℕ}, L.BoundedFormula Empty n → bounded_formula L_ZFC n
  | _, BoundedFormula.falsum => bd_falsum
  | _, BoundedFormula.equal t₁ t₂ => bd_equal (trT t₁) (trT t₂)
  | _, BoundedFormula.rel Rel.mem ts => mem' (trT (ts 0)) (trT (ts 1))
  | _, BoundedFormula.imp φ ψ => bd_imp (tr φ) (tr ψ)
  | _, BoundedFormula.all φ => bd_all (tr φ)

@[simp] lemma tr_falsum {n : ℕ} : tr (⊥ : L.BoundedFormula Empty n) = bd_falsum := rfl
@[simp] lemma tr_imp {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    tr (φ.imp ψ) = bd_imp (tr φ) (tr ψ) := rfl
@[simp] lemma tr_all {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : tr φ.all = bd_all (tr φ) := rfl
@[simp] lemma tr_not {n : ℕ} (φ : L.BoundedFormula Empty n) : tr φ.not = bd_not (tr φ) := rfl
@[simp] lemma tr_inf {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    tr (φ ⊓ ψ) = bd_and (tr φ) (tr ψ) := rfl
@[simp] lemma tr_sup {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    tr (φ ⊔ ψ) = bd_or (tr φ) (tr ψ) := rfl
@[simp] lemma tr_iff {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    tr (φ.iff ψ) = bd_biimp (tr φ) (tr ψ) := rfl
@[simp] lemma tr_ex {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) : tr φ.ex = bd_ex (tr φ) := rfl
@[simp] lemma tr_equal {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    tr (Term.bdEqual t₁ t₂) = bd_equal (trT t₁) (trT t₂) := rfl
@[simp] lemma tr_mem {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    tr (Relations.boundedFormula₂ (Rel.mem : L.Relations 2) t₁ t₂) = mem' (trT t₁) (trT t₂) := rfl

/-! ### Flypitch structures as `L`-structures -/

/-- A Flypitch structure for `L_ZFC` as an `L`-structure on its carrier. -/
@[reducible] def toM (S : Fol.Structure L_ZFC) : L.Structure S.carrier where
  funMap f xs := S.fun_map (funcToF f) (dvecOfFn xs)
  RelMap r xs := S.rel_map (relToF r) (dvecOfFn xs)

attribute [local instance] toM

variable (S : Fol.Structure L_ZFC)

@[simp] lemma toM_funMap {n : ℕ} (f : Func n) (xs : Fin n → S.carrier) :
    Structure.funMap (L := L) (M := S.carrier) f xs = S.fun_map (funcToF f) (dvecOfFn xs) := rfl
@[simp] lemma toM_RelMap {n : ℕ} (r : Rel n) (xs : Fin n → S.carrier) :
    Structure.RelMap (L := L) (M := S.carrier) r xs = S.rel_map (relToF r) (dvecOfFn xs) := rfl

/-- Realization of translated terms. -/
theorem realize_trT {n : ℕ} (v : Empty → S.carrier) (xs : Fin n → S.carrier) :
    ∀ (t : L.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v xs) t = realize_bounded_term (dvecOfCtx xs) (trT t) DVec.nil
  | Term.var (Sum.inl e) => e.elim
  | Term.var (Sum.inr ⟨ℓ, h⟩) => by
    simp only [Term.realize, Sum.elim_inr, trT, realize_bounded_term]
    exact (dvecOfCtx_nth xs ℓ h).symm
  | Term.func Func.emptyset ts => by
    simp only [Term.realize, trT, toM_funMap, dvecOfFn_zero]
    rfl
  | Term.func Func.omega ts => by
    simp only [Term.realize, trT, toM_funMap, dvecOfFn_zero]
    rfl
  | Term.func Func.powerset ts => by
    simp only [Term.realize, trT, toM_funMap, dvecOfFn_one, realize_trT v xs (ts 0)]
    rfl
  | Term.func Func.union ts => by
    simp only [Term.realize, trT, toM_funMap, dvecOfFn_one, realize_trT v xs (ts 0)]
    rfl
  | Term.func Func.pair ts => by
    simp only [Term.realize, trT, toM_funMap, dvecOfFn_two, realize_trT v xs (ts 0),
      realize_trT v xs (ts 1)]
    rfl

/-- Realization of translated formulas. -/
theorem realize_tr (v : Empty → S.carrier) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → S.carrier),
      φ.Realize v xs ↔ realize_bounded_formula (dvecOfCtx xs) (tr φ) DVec.nil
  | _, BoundedFormula.falsum, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, xs => by
    simp only [BoundedFormula.Realize, tr, realize_bounded_formula, realize_trT S v xs]
  | _, BoundedFormula.rel Rel.mem ts, xs => by
    simp only [BoundedFormula.Realize, tr, toM_RelMap, dvecOfFn_two, realize_trT S v xs (ts 0),
      realize_trT S v xs (ts 1)]
    rfl
  | _, BoundedFormula.imp φ ψ, xs => by
    simp only [BoundedFormula.Realize, tr, realize_bounded_formula, realize_tr v φ xs,
      realize_tr v ψ xs]
  | _, BoundedFormula.all φ, xs => by
    simp only [BoundedFormula.Realize, tr, realize_bounded_formula]
    constructor
    · intro h x
      have := (realize_tr v φ (Fin.snoc xs x)).mp (h x)
      rwa [dvecOfCtx_snoc] at this
    · intro h x
      apply (realize_tr v φ (Fin.snoc xs x)).mpr
      rw [dvecOfCtx_snoc]
      exact h x

/-- Realization of translated sentences. -/
theorem realize_sentence_tr (φ : L.Sentence) : (S.carrier ⊨ φ) ↔ (S ⊨ₘ tr φ) := by
  unfold Sentence.Realize Formula.Realize
  exact realize_tr S default φ default

end Erdos501.FOL
end Mod_Erdos501_FOL_Translate

section Mod_Erdos501_FOL_Collection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The strong collection scheme: semantics on both sides

* `realize_collectionAxiom` — the two-valued meaning of the Mathlib-side collection axiom
  `collectionAxiom n ψ` (Challenge / `Erdos501.FOL.Statement`) in any `L`-structure;
* `realize_axiom_of_collection` — the two-valued meaning of Flypitch's `axiom_of_collection ϕ`;
* `toM_realize_collectionAxiom` — a Flypitch structure satisfying Flypitch's scheme (for the
  translated formula `tr ψ`) satisfies the Mathlib-side instance for `ψ`.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL

/-! ### `Fin.snoc` by value -/

section snoc

variable {M : Type*}

lemma snoc_of_lt {n : ℕ} (p : Fin n → M) (x : M) (i : Fin (n + 1)) (h : (i : ℕ) < n) :
    (Fin.snoc p x : Fin (n + 1) → M) i = p ⟨i, h⟩ := by
  simp only [Fin.snoc, h, dite_true, cast_eq]
  rfl

lemma snoc_of_eq {n : ℕ} (p : Fin n → M) (x : M) (i : Fin (n + 1)) (h : (i : ℕ) = n) :
    (Fin.snoc p x : Fin (n + 1) → M) i = x := by
  simp only [Fin.snoc, h, lt_self_iff_false, dite_false, cast_eq]

/-- The variable map of `liftAt n' m`. -/
abbrev liftFun (n' m k : ℕ) : Fin k → Fin (k + n') :=
  fun i => if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n'

set_option linter.unusedSimpArgs false in
lemma comp_liftFun₁ {n : ℕ} (xs : Fin (n + 1) → M) (x y : M) :
    (Fin.snoc (Fin.snoc xs x) y ∘ liftFun 1 n (n + 2)) = Fin.snoc (Fin.snoc (Fin.init xs) x) y := by
  funext i
  simp only [Function.comp, liftFun]
  by_cases hi : (i : ℕ) < n
  · simp only [hi, ite_true]
    rw [snoc_of_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ (by omega)]
    rfl
  · simp only [hi, ite_false]
    rcases Nat.lt_or_ge (i : ℕ) (n + 1) with hi' | hi'
    · have hi'' : (i : ℕ) = n := by omega
      rw [snoc_of_lt _ _ _ (by simp only [Fin.val_addNat]; omega),
        snoc_of_eq _ _ _ (by simp only [Fin.val_mk, Fin.val_addNat]; omega),
        snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ (by omega)]
    · have hi'' : (i : ℕ) = n + 1 := by omega
      rw [snoc_of_eq _ _ _ (by simp only [Fin.val_addNat]; omega), snoc_of_eq _ _ _ (by omega)]

set_option linter.unusedSimpArgs false in
lemma comp_liftFun₂ {n : ℕ} (xs : Fin (n + 1) → M) (v x y : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs v) x) y ∘ liftFun 2 n (n + 2)) =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y := by
  funext i
  simp only [Function.comp, liftFun]
  by_cases hi : (i : ℕ) < n
  · simp only [hi, ite_true]
    rw [snoc_of_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ (by omega)]
    rfl
  · simp only [hi, ite_false]
    rcases Nat.lt_or_ge (i : ℕ) (n + 1) with hi' | hi'
    · have hi'' : (i : ℕ) = n := by omega
      rw [snoc_of_lt _ _ _ (by simp only [Fin.val_addNat]; omega),
        snoc_of_eq _ _ _ (by simp only [Fin.val_mk, Fin.val_addNat]; omega),
        snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ (by omega)]
    · have hi'' : (i : ℕ) = n + 1 := by omega
      rw [snoc_of_eq _ _ _ (by simp only [Fin.val_addNat]; omega), snoc_of_eq _ _ _ (by omega)]

set_option linter.unusedSimpArgs false in
lemma comp_liftFun₃ {n : ℕ} (xs : Fin (n + 1) → M) (v y x y' : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs v) y) x) y' ∘ liftFun 3 n (n + 2)) =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y' := by
  funext i
  simp only [Function.comp, liftFun]
  by_cases hi : (i : ℕ) < n
  · simp only [hi, ite_true]
    rw [snoc_of_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by simp only [Fin.val_mk, Fin.val_castAdd]; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ (by omega)]
    rfl
  · simp only [hi, ite_false]
    rcases Nat.lt_or_ge (i : ℕ) (n + 1) with hi' | hi'
    · have hi'' : (i : ℕ) = n := by omega
      rw [snoc_of_lt _ _ _ (by simp only [Fin.val_addNat]; omega),
        snoc_of_eq _ _ _ (by simp only [Fin.val_mk, Fin.val_addNat]; omega),
        snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ (by omega)]
    · have hi'' : (i : ℕ) = n + 1 := by omega
      rw [snoc_of_eq _ _ _ (by simp only [Fin.val_addNat]; omega), snoc_of_eq _ _ _ (by omega)]

end snoc

/-! ### The Mathlib side -/

section mathlib

variable {M : Type*} [L.Structure M]

/-- `a ∈ b` in an `L`-structure. -/
def memM (a b : M) : Prop := Structure.RelMap (L := L) Rel.mem ![a, b]

/-- The meaning of `collectionAxiom n ψ`: for all parameters `p` and all `u`, if every `x ∈ u`
has a `y` with `ψ p x y`, then there is `v` with `∀ x ∈ u, ∃ y ∈ v, ψ p x y` and
`∀ y ∈ v, ∃ x ∈ u, ψ p x y`.  (The parameters and `u` are packed as `xs : Fin (n + 1) → M`.) -/
theorem realize_collectionAxiom (n : ℕ) (ψ : L.BoundedFormula Empty (n + 2)) :
    (M ⊨ collectionAxiom n ψ) ↔
      ∀ xs : Fin (n + 1) → M,
        (∀ x, memM x (xs (Fin.last n)) →
          ∃ y, ψ.Realize default (Fin.snoc (Fin.snoc (Fin.init xs) x) y)) →
        ∃ v, (∀ x, memM x (xs (Fin.last n)) →
                ∃ y, memM y v ∧ ψ.Realize default (Fin.snoc (Fin.snoc (Fin.init xs) x) y)) ∧
             (∀ y, memM y v →
                ∃ x, memM x (xs (Fin.last n)) ∧
                  ψ.Realize default (Fin.snoc (Fin.snoc (Fin.init xs) x) y)) := by
  unfold collectionAxiom memM
  simp only [Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr]
  simp only [BoundedFormula.realize_liftAt (show n ≤ n + 2 by omega)]
  simp only [comp_liftFun₁, comp_liftFun₂, comp_liftFun₃]
  simp (disch := simp +arith [Fin.val_mk]) only [snoc_of_lt, snoc_of_eq]
  simp only [exists_eq_left]
  rfl

end mathlib

/-! ### The Flypitch side -/

section flypitch

variable (S : Fol.Structure L_ZFC)

/-- `a ∈ b` in a Flypitch structure for `L_ZFC`. -/
def memS (a b : S.carrier) : Prop := S.rel_map ZFC_rel.ε (DVec.cons a (DVec.cons b DVec.nil))

variable {S}

@[simp] lemma realize_mem' {n : ℕ} (v : DVec S n) (t₁ t₂ : bounded_term L_ZFC n) :
    realize_bounded_formula v (mem' t₁ t₂) DVec.nil ↔
      memS S (realize_bounded_term v t₁ DVec.nil) (realize_bounded_term v t₂ DVec.nil) :=
  Iff.rfl

/-- The meaning of Flypitch's `axiom_of_collection ϕ`, `ϕ : bounded_formula L_ZFC (n + 2)` with
`&0 = y`, `&1 = x` and `&2, …` the parameters. -/
theorem realize_axiom_of_collection [Nonempty S] {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 2)) :
    (S ⊨ₘ axiom_of_collection ϕ) ↔
      ∀ (u : S) (xs : DVec S n),
        (∀ x, memS S x u →
          ∃ y, realize_bounded_formula (DVec.cons y (DVec.cons x xs)) ϕ DVec.nil) →
        ∃ v, (∀ x, memS S x u → ∃ y, memS S y v ∧
                realize_bounded_formula (DVec.cons y (DVec.cons x xs)) ϕ DVec.nil) ∧
             (∀ y, memS S y v → ∃ x, memS S x u ∧
                realize_bounded_formula (DVec.cons y (DVec.cons x xs)) ϕ DVec.nil) := by
  simp only [axiom_of_collection, realize_sentence_bd_alls]
  constructor
  · intro h u xs
    have := h (DVec.cons u xs)
    simpa only [realize_bounded_formula_imp, realize_bounded_formula, realize_bounded_formula_ex,
      realize_bounded_formula_and, realize_mem', realize_bounded_term, DVec.nth,
      realize_formula_insert_lift2, realize_lift2_at2, realize_lift3_at2,
      realize_subst_formula0_erdos] using this
  · intro h xs
    cases xs with
    | cons u xs =>
      simpa only [realize_bounded_formula_imp, realize_bounded_formula, realize_bounded_formula_ex,
        realize_bounded_formula_and, realize_mem', realize_bounded_term, DVec.nth,
        realize_formula_insert_lift2, realize_lift2_at2, realize_lift3_at2,
        realize_subst_formula0_erdos] using h u xs

end flypitch

/-! ### Transfer -/

section transfer

variable (S : Fol.Structure L_ZFC)

attribute [local instance] toM

lemma memM_toM (a b : S.carrier) : memM (M := S.carrier) a b ↔ memS S a b := Iff.rfl

/-- If `S` satisfies Flypitch's collection axiom for `tr ψ`, then `toM S` satisfies the Mathlib-side
collection axiom for `ψ`. -/
theorem toM_realize_collectionAxiom [Nonempty S] {n : ℕ} (ψ : L.BoundedFormula Empty (n + 2))
    (h : S ⊨ₘ axiom_of_collection (tr ψ)) : S.carrier ⊨ collectionAxiom n ψ := by
  rw [realize_collectionAxiom]
  rw [realize_axiom_of_collection] at h
  intro xs
  have key : ∀ x y : S.carrier,
      ψ.Realize default (Fin.snoc (Fin.snoc (Fin.init xs) x) y) ↔
        realize_bounded_formula (DVec.cons y (DVec.cons x (dvecOfCtx (Fin.init xs)))) (tr ψ)
          DVec.nil := by
    intro x y
    rw [realize_tr S default ψ, dvecOfCtx_snoc, dvecOfCtx_snoc]
  simp only [key, memM_toM]
  exact h (xs (Fin.last n)) (dvecOfCtx (Fin.init xs))

end transfer

end Erdos501.FOL
end Mod_Erdos501_FOL_Collection

section Mod_Erdos501_FOL_Axioms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Models of Flypitch's `ZFC` are models of the Mathlib-side `ZFC`

The Mathlib-side theory `Erdos501.FOL.ZFC` (Challenge / `Erdos501.FOL.Statement`) mirrors
Flypitch's `ZFC` axiom by axiom.  The eight fixed axioms translate to Flypitch's *by
definitional unfolding* (`tr axiomOfEmptyset = axiom_of_emptyset` etc. are all `rfl`), and the
strong collection scheme is transferred semantically (`Erdos501.FOL.Collection`).  Hence every
Flypitch structure `S` satisfying Flypitch's `ZFC` gives an `L`-structure `toM S` satisfying `ZFC`
(`toM_models_ZFC`).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL

/-! ### The fixed axioms translate to Flypitch's -/

theorem tr_axiomOfEmptyset : tr axiomOfEmptyset = axiom_of_emptyset := rfl
theorem tr_axiomOfOrderedPairs : tr axiomOfOrderedPairs = axiom_of_ordered_pairs := rfl
theorem tr_axiomOfExtensionality : tr axiomOfExtensionality = axiom_of_extensionality := rfl
theorem tr_axiomOfUnion : tr axiomOfUnion = axiom_of_union := rfl
theorem tr_axiomOfPowerset : tr axiomOfPowerset = axiom_of_powerset := rfl
theorem tr_axiomOfInfinity : tr axiomOfInfinity = axiom_of_infinity := rfl
theorem tr_axiomOfRegularity : tr axiomOfRegularity = axiom_of_regularity := rfl
theorem tr_zornsLemma : tr zornsLemma = zorns_lemma := rfl

/-! ### Membership in Flypitch's `ZFC` -/

lemma axiom_of_emptyset_mem_ZFC : axiom_of_emptyset ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_ordered_pairs_mem_ZFC : axiom_of_ordered_pairs ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_extensionality_mem_ZFC : axiom_of_extensionality ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_union_mem_ZFC : axiom_of_union ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_powerset_mem_ZFC : axiom_of_powerset ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_infinity_mem_ZFC : axiom_of_infinity ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_regularity_mem_ZFC : axiom_of_regularity ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma zorns_lemma_mem_ZFC : zorns_lemma ∈ _root_.ZFC := by simp [_root_.ZFC]
lemma axiom_of_collection_mem_ZFC {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 2)) :
    axiom_of_collection ϕ ∈ _root_.ZFC := by
  simp only [_root_.ZFC, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  exact Or.inr ⟨n, ϕ, rfl⟩

/-! ### The transfer -/

section

variable (S : Fol.Structure L_ZFC)

attribute [local instance] toM

/-- A Flypitch structure satisfying Flypitch's `ZFC` is, as an `L`-structure, a model of the
Mathlib-side `ZFC`. -/
theorem toM_models_ZFC [Nonempty S.carrier] (h : S ⊨ₜ _root_.ZFC) : S.carrier ⊨ ZFC := by
  refine ⟨fun φ hφ => ?_⟩
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_range] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, ψ, rfl⟩
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfEmptyset ▸ h axiom_of_emptyset_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr
      (tr_axiomOfOrderedPairs ▸ h axiom_of_ordered_pairs_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr
      (tr_axiomOfExtensionality ▸ h axiom_of_extensionality_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfUnion ▸ h axiom_of_union_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfPowerset ▸ h axiom_of_powerset_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfInfinity ▸ h axiom_of_infinity_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfRegularity ▸ h axiom_of_regularity_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_zornsLemma ▸ h zorns_lemma_mem_ZFC)
  · exact toM_realize_collectionAxiom S ψ (h (axiom_of_collection_mem_ZFC (tr ψ)))

end

end Erdos501.FOL
end Mod_Erdos501_FOL_Axioms


