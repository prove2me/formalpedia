-- Prove2me | Definitions.hex_ba.hex_24.Def_conleche_set_theory_core
-- name    : conleche_set_theory_core
-- status  : Definition
-- author  : @LG
-- created : 2026-11-29T02:50:41.330128+00:00
-- url     : https://prove2.me/theorems/ba248541-caa7-50eb-88fd-4a4d4b1549da
-- title:
--   The ConLeche axiomatic core: Equinumerous, IsTGUniverse, and the SetTheory class
-- statement:
--   **The ConLeche axiomatic core: `Equinumerous`, `IsTGUniverse`, and the `SetTheory` class.** Verbatim transcription of `ConLeche/SetTheory/Core.lean` (leanprover/con-leche, commit `4d3983423b57b7aa127118e1677517e5b40b959e`; the file's four `Subset` lemmas are lifted out as separate theorem items of this mission): "The `SetTheory` class below is the *entire* axiomatic interface of the consistency proof; every operator and law the model construction uses is *derived* from it, never assumed. The set-theoretic axioms are **extensionality, pairing, union, power set, regularity, the replacement scheme, and an $\omega$-chain of Grothendieck universes** $univChain\ 0 \in univChain\ 1 \in \dots$ — universehood stated as the matrix of Tarski's Axiom A (A. Tarski, *Über unerreichbare Kardinalzahlen*, Fund. Math. 30 (1938), 68–89) strengthened with a transitivity clause, i.e. as Grothendieck universes (SGA 4, Exp. I, Appendix). Infinity and choice are derivable and therefore absent."
--
--   The bundle defines:
--   - `ConLeche.Equinumerous mem y u` — "`y` and `u` are equinumerous: some (meta-level) function restricts to a bijection from the members of `y` onto the members of `u`. This is the notion Tarski's Axiom A is stated with; using a Lean-level function keeps ordered pairs out of the core (a first-order presentation instead describes set-level bijections by formulas).";
--   - `ConLeche.IsTGUniverse mem u` — "the matrix of Tarski's Axiom A (Tarski 1938), strengthened with the transitivity clause: `u` is a Grothendieck universe (SGA 4, Exp. I, Appendix)", in four clauses: (1) *transitivity* — "members of members are members — the clause that distinguishes a Grothendieck universe from a bare Tarski one"; (2) "subsets of members are members"; (3) "power sets stay inside: some member contains all subsets of a member (with clause 2 this makes `power y` itself a member)"; (4) *inaccessibility* — "a subset of `u` is equinumerous with `u` or a member";
--   - the **class** `ConLeche.SetTheory (V : Type u)` — "a model of set theory of exactly the strength the checker needs: membership, the six ZF⁻ axioms (extensionality, pairing, union, power set, regularity, Lean-level replacement), and an $\omega$-chain of Grothendieck universes" — with fields `Mem`, `ext`, `upair`/`mem_upair`, `sUnion`/`mem_sUnion`, `power`/`mem_power`, `regularity`, `image`/`mem_image`, `univChain`/`univChain_mem`/`univChain_tg`;
--   - the `SetTheory.Subset` definition with the scoped notations $z \inˢ x$ and $x \subseteqˢ y$.
--
--   The source also documents its deviations from a first-order presentation: **replacement is a Lean-level scheme** ("the image operator takes an arbitrary function `V → V`. This is the usual strengthening when the ambient logic can quantify over class functions; $V_\kappa$ for $\kappa$ inaccessible still satisfies it"); **choice is not a field** ("the ambient logic is Lean with `Classical.choice`, and every set-level form of choice over `V` ... is a *theorem* — replacement applied to a classically chosen selector. Asserting it here would add redundant axiomatic content; global choice is supplied by the meta-logic, not by this class"); and **no `nonempty` field** ("first-order logic's nonempty domain is implied: `univChain` already exhibits elements of `V`"). "Everything else — the empty set, separation, ordered pairs, infinity, function graphs, the universe tower, quotients — is constructed in `ConLeche/SetTheory/Derive/*`."
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/SetTheory/Core.lean#L58-L155

import Mathlib

/-!
# The ConLeche axiomatic core: ZF⁻ plus an ω-chain of Grothendieck universes

Verbatim transcription of `ConLeche/SetTheory/Core.lean` (leanprover/con-leche,
commit `4d3983423b57b7aa127118e1677517e5b40b959e`), with the file's four
`Subset` lemmas lifted out as separate theorem items of the mission (they are
the file's theorems, not its definitions).

The `SetTheory` class below is the *entire* axiomatic interface of the
ConLeche consistency proof; every operator and law the model construction
uses is *derived* from it, never assumed.

The set-theoretic axioms are **extensionality, pairing, union, power set,
regularity, the replacement scheme, and an ω-chain of Grothendieck
universes** `univChain 0 ∈ univChain 1 ∈ …` — universehood stated as the
matrix of Tarski's Axiom A (A. Tarski, *Über unerreichbare Kardinalzahlen*,
Fund. Math. 30 (1938), 68–89) strengthened with a transitivity clause, i.e.
as Grothendieck universes (SGA 4, Exp. I, Appendix).  Infinity and choice
are derivable and therefore absent.
-/

namespace ConLeche

universe u

/-- `y` and `u` are equinumerous: some (meta-level) function restricts to
a bijection from the members of `y` onto the members of `u`.  This is the
notion Tarski's Axiom A is stated with; using a Lean-level function keeps
ordered pairs out of the core (a first-order presentation instead
describes set-level bijections by formulas). -/
def Equinumerous {V : Type u} (mem : V → V → Prop) (y u : V) : Prop :=
  ∃ f : V → V,
    (∀ z, mem z y → mem (f z) u) ∧
    (∀ z z', mem z y → mem z' y → f z = f z' → z = z') ∧
    (∀ w, mem w u → ∃ z, mem z y ∧ f z = w)

/-- The matrix of Tarski's Axiom A (Tarski 1938), strengthened with the
transitivity clause: `u` is a Grothendieck universe (SGA 4, Exp. I,
Appendix).  The four clauses, in order:

1. *transitivity*: members of members are members — the clause that
   distinguishes a Grothendieck universe from a bare Tarski one;
2. *subsets of members are members*;
3. *power sets stay inside*: some member contains all subsets of a
   member (with clause 2 this makes `power y` itself a member);
4. *inaccessibility*: a subset of `u` is equinumerous with `u` or a
   member. -/
def IsTGUniverse {V : Type u} (mem : V → V → Prop) (u : V) : Prop :=
  (∀ y z, mem y u → mem z y → mem z u) ∧
  (∀ y z, mem y u → (∀ w, mem w z → mem w y) → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, (∀ w, mem w z → mem w y) → mem z p) ∧
  (∀ y, (∀ w, mem w y → mem w u) → Equinumerous mem y u ∨ mem y u)

/-- A model of set theory of exactly the strength the ConLeche checker needs:
membership, the six ZF⁻ axioms (extensionality, pairing, union, power
set, regularity, Lean-level replacement), and an ω-chain of
Grothendieck universes.  Infinity is derivable; choice is inherited
from the meta-logic (`Classical.choice`). -/
class SetTheory (V : Type u) where
  /-- Set membership. -/
  Mem : V → V → Prop
  /-- Extensionality: sets with the same members are equal. -/
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  /-- Pairing: the unordered pair. -/
  upair : V → V → V
  /-- Characterization of the unordered pair. -/
  mem_upair : ∀ {z a b : V}, Mem z (upair a b) ↔ z = a ∨ z = b
  /-- Union: the union of the members. -/
  sUnion : V → V
  /-- Characterization of the union. -/
  mem_sUnion : ∀ {z x : V}, Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y
  /-- Power set. -/
  power : V → V
  /-- Characterization of the power set: members are the subsets. -/
  mem_power : ∀ {z x : V}, Mem z (power x) ↔ ∀ w, Mem w z → Mem w x
  /-- Regularity: every nonempty set has an `∈`-minimal member. -/
  regularity : ∀ x : V, (∃ y, Mem y x) → ∃ y, Mem y x ∧ ¬ ∃ z, Mem z y ∧ Mem z x
  /-- Replacement, as a Lean-level scheme: the image of a set under an
  arbitrary function `V → V`. -/
  image : (V → V) → V → V
  /-- Characterization of the replacement image. -/
  mem_image : ∀ {f : V → V} {a z : V}, Mem z (image f a) ↔ ∃ w, Mem w a ∧ z = f w
  /-- An ω-chain of Grothendieck universes: the sets interpreting the
  universe tower (Carneiro's ω-many inaccessibles; intended model
  `V_{κ n}`). -/
  univChain : Nat → V
  /-- The chain increases strictly: each universe is a member of the
  next. -/
  univChain_mem : ∀ n : Nat, Mem (univChain n) (univChain (n + 1))
  /-- Each chain member is a Grothendieck universe (Tarski's Axiom A
  matrix with transitivity, `IsTGUniverse`). -/
  univChain_tg : ∀ n : Nat, IsTGUniverse Mem (univChain n)

namespace SetTheory

@[inherit_doc] scoped infix:50 " ∈ˢ " => Mem

variable {V : Type u} [SetTheory V]

/-- Subset, from membership. -/
protected def Subset (x y : V) : Prop := ∀ z, z ∈ˢ x → z ∈ˢ y

@[inherit_doc] scoped infix:50 " ⊆ˢ " => SetTheory.Subset

end SetTheory

end ConLeche


