-- Prove2me | Definitions.hex_db.hex_c5.Def_ZFC_pair_prod
-- name    : ZFC_pair_prod
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:26:44.590612+00:00
-- url     : https://prove2.me/theorems/dbc5b5c8-bfbd-5190-aec0-4b64e4f2e0a7
-- title:
--   Kuratowski pairs, Cartesian product and the set of functions `ZFC.funs`
-- statement:
--   Ordered pairs and functions as sets: the **Kuratowski pair** $\mathrm{pair}\ a\ b = \{\{a\}, \{a, b\}\}$, the pair separation `pairSep` ($\{(a,b) \in x \times y \mid p\ a\ b\}$), the **Cartesian product** $x \times y$, the predicate `IsFunc x y f` saying $f$ is a set-function $x \to y$, and the function set `funs x y` ($y^x$). Also the instances recording that singleton, insertion and pairing are definable.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
import Definitions.hex_d1.hex_c7.Def_ZFC_ops
import Definitions.hex_2a.hex_09.Def_ZFC_definable

/-!
# Kuratowski pairs, Cartesian product and the set of functions `ZFC.funs`

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

variable {x y z : ZFC.{u}}

open PSet

/-- Kuratowski ordered pair -/
def pair (x y : ZFC.{u}) : ZFC.{u} :=
  {{x}, {x, y}}

/-- A subset of pairs `{(a, b) ∈ x × y | p a b}` -/
def pairSep (p : ZFC.{u} → ZFC.{u} → Prop) (x y : ZFC.{u}) : ZFC.{u} :=
  (powerset (powerset (x ∪ y))).sep fun z => ∃ a ∈ x, ∃ b ∈ y, z = pair a b ∧ p a b

/-- The Cartesian product, `{(a, b) | a ∈ x, b ∈ y}` -/
def prod : ZFC.{u} → ZFC.{u} → ZFC.{u} :=
  pairSep fun _ _ => True

/-- `isFunc x y f` is the assertion that `f` is a subset of `x × y` which relates to each element
of `x` a unique element of `y`, so that we can consider `f` as a ZFC function `x → y`. -/
def IsFunc (x y f : ZFC.{u}) : Prop :=
  f ⊆ prod x y ∧ ∀ z : ZFC.{u}, z ∈ x → ∃! w, pair z w ∈ f

/-- `funs x y` is `y ^ x`, the set of all set functions `x → y` -/
def funs (x y : ZFC.{u}) : ZFC.{u} :=
  ZFC.sep (IsFunc x y) (powerset (prod x y))

instance : Definable₁ ({·}) := .mk ({·}) (fun _ ↦ rfl)
instance : Definable₂ insert := .mk insert (fun _ _ ↦ rfl)
instance : Definable₂ pair := inferInstanceAs <| Definable₂ fun x y ↦ {{x}, {x, y}}

end ZFC


