-- Prove2me | Definitions.hex_ab.hex_45.Def_B66P0901
-- name    : B66P0901
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:54.140822+00:00
-- url     : https://prove2.me/theorems/ab45d6b0-5cc1-553e-a5a3-ebadde34f8dc
-- title:
--   Five ternary boxes with balanced columns
-- statement:
--   A layout specifies five forbidden symbols in every coordinate, along with finite intersections and a 2:2:1 column condition.
-- source:
--   Formalized research result, inventory entry P09-01.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace P0901

abbrev Label := Fin 5
abbrev Symbol := Fin 3
abbrev Column := Label → Symbol
abbrev Word (d : ℕ) := Fin d → Symbol
abbrev Layout (d : ℕ) := Fin d → Column

def fiber (c : Column) (x : Symbol) : Finset Label := Finset.univ.filter fun v => c v=x

def balanced (c : Column) : Prop := ∃ x : Symbol, (fiber c x).card=1 ∧
  ∀ y : Symbol, y≠x → (fiber c y).card=2

instance (c : Column) : Decidable (balanced c) := inferInstanceAs (Decidable (∃ x : Symbol,
  (fiber c x).card=1 ∧ ∀ y : Symbol, y≠x → (fiber c y).card=2))

def fits {d : ℕ} (c : Layout d) (x : Word d) (v : Label) : Prop := ∀ j : Fin d,x j≠c j v
instance {d : ℕ} (c : Layout d) (x : Word d) (v : Label) : Decidable (fits c x v) :=
  inferInstanceAs (Decidable (∀ j : Fin d,x j≠c j v))

def covered {d : ℕ} (c : Layout d) : Finset (Word d) := Finset.univ.filter fun x => ∃ v, fits c x v

def overlap {d : ℕ} (c : Layout d) (T : Finset Label) : Finset (Word d) :=
  Finset.univ.filter fun x => ∀ v∈T,fits c x v

def bound (d : ℕ) : ℕ := 5*2^d-(10+2*(d%5))*2^(d/5)

end P0901


