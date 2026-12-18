-- Prove2me | Definitions.hex_6d.hex_10.Def_P07_ControlExpansion
-- name    : P07_ControlExpansion
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:20:39.540283+00:00
-- url     : https://prove2.me/theorems/6d10efc2-1ed7-523f-941c-34e20969c525
-- title:
--   Negation-implication formulas and a complete control-selection tree
-- statement:
--   A Boolean formula syntax using variables, negation and implication; its value and syntax size; a formula-level multiplexer; and a complete tree selecting a formula from a list-indexed family of leaves.
-- source:
--   P07 control-expansion component. Standard multiplexer expansion; no claim of mathematical originality.

import Mathlib.Data.Nat.Basic

namespace ControlExpansion

inductive F where
  | var (i : ℕ)
  | neg (p : F)
  | imp (p q : F)

def value (v : ℕ → Bool) : F → Bool
  | .var i => v i
  | .neg p => !(value v p)
  | .imp p q => !(value v p) || value v q

def size : F → ℕ
  | .var _ => 1
  | .neg p => size p + 1
  | .imp p q => size p + size q + 1

def mux (t a b : F) : F :=
  F.neg (.imp (.imp t a) (.neg (.imp (.neg t) b)))

def render (leaf : List Bool → F) : List F → List Bool → F
  | [], acc => leaf acc
  | t :: ts, acc => mux t (render leaf ts (true :: acc)) (render leaf ts (false :: acc))

end ControlExpansion


