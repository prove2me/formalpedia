-- Prove2me | Definitions.hex_75.hex_47.Def_QW01_Gates
-- name    : QW01_Gates
-- status  : Definition
-- author  : @mprotti
-- created : 2026-12-17T22:47:43.157484+00:00
-- url     : https://prove2.me/theorems/7547b514-84e4-5136-a582-915bf8b5383a
-- title:
--   Two-layer Clifford gate actions and admissible lifts
-- statement:
--   Define the local shift and clock words over $\mathbb F_p$, their two-site and three-site products, and the three pairs of input frames. A valid implementation consists of five actual unitary matrices. Each implements the specified local action on every two-site word up to a unit scalar. The five phases can vary independently subject to the unitary action.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, pp. 1–2, five gates and §1. AI-assisted derivation.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
namespace QW01
open scoped Matrix

abbrev Site (p : ℕ) := ZMod p
abbrev Word (p : ℕ) := Site p × Site p
abbrev Pair (p : ℕ) := Site p × Site p
abbrev Three (p : ℕ) := Site p × Site p × Site p
abbrev Labels (p : ℕ) := Word p × Word p × Word p
abbrev Bond (p : ℕ) := Matrix (Pair p) (Pair p) ℂ

structure Gates (p : ℕ) where
  g01 : Bond p
  g23 : Bond p
  g45 : Bond p
  g12 : Bond p
  g34 : Bond p

variable {p : ℕ} [Fact p.Prime]

def root (x : Site p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

def entry (u : Word p) (a b : Site p) : ℂ :=
  if a = b + u.1 then root (u.2 * b + u.1 * u.2 / 2) else 0

def word2 (v : Word p × Word p) : Bond p :=
  Matrix.of fun a b => entry v.1 a.1 b.1 * entry v.2 a.2 b.2

def word3 (v : Labels p) : Matrix (Three p) (Three p) ℂ :=
  Matrix.of fun a b => entry v.1 a.1 b.1 * entry v.2.1 a.2.1 b.2.1 *
    entry v.2.2 a.2.2 b.2.2

def unEven (i : Fin 3) (v : Word p) : Word p :=
  if i = 2 then ((7*v.1-2*v.2)/3, (-20*v.1+7*v.2)/3) else v

def unOdd (i : Fin 3) (v : Word p) : Word p :=
  if i = 0 then v else if i = 1 then (v.1 + v.2/3, v.2)
  else (-13*v.1/3 + 8*v.2/9, -32*v.1 + 19*v.2/3)

def layerA (i : Fin 3) (v : Word p × Word p) : Word p × Word p :=
  let a := unEven i v.1
  let b := unOdd i v.2
  ((-2*(a.1-b.1), (18*(a.1-b.1)-3*a.2-b.2)/4),
   (a.1-3*b.1, -(a.2+b.2)/2))

def layerB (v : Word p × Word p) : Word p × Word p :=
  let a := v.1
  let b := v.2
  ((4*(a.1-b.1), (9*(a.1-b.1)+3*a.2+b.2)/8),
   (a.1-3*b.1, -(a.2+b.2)/2))

def lifts (g : Word p × Word p → Word p × Word p) (U : Bond p) : Prop :=
  Uᴴ * U = 1 ∧ ∀ v, ∃ c : ℂ, star c * c = 1 ∧
    U * word2 v * Uᴴ = c • word2 (g v)

def valid (i : Fin 3) (U : Gates p) : Prop :=
  lifts (layerA i) U.g01 ∧ lifts (layerA i) U.g23 ∧ lifts (layerA i) U.g45 ∧
  lifts layerB U.g12 ∧ lifts layerB U.g34

end QW01
end


