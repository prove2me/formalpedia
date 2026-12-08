-- Prove2me | Definitions.hex_a5.hex_7e.Def_Prove2MeCurrieMorphicWords
-- name    : Prove2MeCurrieMorphicWords
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:18:06.312485+00:00
-- url     : https://prove2.me/theorems/a57e083e-ea90-5f88-b6a1-81b2047145ce
-- title:
--   Currie’s morphic images with complexity $2n+1$ and minimal critical exponent — definitions
-- statement:
--   The language of each infinite morphic image is the union of the contiguous factors of its nested finite prefixes. Periods satisfy the ordinary equality of letters at that offset and range from one through the factor length.
-- source:
--   J. D. Currie, Words with factor complexity 2n+1 and minimal critical exponent, journal Conjecture 19, arXiv v3 Conjecture 1, https://arxiv.org/abs/2507.09387v3

import Mathlib

namespace Prove2MeCurrieMorphicWords

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev Morphism := Letter → Word

def applyMorphism (h : Morphism) (w : Word) : Word :=
  w.flatMap h

def gamma : Morphism := ![[0,1],[2],[0,2]]

def gammaReverse : Morphism := ![[1,0],[2],[2,0]]

def forwardImages : List Morphism := [
  ![[2, 1, 0], [2, 0], [2, 1]],
  ![[0, 2], [0, 2, 1], [0, 2, 1, 2, 1]],
  ![[2], [0], [1]],
  ![[1, 0, 2], [2], [1]],
  ![[1, 2, 1, 0, 2, 0, 2], [1, 2, 1, 0, 2], [1, 2, 1, 0, 2, 0, 2, 1, 0, 2]],
  ![[1, 2, 1, 0, 2, 0, 2, 1, 0, 2], [1, 2, 1, 0, 2, 0, 2], [1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 2]],
  ![[0, 2, 1, 2, 0, 1, 2, 1, 2], [0, 2, 1, 2, 0, 1, 2], [0, 2, 1, 2, 0, 1, 2, 1, 2, 0, 1, 2]],
  ![[2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 2], [2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2], [2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2]]]

def reverseImages : List Morphism := [
  ![[2], [0], [1]],
  ![[0], [2], [2, 1]],
  ![[1], [0], [2]],
  ![[1, 2], [0, 1, 2], [0, 1, 0, 1, 2]],
  ![[2, 0, 1], [2, 1], [0, 1]],
  ![[1, 0, 2], [1], [2]],
  ![[1, 0, 2, 1, 2], [0, 2, 1, 2], [0, 2, 1, 0, 2, 1, 2]],
  ![[2, 1, 2, 0, 2, 1, 0], [2, 0, 2, 1, 0], [2, 0, 2, 1, 2, 0, 2, 1, 0]],
  ![[1, 2, 1, 2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 1, 2, 0, 1, 2, 1, 0]],
  ![[1, 2, 0, 1, 2, 1, 2, 0, 1, 0], [1, 2, 1, 2, 0, 1, 0], [1, 2, 1, 2, 0, 1, 2, 1, 2, 0, 1, 0]],
  ![[1, 2, 1, 2, 0, 1, 0], [1, 2, 0, 1, 0], [1, 2, 0, 1, 2, 1, 2, 0, 1, 0]],
  ![[2, 2, 1, 1, 0, 2, 2, 1, 0], [2, 1, 1, 0, 2, 2, 1, 0], [2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 0]]]

def IsFactor (h g : Morphism) (seed : Letter) (u : Word) : Prop :=
  ∃ j : ℕ, ∃ left right : Word,
    applyMorphism h (((applyMorphism g)^[j]) [seed]) = left++u++right

def HasPeriod (u : Word) (q : ℕ) : Prop :=
  0<q ∧ q ≤ u.length ∧
    ∀ i : ℕ, i+q<u.length → u.getD i 0 = u.getD (i+q) 0

def Exponents (h g : Morphism) (seed : Letter) : Set ℝ :=
  {t | ∃ (u : Word) (q : ℕ), IsFactor h g seed u ∧ HasPeriod u q ∧
    t=(u.length : ℝ)/(q : ℝ)}

def HasProperties (h g : Morphism) (seed : Letter) (μ : ℝ) : Prop :=
  (∀ n : ℕ, {u : Word | u.length=n ∧ IsFactor h g seed u}.ncard=2*n+1) ∧
    sSup (Exponents h g seed)=μ ∧ ∀ t ∈ Exponents h g seed, t<μ

end Prove2MeCurrieMorphicWords


