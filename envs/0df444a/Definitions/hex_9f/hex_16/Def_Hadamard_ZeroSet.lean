-- Prove2me | Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
-- name    : Hadamard_ZeroSet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:22:11.669796+00:00
-- url     : https://prove2.me/theorems/9f162711-0fe6-4bca-9806-279d4ce6a50b
-- title:
--   Zero Set
-- statement:
--   Definitions and structural lemmas for Zero Set, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroSet.lean

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open scoped BigOperators
namespace Hadamard
structure ZeroSet (f : ℂ → ℂ) where
  /-- Index type for the chosen zeros. -/
  Zero : Type
  /-- The underlying complex value of a zero. -/
  z : Zero → ℂ
  /-- Each indexed value is a genuine zero of `f`. -/
  isZero : ∀ ρ : Zero, f (z ρ) = 0
noncomputable def canonicalProductZeroSet
    {f : ℂ → ℂ} (Z : ZeroSet f) [Countable Z.Zero] (s : ℂ) : ℂ :=
  ∏' ρ : Z.Zero, weierstrass_E 1 (s / Z.z ρ)
end Hadamard


