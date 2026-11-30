-- Prove2me | Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
-- name    : Hadamard_ZeroSetMultiplicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:28:24.404786+00:00
-- url     : https://prove2.me/theorems/3734e5a0-ab51-4e62-a8bb-e61a85030500
-- title:
--   Zero Set Multiplicity
-- statement:
--   Definitions and structural lemmas for Zero Set Multiplicity, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroSetMultiplicity.lean

import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
set_option autoImplicit false
open scoped BigOperators
namespace Hadamard
structure ZeroSetMultiplicity (f : ℂ → ℂ) extends ZeroSet f where
  /-- Multiplicity attached to each indexed zero. -/
  mult : Zero → ℕ
  /-- Multiplicities are positive. -/
  mult_pos : ∀ ρ : Zero, 0 < mult ρ
namespace ZeroSetMultiplicity
variable {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f)
def ZeroWithMultiplicity : Type := Σ ρ : Z.Zero, Fin (Z.mult ρ)
def zWithMultiplicity : Z.ZeroWithMultiplicity → ℂ := fun i => Z.z i.1
noncomputable def canonicalProductZeroSetMultiplicity [Countable Z.Zero] (s : ℂ) : ℂ :=
  ∏' i : Z.ZeroWithMultiplicity, weierstrass_E 1 (s / Z.zWithMultiplicity i)
end ZeroSetMultiplicity
end Hadamard


