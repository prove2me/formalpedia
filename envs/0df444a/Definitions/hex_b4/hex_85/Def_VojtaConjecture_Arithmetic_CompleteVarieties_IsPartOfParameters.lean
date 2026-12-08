-- Prove2me | Definitions.hex_b4.hex_85.Def_VojtaConjecture_Arithmetic_CompleteVarieties_IsPartOfParameters
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_IsPartOfParameters
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:11.262771+00:00
-- url     : https://prove2.me/theorems/b4859511-535f-5339-8bb5-b8a88e59b09f
-- title:
--   Part of a system of parameters
-- statement:
--   A predicate on a family in a local ring: all elements lie in the maximal ideal and are linearly independent modulo its square.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:90

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter

def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R


