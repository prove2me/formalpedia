-- Prove2me | Definitions.hex_6a.hex_e4.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:45.937879+00:00
-- url     : https://prove2.me/theorems/6ae41d9b-8603-525c-9df4-916f9220b89d
-- title:
--   Smooth multipliers of a form
-- statement:
--   The set of scalars $c$ such that $c\omega$ is regular at every smooth place whose subalgebra contains the image of the given ring.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:160

import Mathlib
import Definitions.hex_b2.hex_cb.Def_Common_Arithmetic_AbelianHeights_Neron_IsSmoothPlace
import Definitions.hex_b1.hex_a7.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_RegularOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
section Forms
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def smoothMultipliers (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, Common.Arithmetic.AbelianHeights.Neron.IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn L O (algebraMap L K c • ω)}


