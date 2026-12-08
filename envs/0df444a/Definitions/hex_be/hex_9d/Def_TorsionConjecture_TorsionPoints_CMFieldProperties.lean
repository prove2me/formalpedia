-- Prove2me | Definitions.hex_be.hex_9d.Def_TorsionConjecture_TorsionPoints_CMFieldProperties
-- name    : TorsionConjecture_TorsionPoints_CMFieldProperties
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:42.334646+00:00
-- url     : https://prove2.me/theorems/be9d3a12-78a9-5793-9c71-d0637bcf3fdf
-- title:
--   CM field properties
-- statement:
--   States that roots of unity are CM numbers and that every element of a totally real or CM number field is a CM number.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:74

import Mathlib
import Definitions.hex_09.hex_b9.Def_TorsionConjecture_TorsionPoints_IsCM_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Common.AbelianSetting.Ground} (X : ℕ) (A B : AbelianVariety K)

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Common.AbelianSetting.Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x


