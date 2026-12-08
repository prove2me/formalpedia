-- Prove2me | Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:18.297021+00:00
-- url     : https://prove2.me/theorems/90b144ed-2c4e-57da-895f-a99ab3f91ead
-- title:
--   Abelian variety over a field
-- statement:
--   A group object over $\operatorname{Spec} K$ in the category of schemes whose structure morphism is proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:59

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom
attribute [instance] _root_.HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.grp _root_.HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.proper _root_.HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.integral


