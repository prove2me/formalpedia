-- Prove2me | Definitions.hex_5f.hex_62.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_v2
-- name    : EffectiveFaltings_AbelianSetting_AbelianVariety_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:16.437413+00:00
-- url     : https://prove2.me/theorems/5f620f19-ab0f-522b-8581-d39a772af9d3
-- title:
--   Abelian variety over a field
-- statement:
--   A group object over $\operatorname{Spec} K$ in the category of schemes whose structure morphism is proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:18

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom


