-- Prove2me | Definitions.hex_8f.hex_0b.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:17.764484+00:00
-- url     : https://prove2.me/theorems/8f0bd255-58f4-5864-ad37-7a10584870a2
-- title:
--   Abelian variety over a field
-- statement:
--   A group object over $\operatorname{Spec} K$ in the category of schemes whose structure morphism is proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:18

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom


