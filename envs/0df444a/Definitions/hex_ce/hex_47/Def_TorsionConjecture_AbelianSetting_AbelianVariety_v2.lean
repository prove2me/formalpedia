-- Prove2me | Definitions.hex_ce.hex_47.Def_TorsionConjecture_AbelianSetting_AbelianVariety_v2
-- name    : TorsionConjecture_AbelianSetting_AbelianVariety_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:16.39591+00:00
-- url     : https://prove2.me/theorems/ce47c665-3f91-5bec-b84e-51cc629b095d
-- title:
--   Abelian variety over a field
-- statement:
--   A group object over $\operatorname{Spec} K$ in the category of schemes whose structure morphism is proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:17

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom


