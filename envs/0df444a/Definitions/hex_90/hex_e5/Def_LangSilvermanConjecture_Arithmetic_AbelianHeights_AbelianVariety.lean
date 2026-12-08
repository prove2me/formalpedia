-- Prove2me | Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:15.322184+00:00
-- url     : https://prove2.me/theorems/90e5f660-b9c2-59c9-b54f-eb85d11522b7
-- title:
--   Abelian variety over a field
-- statement:
--   A group object over $\operatorname{Spec} K$ in the category of schemes whose structure morphism is proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:105

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom
attribute [instance] _root_.LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.grp _root_.LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.proper _root_.LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.integral


