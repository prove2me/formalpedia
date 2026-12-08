-- Prove2me | Definitions.hex_16.hex_dd.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:47.526876+00:00
-- url     : https://prove2.me/theorems/16dd5c30-0b22-5836-adf4-39cf9b77c815
-- title:
--   Base field algebra on function field
-- statement:
--   Instance making the function field of an abelian variety an algebra over the base field.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:149

import Mathlib
import Definitions.hex_99.hex_2b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
import Definitions.hex_8b.hex_06.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instNonemptyCarrierCarrierCommRingCatToSchemeTopOpensLeftSchemeToOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra


