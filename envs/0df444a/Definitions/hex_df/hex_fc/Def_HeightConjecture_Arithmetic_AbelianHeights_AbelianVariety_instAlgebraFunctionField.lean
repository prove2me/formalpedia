-- Prove2me | Definitions.hex_df.hex_fc.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:55.428985+00:00
-- url     : https://prove2.me/theorems/dffc1b81-d475-5bac-aad7-8392830cf83e
-- title:
--   Base field algebra on function field
-- statement:
--   Instance making the function field of an abelian variety an algebra over the base field.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:102

import Mathlib
import Definitions.hex_b1.hex_88.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
import Definitions.hex_e8.hex_9a.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instNonemptyCarrierCarrierCommRingCatToSchemeTopOpensLeftSchemeToOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra


