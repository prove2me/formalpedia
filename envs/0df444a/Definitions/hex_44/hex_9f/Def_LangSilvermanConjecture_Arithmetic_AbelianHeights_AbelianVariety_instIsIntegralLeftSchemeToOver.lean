-- Prove2me | Definitions.hex_44.hex_9f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:56.029773+00:00
-- url     : https://prove2.me/theorems/449f5918-44ca-5720-870d-444d1128603b
-- title:
--   Abelian variety is an integral scheme
-- statement:
--   Instance showing the underlying scheme of an abelian variety is integral.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:141

import Mathlib
import Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom


