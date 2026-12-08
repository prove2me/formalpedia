-- Prove2me | Definitions.hex_e8.hex_1c.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:55.224968+00:00
-- url     : https://prove2.me/theorems/e81cd6f4-94f7-5916-a597-28fdb74714bb
-- title:
--   Abelian variety is an integral scheme
-- statement:
--   Instance showing the underlying scheme of an abelian variety is integral.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:94

import Mathlib
import Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom


