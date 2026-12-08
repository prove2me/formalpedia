-- Prove2me | Definitions.hex_d2.hex_d0.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.395416+00:00
-- url     : https://prove2.me/theorems/d2d0297d-1c05-5d73-b6e6-b3953f539bda
-- title:
--   Abelian variety is a commutative group object
-- statement:
--   Instance showing the underlying object of an abelian variety is a commutative monoid object.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:74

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

instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver


