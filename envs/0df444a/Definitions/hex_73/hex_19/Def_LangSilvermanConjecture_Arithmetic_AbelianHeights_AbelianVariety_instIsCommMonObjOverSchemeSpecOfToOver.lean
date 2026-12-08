-- Prove2me | Definitions.hex_73.hex_19.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:02.06355+00:00
-- url     : https://prove2.me/theorems/73195eda-8f56-5906-81b7-a94eaf889af5
-- title:
--   Abelian variety is a commutative group object
-- statement:
--   Instance showing the underlying object of an abelian variety is a commutative monoid object.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:120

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

instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver


