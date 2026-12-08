-- Prove2me | Definitions.hex_f6.hex_90.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_specOver
-- name    : Common_Arithmetic_AbelianHeights_AbelianVariety_specOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:27.769339+00:00
-- url     : https://prove2.me/theorems/f69005ac-440e-5b5f-8658-7d5139f95226
-- title:
--   Spec of a ring as a scheme over a field
-- statement:
--   The structure of the spectrum of a ring as a scheme over the spectrum of a field, given a ring map from the field.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:71 (identical copy shared by HeightConjecture.lean, LangSilvermanConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

abbrev specOver {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))


