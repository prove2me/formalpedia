-- Prove2me | Definitions.hex_ce.hex_f7.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_sectionValue
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_sectionValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:48.662107+00:00
-- url     : https://prove2.me/theorems/cef74718-42c8-5523-b536-e39cd01cb395
-- title:
--   Value of a section at a point
-- statement:
--   Evaluates a section of the structure sheaf on an open set at a point given by a map from the spectrum of a ring, returning the ring element, or zero if the point does not land in the open set.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:153

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

open Classical in

def sectionValue {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0


