-- Prove2me | Definitions.hex_8a.hex_33.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_IsGeneral
-- name    : ShafarevichVarieties_ProjectiveVarieties_FieldCase_IsGeneral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:20.118972+00:00
-- url     : https://prove2.me/theorems/8a33f25f-e936-5887-b1f6-8ce6e337e549
-- title:
--   General variety in the sense of the statement
-- statement:
--   A predicate on an ideal that it is smooth, saturated generated in degree $d$, and every function field of it is of general type.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:164

import Mathlib
import Definitions.hex_f6.hex_47.Def_Common_BirationalTypes_GeneralType
import Definitions.hex_d2.hex_03.Def_ShafarevichVarieties_ProjectiveVarieties_BirationalCase_IsFunctionField
import Definitions.hex_52.hex_f6.Def_ShafarevichVarieties_ProjectiveVarieties_SmoothCase_IsSmooth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module ProjectiveVarieties.BirationalCase
namespace ProjectiveVarieties.FieldCase
variable {N : ℕ}

def IsGeneral {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → Common.BirationalTypes.GeneralType K R


