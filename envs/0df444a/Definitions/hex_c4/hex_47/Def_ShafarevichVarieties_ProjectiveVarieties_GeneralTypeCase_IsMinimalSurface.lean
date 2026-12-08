-- Prove2me | Definitions.hex_c4.hex_47.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsMinimalSurface
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsMinimalSurface
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:51.962541+00:00
-- url     : https://prove2.me/theorems/c4476d10-e893-5955-8a08-323c3bb2e671
-- title:
--   Minimal surface of general type
-- statement:
--   A predicate that an ideal is general of dimension 2 and its function fields admit a generating tuple.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:202

import Mathlib
import Definitions.hex_8a.hex_33.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_IsGeneral
import Definitions.hex_28.hex_68.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Generate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
variable {K}

def IsMinimalSurface (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := IsGeneral 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → ∃ (r : ℕ) (ψ : Fin r → R), Generate K 2 x ψ


