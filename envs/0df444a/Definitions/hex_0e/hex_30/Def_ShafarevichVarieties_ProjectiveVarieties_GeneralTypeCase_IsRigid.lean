-- Prove2me | Definitions.hex_0e.hex_30.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsRigid
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsRigid
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:47.396475+00:00
-- url     : https://prove2.me/theorems/0e300b26-06fb-56c4-bcef-c0c380182215
-- title:
--   Rigid variety
-- statement:
--   A predicate that an ideal is either canonically polarised, or is a minimal surface.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:205

import Mathlib
import Definitions.hex_b0.hex_0f.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsCanonicallyPolarised
import Definitions.hex_c4.hex_47.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsMinimalSurface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
variable {K}

def IsRigid (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsCanonicallyPolarised n d I ∨ n = 2 ∧ IsMinimalSurface d I


