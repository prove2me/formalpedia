-- Prove2me | Definitions.hex_4d.hex_6e.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Isomorphic
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Isomorphic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:39.385984+00:00
-- url     : https://prove2.me/theorems/4d6eebeb-68c4-5279-88b3-28c13e50c8e7
-- title:
--   Isomorphic projective varieties
-- statement:
--   A predicate that two ideals have function fields, in a common field extension, with coordinates defining the same model.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:194

import Mathlib
import Definitions.hex_d2.hex_03.Def_ShafarevichVarieties_ProjectiveVarieties_BirationalCase_IsFunctionField
import Definitions.hex_da.hex_14.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_SameModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module ProjectiveVarieties.BirationalCase
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
variable {K}

def Isomorphic (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), IsFunctionField I x ∧ IsFunctionField J x' ∧ SameModel K x x'


