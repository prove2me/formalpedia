-- Prove2me | Definitions.hex_da.hex_14.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_SameModel
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_SameModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:21.925317+00:00
-- url     : https://prove2.me/theorems/da147dd1-3c78-5e2f-b163-189071058235
-- title:
--   Same projective model
-- statement:
--   A predicate that two coordinate tuples define the same local rings at all valuation rings containing the base field.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:184

import Mathlib
import Definitions.hex_b3.hex_8f.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Local

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def SameModel (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → Local K x O = Local K x' O


