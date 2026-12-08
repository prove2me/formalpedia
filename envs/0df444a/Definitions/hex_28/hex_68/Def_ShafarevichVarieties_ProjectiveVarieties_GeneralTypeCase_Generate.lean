-- Prove2me | Definitions.hex_28.hex_68.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Generate
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Generate
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:45.480186+00:00
-- url     : https://prove2.me/theorems/2868f80b-79a4-5162-821f-9c5b41336fce
-- title:
--   Generating regular functions
-- statement:
--   A predicate that a tuple of functions is regular for some derivations and at every valuation ring one of them dominates the Jacobian determinant to a power, relative to the local ring of given coordinates.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:187

import Mathlib
import Definitions.hex_fa.hex_b5.Def_Common_BirationalTypes_Regular
import Definitions.hex_b3.hex_8f.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Local

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Generate (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, Common.BirationalTypes.Regular D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ Local K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)


