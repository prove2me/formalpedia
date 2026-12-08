-- Prove2me | Definitions.hex_b3.hex_8f.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Local
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Local
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.449461+00:00
-- url     : https://prove2.me/theorems/b38fea1a-cb96-5c54-b5cb-12aecf3cd075
-- title:
--   Local ring at a valuation
-- statement:
--   The set of elements of a field expressible as a ratio of homogeneous polynomials in given coordinates with denominator a unit at the valuation ring.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:180

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Local (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}


