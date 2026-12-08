-- Prove2me | Definitions.hex_0a.hex_a8.Def_ShafarevichVarieties_ProjectiveVarieties_IsSaturated
-- name    : ShafarevichVarieties_ProjectiveVarieties_IsSaturated
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:11.956523+00:00
-- url     : https://prove2.me/theorems/0aa8131d-02f8-5583-863d-d4ca33e60a4e
-- title:
--   Saturation condition for a polynomial
-- statement:
--   A predicate that for every variable index some power of that variable times the polynomial lies in the given ideal.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:96

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
namespace ProjectiveVarieties
variable {N : ℕ} {A : Type} [CommRing A]

def IsSaturated (I : Ideal (MvPolynomial (Fin N) A)) (f : MvPolynomial (Fin N) A) : Prop := ∀ l, ∃ e : ℕ, X l ^ e * f ∈ I


