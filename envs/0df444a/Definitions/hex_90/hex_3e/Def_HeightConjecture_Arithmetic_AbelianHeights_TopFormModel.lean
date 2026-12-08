-- Prove2me | Definitions.hex_90.hex_3e.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel
-- name    : HeightConjecture_Arithmetic_AbelianHeights_TopFormModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:12.649887+00:00
-- url     : https://prove2.me/theorems/903e46ff-1b43-5cd8-b522-15c4935416e3
-- title:
--   Model for a top differential form
-- statement:
--   A finitely generated subalgebra of a field extension $K/L$ with fraction field $K$, a transcendence basis of $g$ coordinates, and a nonzero coefficient, describing a top-degree differential form.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:17

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}

structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0


