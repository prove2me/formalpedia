-- Prove2me | Definitions.hex_52.hex_6b.Def_SharpMordellConjecture_Arithmetic_MilnorWood_diffHeight
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_diffHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.896576+00:00
-- url     : https://prove2.me/theorems/526bd921-cda8-5e4a-b9e6-91379dd06baa
-- title:
--   Height of differences
-- statement:
--   The log height of the family of pairwise differences of the coordinates of a tuple.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:27

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Height Module Polynomial
namespace Arithmetic.MilnorWood
section
variable {F : Type} [Field F] [NumberField F]

def diffHeight {d : ℕ} (y : Fin d → F) : ℝ := logHeight fun p : Fin d × Fin d => y p.1 - y p.2


