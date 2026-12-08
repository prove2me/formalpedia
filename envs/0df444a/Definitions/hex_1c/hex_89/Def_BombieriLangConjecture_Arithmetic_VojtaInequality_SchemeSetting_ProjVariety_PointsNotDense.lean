-- Prove2me | Definitions.hex_1c.hex_89.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_PointsNotDense
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_PointsNotDense
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:43.640299+00:00
-- url     : https://prove2.me/theorems/1c899de9-f721-560c-8eac-bf732aa52e99
-- title:
--   Non-density of points in a projective variety
-- statement:
--   Holds when some homogeneous polynomial outside the ideal of the variety vanishes on all its $F$-points.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:55

import Mathlib
import Definitions.hex_65.hex_ca.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0


