-- Prove2me | Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:53.710307+00:00
-- url     : https://prove2.me/theorems/e47f1910-bf63-5d19-b57b-ab571ee6fbae
-- title:
--   Height of the form $\psi$ over Weil families
-- statement:
--   A predicate that a function $h$ on pairs agrees, up to a bounded error, with the height given by every Weil family.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:699

import Mathlib
import Definitions.hex_0d.hex_72.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairFunction
import Definitions.hex_18.hex_ac.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HasHeight
import Definitions.hex_de.hex_db.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_WeilFamily
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def IsHeightOfPsi (γ n : ℕ) (h : PairFunction) : Prop := ∀ Φ : WeilFamily, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus = γ → Φ.HasHeight Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c


