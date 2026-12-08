-- Prove2me | Definitions.hex_6a.hex_d2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Comparable
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Comparable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:23.255161+00:00
-- url     : https://prove2.me/theorems/6ad21ac6-dbbe-5c0d-b13a-1daed6e7c68e
-- title:
--   Comparability of Weil families
-- statement:
--   A statement that heights from any two Weil families of the same genus and degree agree up to a bounded one-sided error.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:709

import Mathlib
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

def Comparable : Prop := ∀ (Φ Φ' : WeilFamily) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus = g → Φ.HasHeight Φ.s Φ.r Φ.k m P w →
    Φ'.HasHeight Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c


