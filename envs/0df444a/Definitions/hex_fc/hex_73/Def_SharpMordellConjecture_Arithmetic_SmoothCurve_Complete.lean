-- Prove2me | Definitions.hex_fc.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Complete
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Complete
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:23.154212+00:00
-- url     : https://prove2.me/theorems/fc731d81-a206-5ab4-aeb9-7e360d3e7060
-- title:
--   Completeness of families
-- statement:
--   A statement that for each genus and degree there are finitely many Weil families such that every pair realizes a height from one of them.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:696

import Mathlib
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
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

def Complete : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus = g → P.degree = m → ∃ i w, (Φ i).HasHeight (Φ i).s (Φ i).r (Φ i).k m P w


