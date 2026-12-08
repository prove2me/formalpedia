-- Prove2me | Definitions.hex_9b.hex_0d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellDisc
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:39.372325+00:00
-- url     : https://prove2.me/theorems/9b0d6f51-be3b-56ab-83b5-f73038b828ee
-- title:
--   Sharp Mordell for the discriminant height
-- statement:
--   A statement that the discriminant height is at most $(1 + 1/(s+1))$ times the conductor plus $G(s)$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:731

import Mathlib
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
import Definitions.hex_e5.hex_c9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def SharpMordellDisc (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus + P.degree → P.C.genus + P.degree ≤ s →
    discHeight F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s


