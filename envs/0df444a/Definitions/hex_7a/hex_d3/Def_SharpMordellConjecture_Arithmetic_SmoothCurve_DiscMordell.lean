-- Prove2me | Definitions.hex_7a.hex_d3.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscMordell
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DiscMordell
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:39.00673+00:00
-- url     : https://prove2.me/theorems/7ad31c15-31f0-5de9-a614-bb90d302bd7f
-- title:
--   Discriminant Mordell bound
-- statement:
--   A statement that discriminant height bounds hold with $(1 + 1/(s+1))$ times the conductor plus a function $G(s)$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:653

import Mathlib
import Definitions.hex_85.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_DiscLe
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

def DiscMordell (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus + P.degree ≤ s → P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + G s)


