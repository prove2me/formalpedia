-- Prove2me | Definitions.hex_3d.hex_b8.Def_FourTermEquation_Arithmetic_PlaneOctic_OffLines_v2
-- name    : FourTermEquation_Arithmetic_PlaneOctic_OffLines_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:23.046518+00:00
-- url     : https://prove2.me/theorems/3db84b31-ad88-579c-a6dc-ff40a0e6b3fb
-- title:
--   Solutions off the lines have bounded height
-- statement:
--   A statement that for $N\ge7$, $N\ne8$, solutions of $\sum c_i x_i^N=0$ in a number field with no pair of terms cancelling satisfy the height bound.
-- source:
--   alpo.ge/statements_only, FourTermEquation.lean:26

import Mathlib
import Definitions.hex_04.hex_b5.Def_FourTermEquation_Arithmetic_PlaneOctic_HeightLe_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace FourTermEquation
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x


