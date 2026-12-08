-- Prove2me | Definitions.hex_f7.hex_16.Def_UniformMordellCount_Arithmetic_CurveBounds_degreeBound_v2
-- name    : UniformMordellCount_Arithmetic_CurveBounds_degreeBound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:01.945557+00:00
-- url     : https://prove2.me/theorems/f7164a07-e7f9-59f9-9092-19684f19fbbe
-- title:
--   Degree bound for curve points
-- statement:
--   A function on natural numbers defined by iterating a jump function 16 times on an Ackermann-type function.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:19

import Mathlib
import Definitions.hex_81.hex_a8.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_jump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
namespace Arithmetic.CurveBounds
open Polynomial

def degreeBound : ℕ → ℕ := Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[16] fun b => ack (4 * b + 21) (b + 5)


