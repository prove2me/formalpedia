-- Prove2me | Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:48:38.736795+00:00
-- url     : https://prove2.me/theorems/f0033496-b1bf-46e5-a7e0-90ab7b7ac632
-- title:
--   Smooth Abs Of Le Abs
-- statement:
--   Definitions and structural lemmas for Smooth Abs Of Le Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
namespace GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
def smoothAbs (η x : ℝ) : ℝ := 2 * η * rmRho (x / (2 * η))
def regMaxTwo (η : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 + p.2) / 2 + smoothAbs η (p.1 - p.2) / 2
end
end GlobalTheory.RegularisedMaxTwo


