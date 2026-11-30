-- Prove2me | Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:48:30.358041+00:00
-- url     : https://prove2.me/theorems/ceda3885-15df-401c-b4fd-88d673981b91
-- title:
--   Positive Potential Minus Small Multiple Psh
-- statement:
--   Definitions and structural lemmas for Positive Potential Minus Small Multiple Psh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end
end GlobalTheory.PosDom


