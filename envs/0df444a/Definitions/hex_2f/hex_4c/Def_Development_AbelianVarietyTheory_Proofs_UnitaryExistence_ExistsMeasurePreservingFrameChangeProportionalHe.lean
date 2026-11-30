-- Prove2me | Definitions.hex_2f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHe
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:30:12.035322+00:00
-- url     : https://prove2.me/theorems/2f4c7460-c2e2-4268-8ae5-29ea4f2ae6ce
-- title:
--   Exists Measure Preserving Frame Change Proportional He
-- statement:
--   Definitions and structural lemmas for Exists Measure Preserving Frame Change Proportional He, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsMeasurePreservingFrameChangeProportionalHe.lean

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeterssonFrameChange
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {r : ℕ}
def Sim (S g : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) : Prop := gᵀ * S * g.map (starRingEnd ℂ) = c • S
end GlobalTheory.PeterssonFrameChange


