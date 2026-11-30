-- Prove2me | Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:47.497545+00:00
-- url     : https://prove2.me/theorems/e4b58ed5-157b-5589-9c48-464b7dff4ae6
-- title:
--   Statements Block Measure Change
-- statement:
--   Definitions and structural lemmas for Statements Block Measure Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockMeasureChange.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
def BlockMeasureChange.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (d d' : HSMBlockDatum D K ι Ω),
    d'.y = d.y → d'.k₀ = d.k₀ → d'.A = d.A →
    (fun n => blockChi d' n - blockChi d n) =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


