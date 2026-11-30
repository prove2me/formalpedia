-- Prove2me | Definitions.hex_16.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMetricChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMetricChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:35.933605+00:00
-- url     : https://prove2.me/theorems/165f3fb7-89d7-56fa-b979-d6b19e417ac3
-- title:
--   Statements Block Metric Change
-- statement:
--   Definitions and structural lemmas for Statements Block Metric Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockMetricChange.lean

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
def BlockMetricChange.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (I : AllFam) (d d' : HSMBlockDatum D K ι Ω),
    I.IsFamily → d'.y = d.y → d'.k₀ = d.k₀ →
    (fun n => hsDefect D (blockChi d') (I K ι (mCoordIdeal d'.y) (D + 1) fun _ => d'.A) n -
        hsDefect D (blockChi d) (I K ι (mCoordIdeal d.y) (D + 1) fun _ => d.A) n) =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


