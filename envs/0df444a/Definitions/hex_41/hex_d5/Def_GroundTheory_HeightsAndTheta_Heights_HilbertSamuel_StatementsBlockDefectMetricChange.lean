-- Prove2me | Definitions.hex_41.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:08.675316+00:00
-- url     : https://prove2.me/theorems/41d5413b-4324-51a0-9ff8-28dfe3b98fc7
-- title:
--   Statements Block Defect Metric Change
-- statement:
--   Definitions and structural lemmas for Statements Block Defect Metric Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockDefectMetricChange.lean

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
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
def HSMBlockDatum.withMetric (d : HSMBlockDatum D K ι Ω) (A' : HermLine ι) (P0' : Ideal (MRing ι))
    (hdeg : A'.a = unitDeg d.k₀) (hc : IsConjInvariantH A') (hle : P0' ≤ mCoordIdeal d.y)
    (hp : IsSemipositiveRel P0' (mCoordIdeal d.y) A') : HSMBlockDatum D K ι Ω :=
  { d with A := A', P0 := P0', deg := hdeg, conjInv := hc, normalForm_baseLattice_le_dualSpan_sup_line := hle, semipos := hp }
def BlockDefectMetricChange.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (I : AllFam) (d : HSMBlockDatum D K ι Ω) (A' : HermLine ι) (P0' : Ideal (MRing ι))
    (hdeg : A'.a = unitDeg d.k₀) (hc : IsConjInvariantH A') (hle : P0' ≤ mCoordIdeal d.y)
    (hp : IsSemipositiveRel P0' (mCoordIdeal d.y) A'),
    I.IsFamily →
    (fun n => hsDefect D (blockChi (d.withMetric A' P0' hdeg hc hle hp))
          (I K ι (mCoordIdeal d.y) (D + 1) fun _ => A') n -
        hsDefect D (blockChi d) (I K ι (mCoordIdeal d.y) (D + 1) fun _ => d.A) n) =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


