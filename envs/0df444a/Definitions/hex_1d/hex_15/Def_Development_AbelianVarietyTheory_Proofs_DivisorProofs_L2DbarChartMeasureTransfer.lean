-- Prove2me | Definitions.hex_1d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:46:15.752037+00:00
-- url     : https://prove2.me/theorems/1d15b76a-3a39-5ca2-a4aa-b28ccbf833f8
-- title:
--   L2 Dbar Chart Measure Transfer
-- statement:
--   Definitions and structural lemmas for L2 Dbar Chart Measure Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2DbarChartMeasureTransfer.lean

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_90.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartDensityChangeFormula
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
namespace GlobalTheory.GlueCoverNull
open Set Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.GlueCover
open scoped ENNReal
variable {n : ℕ}
section Cover
variable {A B ι κ : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
  [SecondCountableTopology A] [SecondCountableTopology B] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace B] [BorelSpace B]
  {e : ι → OpenPartialHomeomorph A (V n)} {ρ : ι → A → ℝ≥0∞}
  {e' : κ → OpenPartialHomeomorph B (V n)} {ρ' : κ → B → ℝ≥0∞} {m : B → A}
end Cover
end GlobalTheory.GlueCoverNull


