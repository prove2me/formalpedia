-- Prove2me | Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:36.312259+00:00
-- url     : https://prove2.me/theorems/43eafdfc-71b9-5734-a1dc-949d38da56be
-- title:
--   Compact Part Integrals Tendsto
-- statement:
--   Definitions and structural lemmas for Compact Part Integrals Tendsto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
def cptSet (A : FinHolAtlas e X) (P : ChartPartition A) (K : Set X) (j : Fin A.n) :
    Set (Fin e → ℂ) :=
  A.chart j '' (K ∩ tsupport (P.χ j))
def cptW (A : FinHolAtlas e X) (P : ChartPartition A) (Φ : Fin e → LocPot X) (j : Fin A.n)
    (y : Fin e → ℂ) : ℝ :=
  P.χ j ((A.chart j).symm y) * locDens A Φ j y
variable [MeasurableSpace X] [BorelSpace X]
end
end GlobalTheory.CompanionTheory.Ar.Giv


