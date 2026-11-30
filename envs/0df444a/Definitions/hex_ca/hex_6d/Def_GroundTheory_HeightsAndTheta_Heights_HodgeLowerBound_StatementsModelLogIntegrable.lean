-- Prove2me | Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:15:21.112696+00:00
-- url     : https://prove2.me/theorems/ca6d641b-d84f-55d9-b5af-b71dceeb5c71
-- title:
--   Statements Model Log Integrable
-- statement:
--   Definitions and structural lemmas for Statements Model Log Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsModelLogIntegrable.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
def ModelLogIntegrable.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (M : CxModel P e) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData M.atlas) (L : HermLine ι) (c : ℝ)
    (N : Set ((Σ k, ι k) → ℂ)) (u : M.Xc → ℝ) (C C' : ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ),
    IsArithVar P (e + 1) → IsSmoothHerm L → IsPtsNull P e N → @Measurable M.Xc ℝ (borel M.Xc) _ u →
    (∀ x ∈ R.Yo, |u x| ≤ C + C' * Real.log (R.r x)) →
    (∀ z ∈ mcPts P, z ∉ N → M.proj z ∈ R.Yo → g z = u (M.proj z)) →
      IsPtsIntegrable P (fun (_ : Fin e) z => c * Real.log (L.h z)) g
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


