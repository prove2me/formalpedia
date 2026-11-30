-- Prove2me | Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:21:47.205378+00:00
-- url     : https://prove2.me/theorems/07fec4c1-4091-56ef-ad2e-9262aa004023
-- title:
--   PLift Graph Metric
-- statement:
--   Definitions and structural lemmas for PLift Graph Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphMetric.lean

import Mathlib
import Definitions.hex_72.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphMetric
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace LiftGraphMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
def oldEmb (r : ℕ) : (Σ k, ι k) → (Σ k, addIdx ι r k) := fun p => ⟨some p.1, p.2⟩
def oldCLM (r : ℕ) : ((Σ k, addIdx ι r k) → ℂ) →L[ℂ] ((Σ k, ι k) → ℂ) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (oldEmb r p)
variable {Ω : Type} [Field Ω]
end LiftGraphMetric
end
end GroundTheory.Heights₂.Heights.Targets


