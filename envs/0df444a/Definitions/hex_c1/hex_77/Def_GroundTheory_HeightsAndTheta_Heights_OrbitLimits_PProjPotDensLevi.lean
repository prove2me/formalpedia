-- Prove2me | Definitions.hex_c1.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotDensLevi
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotDensLevi
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:31:57.636531+00:00
-- url     : https://prove2.me/theorems/c17782e5-daa3-4a3f-bb6d-8ede76b8cb5f
-- title:
--   PProj Pot Dens Levi
-- statement:
--   Definitions and structural lemmas for PProj Pot Dens Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjPotDensLevi.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_49.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_FsMetricFinIsSemipositive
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
namespace GroundTheory.Heights₂.Heights.Targets
namespace ProjPotDens
open ReciprocityTheory.AnForm ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blockCLM (k : K) : ((Σ k, ι k) → ℂ) →L[ℂ] (ι k → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨k, i⟩ : Σ k, ι k)
def fsMultiPot (z : (Σ k, ι k) → ℂ) : ℝ :=
  ∑ k, Real.log (∑ i, ‖z ⟨k, i⟩‖ ^ 2)
end ProjPotDens
end GroundTheory.Heights₂.Heights.Targets


