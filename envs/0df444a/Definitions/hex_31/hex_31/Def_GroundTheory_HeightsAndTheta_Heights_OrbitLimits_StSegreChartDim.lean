-- Prove2me | Definitions.hex_31.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartDim
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartDim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:18:04.837583+00:00
-- url     : https://prove2.me/theorems/31313977-6239-45e0-8b09-967f89dc1a0b
-- title:
--   St Segre Chart Dim
-- statement:
--   Definitions and structural lemmas for St Segre Chart Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StSegreChartDim.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_9d.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartObjects
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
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
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar PBlk)
def SegreChartDim.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e m : ℕ)
    (σ : Fin m ≃ ((k : K) → ι k)) (i : (k : K) → ι k),
    IsArithVar P (e + 1) → ∀ J ∈ segreChartComponents P σ i,
      ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ J) = (e : ℕ)
end GroundTheory.Heights₂.Heights


