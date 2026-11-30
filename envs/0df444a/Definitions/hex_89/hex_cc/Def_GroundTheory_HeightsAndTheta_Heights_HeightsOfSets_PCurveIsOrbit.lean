-- Prove2me | Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:44:29.15623+00:00
-- url     : https://prove2.me/theorems/89cc7262-697b-5fe6-a45c-af824897a2d7
-- title:
--   PCurve Is Orbit
-- statement:
--   Definitions and structural lemmas for PCurve Is Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
namespace CurveIsOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem component_mem {W : Ideal (MvPolynomial (Coord n) ℤ)}
    (hW : Geo.IsMultiHomogIdeal (ι := blockIdx n) W) {f : MvPolynomial (Coord n) ℤ} (hf : f ∈ W)
    (m : ι → ℕ) : weightedHomogeneousComponent (coordDeg n) m f ∈ W := by
  classical
  obtain ⟨S, hS, rfl⟩ := hW
  have hh : (Ideal.span S).IsHomogeneous (weightedHomogeneousSubmodule ℤ (coordDeg n)) :=
    Ideal.homogeneous_span _ _ fun g hg ↦ by
      obtain ⟨a, ha⟩ := hS g hg
      exact ⟨a, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr ((geoMultiHomog_iff g a).mp ha)⟩
  exact (mem_iff_weightedHomogeneousComponent_mem _ _ hh f).mp hf m
def toArithVariety {W : Ideal (MvPolynomial (Coord n) ℤ)}
    (hW : Geo.IsArithVar (ι := blockIdx n) W 1) : ArithVariety n where
  ideal := W
  isPrime := hW.2.1.1
  homogeneous _ hf m := component_mem hW.2.1.2.1 hf m
  relevant := hW.2.1.2.2
  horizontal a ha := by
    have h : a ∈ W.comap (C : ℤ →+* MvPolynomial (Coord n) ℤ) := ha
    rwa [hW.2.2.1, Ideal.mem_bot] at h
end CurveIsOrbit
end
end GroundTheory.Heights₂.Heights


