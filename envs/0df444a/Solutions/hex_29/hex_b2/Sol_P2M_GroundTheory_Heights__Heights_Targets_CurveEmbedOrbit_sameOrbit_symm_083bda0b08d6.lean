-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:32.747138+00:00
-- url     : https://prove2.me/submissions/0a54c6d2-d4e7-43d9-8bab-83f286a8b2bc

import Mathlib
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_b3.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveEmbedOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
open GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
namespace GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
theorem _root_.solution {K : Type} {ι : K → Type} {z w : (Σ k, ι k) → ℂ} (h : SameOrbit z w) : SameOrbit w z := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun k => (c k)⁻¹, fun k => inv_ne_zero (hc k), funext fun p => ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ (hc p.1), one_mul]
end GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
