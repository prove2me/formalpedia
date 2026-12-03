-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_chartLat_le_chartLatNm_d97e70c00811
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:29.8384+00:00
-- url     : https://prove2.me/submissions/70b4258f-ab1a-4377-8129-a3b32126f07c

import Mathlib
import Definitions.hex_da.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMoriwakiBigCurve
import Definitions.hex_49.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveCountLower
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
import Definitions.hex_12.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PMoriwakiBigCurve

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
open ReciprocityTheory.ChartRestriction.G.Geo Filter
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) : chartLat y a τ ≤ chartLatNm y a τ := fun _ hs c hc =>
  (mem_integralClosure_iff _ _).mpr (isIntegral_algebraMap (R := chartRingZ y c) (A := Ω) (x := ⟨_, hs c hc⟩))
end GroundTheory.Heights₂.Heights.Targets
