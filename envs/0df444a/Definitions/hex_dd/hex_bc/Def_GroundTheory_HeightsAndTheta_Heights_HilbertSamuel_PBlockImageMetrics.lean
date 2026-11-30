-- Prove2me | Definitions.hex_dd.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:09:22.316565+00:00
-- url     : https://prove2.me/theorems/ddbc52e4-7cc4-561a-b02d-bc8c989b7ebc
-- title:
--   PBlock Image Metrics
-- statement:
--   Definitions and structural lemmas for PBlock Image Metrics, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean

import Mathlib
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjLine
open scoped Topology
noncomputable section
namespace BlockImageMetrics
def matCLM {κ J : Type} [Fintype κ] [Fintype J] (N : Matrix κ J ℤ) : (J → ℂ) →L[ℂ] (κ → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (N.map (Int.cast : ℤ → ℂ)))
def blockCLM {K : Type} {ι : K → Type} (k₀ : K) : ((Σ k, ι k) → ℂ) →L[ℂ] (ι k₀ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨k₀, i⟩ : Σ k, ι k)
end BlockImageMetrics
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


