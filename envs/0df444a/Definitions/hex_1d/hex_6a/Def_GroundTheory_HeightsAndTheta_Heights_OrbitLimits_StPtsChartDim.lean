-- Prove2me | Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:25.274395+00:00
-- url     : https://prove2.me/theorems/1d6a2887-4257-5e2c-830a-2e932a43d74f
-- title:
--   St Pts Chart Dim
-- statement:
--   Definitions and structural lemmas for St Pts Chart Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StPtsChartDim.lean

import Mathlib
import Definitions.hex_04.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RatChartObjects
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def PtsChartDim.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (i : (k : K) → ι k),
    IsArithVar P (e + 1) → ∀ J ∈ (PtsSegreChart.ideal P i).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) = (e : ℕ)
end GroundTheory.Heights₂.Heights


