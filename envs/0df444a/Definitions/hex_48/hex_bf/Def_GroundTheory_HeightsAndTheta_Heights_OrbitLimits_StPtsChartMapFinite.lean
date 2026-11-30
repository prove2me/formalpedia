-- Prove2me | Definitions.hex_48.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartMapFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartMapFinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:42.349641+00:00
-- url     : https://prove2.me/theorems/48bfb97f-f84f-59b0-9f4a-55a7cd49cac5
-- title:
--   St Pts Chart Map Finite
-- statement:
--   Definitions and structural lemmas for St Pts Chart Map Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StPtsChartMapFinite.lean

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
def PtsChartMapFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (i : (k : K) → ι k) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)),
    IsArithVar P (e + 1) → IsGoodProj P Ψ → ∀ J ∈ (PtsSegreChart.ideal P i).minimalPrimes,
      PtsSegreChart.chartDen Ψ ∉ J ∧
        ∀ y, (RatChart.ratFibre J (PtsSegreChart.chartNum Ψ) (PtsSegreChart.chartDen Ψ) y).Finite
end GroundTheory.Heights₂.Heights


