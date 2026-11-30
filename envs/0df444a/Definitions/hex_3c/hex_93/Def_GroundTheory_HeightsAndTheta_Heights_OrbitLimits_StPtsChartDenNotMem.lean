-- Prove2me | Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:09.6816+00:00
-- url     : https://prove2.me/theorems/3c93045a-a2cf-5018-972e-8d35d544168f
-- title:
--   St Pts Chart Den Not Mem
-- statement:
--   Definitions and structural lemmas for St Pts Chart Den Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StPtsChartDenNotMem.lean

import Mathlib
import Definitions.hex_48.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartMapFinite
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
def PtsChartDenNotMem.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (i : (k : K) → ι k) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)),
    IsArithVar P (e + 1) → IsGoodProj P Ψ → ∀ J ∈ (PtsSegreChart.ideal P i).minimalPrimes,
      PtsSegreChart.chartDen Ψ ∉ J
end GroundTheory.Heights₂.Heights


