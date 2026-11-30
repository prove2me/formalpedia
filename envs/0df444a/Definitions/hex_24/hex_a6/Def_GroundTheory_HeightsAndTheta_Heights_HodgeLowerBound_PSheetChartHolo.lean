-- Prove2me | Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:00.530806+00:00
-- url     : https://prove2.me/theorems/24a63090-9ad0-50d7-a83e-cdd9113046ef
-- title:
--   PSheet Chart Holo
-- statement:
--   Definitions and structural lemmas for PSheet Chart Holo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
namespace SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def patchMap {n : ℕ} (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {X : Type}
    [TopologicalSpace X] (ψ : OpenPartialHomeomorph X (Fin n → ℂ)) (s : X → (Σ k, ι k) → ℂ)
    (ξ : Fin n → ℂ) : Fin n → ℂ :=
  fun i => Q (segre (s (ψ.symm ξ))) i.succ / Q (segre (s (ψ.symm ξ))) 0
end SheetChartHolo
end GroundTheory.Heights₂.Heights.LowerBoundFree


