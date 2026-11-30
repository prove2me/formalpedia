-- Prove2me | Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:56.242758+00:00
-- url     : https://prove2.me/theorems/400c9565-8ff5-5493-b1a7-129d76498d5e
-- title:
--   PDual Stacked Exc Cycle
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
namespace StackedExceptionalCycle
section Krull
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
end Krull
section Length
variable {A : Type*} [CommRing A]
end Length
section Divisor
variable {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
end Divisor
section Graph
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]
end Graph
end StackedExceptionalCycle
end
end GroundTheory.Heights₂.Heights


