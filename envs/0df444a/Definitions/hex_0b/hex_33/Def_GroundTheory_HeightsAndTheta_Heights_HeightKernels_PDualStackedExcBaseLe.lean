-- Prove2me | Definitions.hex_0b.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcBaseLe
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcBaseLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:56.786446+00:00
-- url     : https://prove2.me/theorems/0b333d75-c3f0-5f2d-9f65-ecb3b0df3951
-- title:
--   PDual Stacked Exc Base Le
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Base Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcBaseLe.lean

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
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
namespace StackedExceptionalBaseBound
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
end StackedExceptionalBaseBound
end
end GroundTheory.Heights₂.Heights


