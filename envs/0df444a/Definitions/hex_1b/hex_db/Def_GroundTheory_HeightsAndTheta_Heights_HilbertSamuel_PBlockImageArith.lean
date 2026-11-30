-- Prove2me | Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:12:37.361597+00:00
-- url     : https://prove2.me/theorems/1bdbac34-c9ed-540d-9b69-2d9c928168d6
-- title:
--   PBlock Image Arith
-- statement:
--   Definitions and structural lemmas for PBlock Image Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace BlockImageArithmetic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
end BlockImageArithmetic
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


