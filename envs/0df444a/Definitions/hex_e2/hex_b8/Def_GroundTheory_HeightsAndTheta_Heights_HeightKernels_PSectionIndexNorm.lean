-- Prove2me | Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:29.81408+00:00
-- url     : https://prove2.me/theorems/e2b82a76-dbf6-5374-8e39-1b8b0ad4ba24
-- title:
--   PSection Index Norm
-- statement:
--   Definitions and structural lemmas for PSection Index Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean

import Mathlib
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
import Definitions.hex_ae.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineIndex
import Definitions.hex_a5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLineDegree
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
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
namespace SectionIndexNormAlt
variable {T : Type} {K' : Type} [Field K'] {y : (Σ _ : Unit, T) → K'}
end SectionIndexNormAlt
end
end GroundTheory.Heights₂.Heights


