-- Prove2me | Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:06:48.538218+00:00
-- url     : https://prove2.me/theorems/db6f115e-d48a-5a5c-b3ce-b7e4476e721a
-- title:
--   PDual Top Basis Change
-- statement:
--   Definitions and structural lemmas for PDual Top Basis Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean

import Mathlib
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
namespace TopDualBasisChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i}
end TopDualBasisChange
end
end GroundTheory.Heights₂.Heights


