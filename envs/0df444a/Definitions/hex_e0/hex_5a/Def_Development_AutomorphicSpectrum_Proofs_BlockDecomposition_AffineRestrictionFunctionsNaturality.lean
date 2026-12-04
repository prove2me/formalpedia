-- Prove2me | Definitions.hex_e0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineRestrictionFunctionsNaturality
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineRestrictionFunctionsNaturality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:38:33.633994+00:00
-- url     : https://prove2.me/theorems/e05abb4a-279a-5aef-9fc0-3518ecd553ad
-- title:
--   Affine Restriction Functions Naturality
-- statement:
--   Definitions and structural lemmas for Affine Restriction Functions Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineRestrictionFunctionsNaturality.lean

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
namespace GlobalTheory.CompanionTheory.GE.FormalShift
attribute [local instance] algebraOfOver
end GlobalTheory.CompanionTheory.GE.FormalShift


