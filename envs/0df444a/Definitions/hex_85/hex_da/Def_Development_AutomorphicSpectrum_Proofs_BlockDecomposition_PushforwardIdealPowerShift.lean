-- Prove2me | Definitions.hex_85.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:51:26.171264+00:00
-- url     : https://prove2.me/theorems/85dadf50-632c-50d4-8e10-14341f341382
-- title:
--   Pushforward Ideal Power Shift
-- statement:
--   Definitions and structural lemmas for Pushforward Ideal Power Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardIdealPowerShift.lean

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_6f.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatibleStatement
import Definitions.hex_8c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineRestrictionFunctionsNaturalityStatement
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


