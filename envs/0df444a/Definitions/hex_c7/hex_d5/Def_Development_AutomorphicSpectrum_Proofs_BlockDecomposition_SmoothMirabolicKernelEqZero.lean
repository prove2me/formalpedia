-- Prove2me | Definitions.hex_c7.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:19:05.611711+00:00
-- url     : https://prove2.me/theorems/c7d5bc8f-9a7c-5e1a-a57e-ad78650705a4
-- title:
--   Smooth Mirabolic Kernel Eq Zero
-- statement:
--   Definitions and structural lemmas for Smooth Mirabolic Kernel Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMirabolicKernelEqZero.lean

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_ac.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacterStatement
import Definitions.hex_05.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantSmallBoxesStatement
import Definitions.hex_1d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformTwistedInvarianceOnBallStatement
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedBySmallBoxStatement
import Definitions.hex_b2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmoothStatement
import Definitions.hex_d4.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGivenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
namespace GlobalTheory.CompanionTheory.MirFourier
end GlobalTheory.CompanionTheory.MirFourier
end


