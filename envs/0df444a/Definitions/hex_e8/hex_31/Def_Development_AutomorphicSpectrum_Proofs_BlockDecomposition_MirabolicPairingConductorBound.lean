-- Prove2me | Definitions.hex_e8.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:24.020425+00:00
-- url     : https://prove2.me/theorems/e831a4bd-54d7-41f1-ad1d-771b0a0d7a6d
-- title:
--   Mirabolic Pairing Conductor Bound
-- statement:
--   Definitions and structural lemmas for Mirabolic Pairing Conductor Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorBound.lean

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_ff.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuousStatement
import Definitions.hex_94.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishingStatement
import Definitions.hex_8b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShearStatement
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembershipStatement
import Definitions.hex_c1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedBoxIntegralIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
namespace GlobalTheory.CompanionTheory.MirPair
end GlobalTheory.CompanionTheory.MirPair


