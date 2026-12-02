-- Prove2me | Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleRootsLiftToTilt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleRootsLiftToTilt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:56.927192+00:00
-- url     : https://prove2.me/theorems/8e312120-248b-5561-b45b-eeaaea1c03db
-- title:
--   Compatible Roots Lift To Tilt
-- statement:
--   Definitions and structural lemmas for Compatible Roots Lift To Tilt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleRootsLiftToTilt.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ec.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpSurjectiveKerSpan
import Definitions.hex_5a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicCompleteStatement
import Definitions.hex_9e.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
namespace GlobalTheory.CompanionTheory.Untilt
section Adic
variable {R : Type*} [CommRing R]
end Adic
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
end GlobalTheory.CompanionTheory.Untilt


