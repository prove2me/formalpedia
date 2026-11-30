-- Prove2me | Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:29.755974+00:00
-- url     : https://prove2.me/theorems/8837dd02-6319-5586-bdbd-b0ab691707ad
-- title:
--   Mem Fixed Iff Idempotent Sum
-- statement:
--   Definitions and structural lemmas for Mem Fixed Iff Idempotent Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFixedIffIdempotentSum.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
namespace GlobalTheory.CompanionTheory.FixW
section Idem
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
end Idem
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
end GlobalTheory.CompanionTheory.FixW


