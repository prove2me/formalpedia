-- Prove2me | Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:04:25.618251+00:00
-- url     : https://prove2.me/theorems/9c367d3e-6427-5787-b7c0-88f1187d8d3e
-- title:
--   Idempotents Of Prime Power Root Of Unity
-- statement:
--   Definitions and structural lemmas for Idempotents Of Prime Power Root Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsOfPrimePowerRootOfUnity.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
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
namespace GlobalTheory.CompanionTheory.RootsLC
section Fourier
variable {O S : Type*} [CommRing O] [IsDomain O] [CommRing S]
noncomputable def proj (φ : O →+* S) (ω : O) (q : ℕ) (z : S) (k : ℕ) : S :=
  ∑ i ∈ Finset.range q, (z * φ ω ^ k) ^ i
variable (φ : O →+* S) {ζ ω : O} {q : ℕ} {z : S}
end Fourier
section Teich
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
end Teich
end GlobalTheory.CompanionTheory.RootsLC


