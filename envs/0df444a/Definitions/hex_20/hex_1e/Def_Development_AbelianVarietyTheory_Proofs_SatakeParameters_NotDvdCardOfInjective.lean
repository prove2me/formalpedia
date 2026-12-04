-- Prove2me | Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:47:33.453524+00:00
-- url     : https://prove2.me/theorems/201e189f-af85-5eb3-b482-24a98c14b9d1
-- title:
--   Not Dvd Card Of Injective
-- statement:
--   Definitions and structural lemmas for Not Dvd Card Of Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
section Stab
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
end Stab
section Pair
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
end Pair
section Period
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Period
end GlobalTheory.ColPeriod


