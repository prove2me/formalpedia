-- Prove2me | Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:49.4474+00:00
-- url     : https://prove2.me/theorems/f9177b7b-6dc0-5cbd-97ef-8a2b69ecb095
-- title:
--   Epsilon Sub One Dvd Ainf Coeff Zero Of Theta Vanishing
-- statement:
--   Definitions and structural lemmas for Epsilon Sub One Dvd Ainf Coeff Zero Of Theta Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKGal
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.EpsCoeff
variable {l : ℕ} [hl : Fact l.Prime]
abbrev rt (ε : OCb l) (n : ℕ) : OCb l := ((frobeniusEquiv (OCb l) l).symm)^[n] ε
def xin (ε : OCb l) (n : ℕ) : Ainf l :=
  ∑ i ∈ Finset.range l, (WittVector.teichmuller l (rt ε (n + 1))) ^ i
end GlobalTheory.EpsCoeff
namespace GlobalTheory
end GlobalTheory


