-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.frobenius_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:02.460116+00:00
-- url     : https://prove2.me/submissions/93701205-a8d6-4c77-985c-5b3789a06c1b

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (S : CycPerfd p) :
    frobenius (Sandwich.mu S.ε) = Sandwich.mu S.ε * frobenius (xi S.ε) := by
  have h := congrArg frobenius (xiN_mul_muN S 0)
  rw [map_mul, frobenius_muN] at h
  change frobenius (muN S 0) = muN S 0 * frobenius (xiN S 0)
  rw [← h, mul_comm]
end GlobalTheory.PerfdLat.OmegaProj
