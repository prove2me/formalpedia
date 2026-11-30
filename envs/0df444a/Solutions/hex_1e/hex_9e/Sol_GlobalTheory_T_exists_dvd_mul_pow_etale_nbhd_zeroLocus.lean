-- Prove2me | solution 1 for GlobalTheory.T.exists_dvd_mul_pow_etale_nbhd_zeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:24:15.276281+00:00
-- url     : https://prove2.me/submissions/c98cceb7-b69a-4177-bd41-55f83a20ea00

import Mathlib
import Definitions.hex_09.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdMulPowEtaleNbhdZeroLocus
import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdMulPowEtaleNbhdZeroLocusStatement
import Theorems.hex_97.hex_18.Thm_GlobalTheory_LocDivEtale_exists_dvd_mul_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A' : Type) [CommRing B] [IsDedekindDomain B] [CommRing A'] [Algebra B A'] [Algebra.Etale B A'] (f : B), f ≠ 0 → IsNbhd B A' f → ∀ a ∈ nonZeroDivisors A', ∀ M : Ideal A', M.IsMaximal → algebraMap B A' f ∈ M → ∃ s ∉ M, ∃ N : ℕ, a ∣ s * algebraMap B A' f ^ N := by
  first | (exact @GlobalTheory.LocDivEtale.exists_dvd_mul_pow) | (exact GlobalTheory.LocDivEtale.exists_dvd_mul_pow) | (intros; apply GlobalTheory.LocDivEtale.exists_dvd_mul_pow <;> assumption)
end _root_.GlobalTheory.T
