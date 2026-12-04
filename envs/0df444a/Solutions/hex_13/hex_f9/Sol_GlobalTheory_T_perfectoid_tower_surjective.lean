-- Prove2me | solution 1 for GlobalTheory.T.perfectoid_tower_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:19.684698+00:00
-- url     : https://prove2.me/submissions/dbf65702-e848-42be-bc37-16d54086c3b9

import Mathlib
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjective
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjectiveStatement
import Theorems.hex_7b.hex_af.Thm_GlobalTheory_pflat_dvd_of_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] (φ : A →+* R), (p : A) ≠ 0 → Function.Surjective ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp φ) → RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp φ) = Ideal.span {(p : A)} → ∀ π : ℕ → A, π 0 = p → (∀ n, π (n + 1) ^ p = π n) → (∀ (n : ℕ) (x : A), (p : A) ∣ x ^ (p ^ n) → π n ∣ x) → ∃ pflat : PreTilt R p, PreTilt.untilt pflat = (p : R) ∧ ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → pflat ∣ c := by
  first | exact @GlobalTheory.pflat_dvd_of_roots | exact GlobalTheory.pflat_dvd_of_roots | (intros; apply GlobalTheory.pflat_dvd_of_roots <;> assumption)
end _root_.GlobalTheory.T
