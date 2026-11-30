-- Prove2me | solution 1 for GlobalTheory.K5.Rel.IsGen.tau_pow_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:24.320547+00:00
-- url     : https://prove2.me/submissions/a5a03a65-403f-40b2-bc80-a7b58c6cf477

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_64.hex_6b.Thm_GlobalTheory_K5_Rel_IsGen_tau_pow_zeta
import Theorems.hex_9a.hex_3c.Thm_GlobalTheory_KumDlog_IsDer_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
namespace GlobalTheory.K5.Rel
namespace IsGen
theorem _root_.solution (h : IsGen T m s τ γ) (b n : ℕ) :
    (τ ^ b) (T.qq n) = T.ζ n ^ (p ^ s * b) * T.qq n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h.2.1, map_mul, map_pow, h.tau_pow_zeta, ih]; ring
end IsGen
end GlobalTheory.K5.Rel
