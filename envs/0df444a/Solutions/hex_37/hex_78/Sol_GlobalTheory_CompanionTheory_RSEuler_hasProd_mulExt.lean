-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.hasProd_mulExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:03.745689+00:00
-- url     : https://prove2.me/submissions/cf89cf7a-fa63-413d-91ed-1ff97cf44151

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_d2.hex_16.Thm_GlobalTheory_CompanionTheory_RSEuler_mulExt_zero
import Theorems.hex_01.hex_74.Thm_GlobalTheory_CompanionTheory_RSEuler_mulExt_one
import Theorems.hex_cd.hex_f6.Thm_GlobalTheory_CompanionTheory_RSEuler_mulExt_mul
import Theorems.hex_fd.hex_d5.Thm_GlobalTheory_CompanionTheory_RSEuler_mulExt_prime_pow
import Theorems.hex_00.hex_85.Thm_GlobalTheory_CompanionTheory_RSEuler_summable_norm_mulExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (h : ℕ → ℕ → ℂ) (σ : ℝ) (hσ : 1 < σ) (h0 : ∀ p, h p 0 = 1)
    (hb : ∀ p, p.Prime → ∀ n : ℕ, ‖h p n‖ ≤ ((n : ℝ) + 1) ^ 2 * (p : ℝ) ^ (-(n * σ))) :
    HasProd (fun p : Nat.Primes => ∑' e, h p e) (∑' m, mulExt h m) := by
  have := EulerProduct.eulerProduct_hasProd (f := mulExt h) (mulExt_one h)
    (fun hmn => mulExt_mul h hmn) (summable_norm_mulExt h σ hσ h0 hb) (mulExt_zero h)
  have e : (fun p : Nat.Primes => ∑' e, mulExt h ((p : ℕ) ^ e)) = fun p : Nat.Primes => ∑' e, h p e :=
    funext fun p => tsum_congr fun e => mulExt_prime_pow h h0 p.2 e
  rwa [e] at this
end GlobalTheory.CompanionTheory.RSEuler
