-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:26.178785+00:00
-- url     : https://prove2.me/submissions/b8204928-fc54-484c-9c3e-a22043cd728a

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
import Theorems.hex_c6.hex_7b.Thm_GlobalTheory_CompanionTheory_SqrtCount_pow_dvd_of_pow_dvd_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (a b : ℤ) (j h : ℕ)
    (hb : ¬ (p : ℤ) ^ (h + 1) ∣ b) (hd : (p : ℤ) ^ j ∣ a ^ 2 - b ^ 2) :
    (p : ℤ) ^ (j - h) ∣ a - b ∨ (p : ℤ) ^ (j - h) ∣ a + b := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [hfac] at hd
  by_cases h1 : (p : ℤ) ^ (h + 1) ∣ a - b
  · have h2 : ¬ (p : ℤ) ^ (h + 1) ∣ a + b := by
      intro h2
      have h3 : (p : ℤ) ^ (h + 1) ∣ 2 * b := by
        have := dvd_sub h2 h1
        have e : a + b - (a - b) = 2 * b := by ring
        rwa [e] at this
      have h4 : IsCoprime ((p : ℤ) ^ (h + 1)) 2 := by
        apply IsCoprime.pow_left
        have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hodd
        exact_mod_cast Nat.isCoprime_iff_coprime.2 this
      exact hb (h4.dvd_of_dvd_mul_left h3)
    left
    rw [mul_comm] at hd
    exact pow_dvd_of_pow_dvd_mul hpz h j _ _ h2 hd
  · right
    exact pow_dvd_of_pow_dvd_mul hpz h j _ _ h1 hd
end GlobalTheory.CompanionTheory.SqrtCount
