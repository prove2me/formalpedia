-- Prove2me | solution 1 for GlobalTheory.finite_order_unipotent_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:11:41.165151+00:00
-- url     : https://prove2.me/submissions/be44cc63-d331-40d7-a86f-40aaa32385c2

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_be.hex_84.Thm_GlobalTheory_FiniteOrderUnipotent_coprime_order
import Theorems.hex_2c.hex_9d.Thm_GlobalTheory_FiniteOrderUnipotent_prime_order
import Theorems.hex_45.hex_9f.Thm_GlobalTheory_FiniteOrderUnipotent_nil_index
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_FiniteOrderUnipotent_kill_geom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open FiniteOrderUnipotent
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [AddCommGroup A] (β : A →+ A) (n g r m : ℕ),
    0 < n → (∀ x : A, β^[n] x = x) → g.Prime → r + 2 ≤ g → (∀ x : A, ∃ y : A, g • y = x) →
    (∀ x : A, ∃ j : ℕ, g ^ j • x = 0) →
    (∃ T : Finset A, T.card ≤ g ^ r ∧ ∀ x : A, g • x = 0 → x ∈ T) →
    (∀ x : A, g • x = 0 → (fun z => β z - z)^[m] x = 0) → ∀ x : A, β x = x := by
  intro A _ β n g r m hn hβ hg hrg hdiv hprim hT hu
  obtain ⟨T, hTc, hTA⟩ := hT
  let B : AddMonoid.End A := β
  have hBn : B ^ n = 1 := by
    ext x
    rw [AddMonoid.End.coe_pow]
    exact hβ x
  have hcoe : ⇑(B - 1) = fun z => β z - z := rfl
  have hm : ∀ x : A, g • x = 0 → ((B - 1) ^ m) x = 0 := by
    intro x hx
    rw [AddMonoid.End.coe_pow, hcoe]
    exact hu x hx
  have hr := nil_index hg T hTc hTA (B - 1) m hm
  obtain ⟨a, n', hndvd, hnn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' g hg.ne_one
  have hcop : Nat.Coprime n' g := ((Nat.Prime.coprime_iff_not_dvd hg).mpr hndvd).symm
  have claim : ∀ (a : ℕ) (C : AddMonoid.End A), (∀ x : A, g • x = 0 → ((C - 1) ^ r) x = 0) →
      C ^ (g ^ a) = 1 → C = 1 := by
    intro a
    induction a with
    | zero => intro C _ h; simpa using h
    | succ a ih =>
      intro C hC hCa
      have hCg : C ^ g = 1 :=
        ih (C ^ g) (kill_geom C g hC) (by rw [← pow_mul, ← pow_succ']; exact hCa)
      exact prime_order hg hprim hdiv C r hrg hCg hC
  have hB1 : B ^ (g ^ a) = 1 := by
    refine coprime_order hprim (B ^ (g ^ a)) n' r ?_ hcop (kill_geom B (g ^ a) hr)
    rw [← pow_mul, ← hnn, hBn]
  have hB : B = 1 := claim a B hr hB1
  intro x
  show B x = x
  rw [hB]
  rfl
end GlobalTheory
