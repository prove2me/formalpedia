-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.mem_of_forall_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:54.559856+00:00
-- url     : https://prove2.me/submissions/0345415c-cfc0-4747-9cde-e306506067ef

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
import Theorems.hex_0e.hex_ca.Thm_GlobalTheory_CmIdealGlue_exists_coprime_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
namespace GlobalTheory.CmIdealGlue
theorem _root_.solution (J : Ideal Λ) (m : ℕ) (hm : 0 < m) (hmJ : (m : Λ) ∈ J) (x : Λ)
    (hx : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ) x ∈
      J.map (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ).toRingHom) :
    x ∈ J := by
  classical
  have hex : ∃ g : ℕ, 0 < g ∧ (g : Λ) * x ∈ J := ⟨m, hm, J.mul_mem_right _ hmJ⟩
  set g := Nat.find hex with hg
  obtain ⟨hg0, hgJ⟩ := Nat.find_spec hex

  have hdvd : ∀ n : ℕ, 0 < n → (n : Λ) * x ∈ J → g ∣ n := by
    intro n hn hnJ
    have hgcd0 : 0 < Nat.gcd g n := Nat.gcd_pos_of_pos_left _ hg0
    have hgcdJ : ((Nat.gcd g n : ℕ) : Λ) * x ∈ J := by
      have e := Nat.gcd_eq_gcd_ab g n
      have e' : ((Nat.gcd g n : ℕ) : Λ) = (g : Λ) * ((Nat.gcdA g n : ℤ) : Λ) + (n : Λ) * ((Nat.gcdB g n : ℤ) : Λ) := by
        have := congrArg (fun z : ℤ => (z : Λ)) e
        push_cast at this
        exact this
      rw [e', add_mul]
      refine J.add_mem ?_ ?_
      · rw [mul_comm (g : Λ), mul_assoc]; exact J.mul_mem_left _ hgJ
      · rw [mul_comm (n : Λ), mul_assoc]; exact J.mul_mem_left _ hnJ
    have hle : g ≤ Nat.gcd g n := Nat.find_min' hex ⟨hgcd0, hgcdJ⟩
    have hge : Nat.gcd g n ≤ g := Nat.le_of_dvd hg0 (Nat.gcd_dvd_left g n)
    have : Nat.gcd g n = g := le_antisymm hge hle
    rw [← this]; exact Nat.gcd_dvd_right g n
  have hg1 : g = 1 := by
    by_contra hne
    have hp : (Nat.minFac g).Prime := Nat.minFac_prime hne
    haveI : Fact (Nat.minFac g).Prime := ⟨hp⟩
    obtain ⟨n, hn0, hnd, hnJ⟩ := exists_coprime_mul_mem J m hm hmJ x (Nat.minFac g) (hx _)
    exact hnd ((Nat.minFac_dvd g).trans (hdvd n hn0 hnJ))
  rw [← hg, hg1, Nat.cast_one, one_mul] at hgJ
  exact hgJ
end GlobalTheory.CmIdealGlue
