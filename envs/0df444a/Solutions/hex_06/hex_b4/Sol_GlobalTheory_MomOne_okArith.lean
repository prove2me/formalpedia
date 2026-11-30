-- Prove2me | solution 1 for GlobalTheory.MomOne.okArith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:31:06.720606+00:00
-- url     : https://prove2.me/submissions/71dac61f-53e2-43d7-8733-fe68b90e0618

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_40.hex_a6.Thm_GlobalTheory_MomOne_OKArith_sq_two_w
import Theorems.hex_2f.hex_e9.Thm_GlobalTheory_MomOne_OKArith_w_sq
import Theorems.hex_c2.hex_dc.Thm_GlobalTheory_MomOne_OKArith_conj_el
import Theorems.hex_25.hex_76.Thm_GlobalTheory_MomOne_OKArith_im_w
import Theorems.hex_21.hex_de.Thm_GlobalTheory_MomOne_OKArith_coord_unique
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_MomOne_OKArith_in_mul
import Theorems.hex_64.hex_e1.Thm_GlobalTheory_MomOne_OKArith_in_conj
import Theorems.hex_e0.hex_6e.Thm_GlobalTheory_MomOne_OKArith_not_dvd
import Theorems.hex_bb.hex_3d.Thm_GlobalTheory_MomOne_OKArith_exists_r
import Theorems.hex_c4.hex_71.Thm_GlobalTheory_MomOne_OKArith_exists_approx
import Theorems.hex_f7.hex_38.Thm_GlobalTheory_MomOne_OKArith_norm_le_iff
import Theorems.hex_00.hex_62.Thm_GlobalTheory_MomOne_OKArith_int_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory.MomOne.OKArith
namespace GlobalTheory.MomOne
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]), d.Prime → d % 16 = 7 → Split d q → (InOK d 1 ∧ InOK d (wK d) ∧ ∀ α β, InOK d α → InOK d β → InOK d (α + β) ∧ InOK d (α * β) ∧ InOK d (-α) ∧ InOK d (conj α)) ∧ (∀ α, InOK d α → (∃ a : ℤ_[q], ι α = zc a) ∧ (∃ N : ℕ, (N : ℂ) = α * conj α) ∧ α ∈ algebraicClosure ℚ ℂ) ∧ (∀ (α : ℂ) (n : ℕ), InOK d α → ‖ι α‖ ≤ (q : ℝ) ^ (-(n : ℤ)) → ‖ι (conj α)‖ ≤ (q : ℝ) ^ (-(n : ℤ)) → InOK d (α / (q : ℂ) ^ n)) ∧ (∀ m s : ℕ, Nat.Coprime s q → ∃ e, InOK d e ∧ ‖ι ((s : ℂ) * e) - 1‖ ≤ (q : ℝ) ^ (-(m : ℤ)) ∧ ‖ι (conj e)‖ ≤ (q : ℝ) ^ (-(m : ℤ))) ∧ (∀ n : ℕ, ∃ α, InOK d α ∧ ‖ι α‖ ≤ (q : ℝ) ^ (-(n : ℤ)) ∧ ¬ InOK d (α / 2)) ∧ (∀ x y, InOK d x → InOK d y → ∃ k : ℤ, (h1 d x y).im = k) ∧ ¬ q ∣ d := by
  intro d q hq ι hd h16 hs
  obtain ⟨k, hk⟩ : ∃ k, 4 * k = d + 1 := ⟨(d + 1) / 4, by omega⟩
  obtain ⟨r, hr, hu⟩ := exists_r hk hs ι
  have e1 : ∀ u v : ℤ, ι ((u : ℂ) + v * wK d) = zcHom q (u + v * r) := by
    intro u v; simp [hr]
  have e2 : ∀ u v : ℤ, ι (conj ((u : ℂ) + v * wK d)) = zcHom q (u + v * (1 - r)) := by
    intro u v; rw [conj_el]; simp [hr]
  refine ⟨⟨⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩, fun α β ha hb => ⟨?_, in_mul hk ha hb, ?_, in_conj ha⟩⟩,
    ?_, ?_, ?_, ?_, ?_, not_dvd hs⟩
  · obtain ⟨u, v, rfl⟩ := ha
    obtain ⟨u', v', rfl⟩ := hb
    exact ⟨u + u', v + v', by push_cast; ring⟩
  · obtain ⟨u, v, rfl⟩ := ha
    exact ⟨-u, -v, by push_cast; ring⟩
  · rintro α ⟨u, v, rfl⟩
    refine ⟨⟨_, e1 u v⟩, ?_, ?_⟩
    · have hk1 : (1 : ℤ) ≤ k := by omega
      have hpos : 0 ≤ u ^ 2 + u * v + k * v ^ 2 := by nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
      obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hpos
      refine ⟨N, ?_⟩
      have hN' : (u : ℂ) ^ 2 + u * v + k * v ^ 2 = N := by exact_mod_cast hN
      rw [conj_el]
      linear_combination -hN' + (v : ℂ) ^ 2 * w_sq hk
    · have h1 : (2 * wK d - 1) ∈ algebraicClosure ℚ ℂ := by
        rw [mem_algebraicClosure_iff]
        refine IsAlgebraic.of_pow two_pos ?_
        rw [sq_two_w, ← mem_algebraicClosure_iff]
        exact neg_mem (natCast_mem _ _)
      have h2 : wK d = ((2 * wK d - 1) + 1) / ((2 : ℕ) : ℂ) := by push_cast; ring
      have h3 : wK d ∈ algebraicClosure ℚ ℂ := by
        rw [h2]; exact div_mem (add_mem h1 (one_mem _)) (natCast_mem _ _)
      exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h3)
  · rintro α n ⟨u, v, rfl⟩ h1 h2
    rw [e1, norm_le_iff] at h1
    rw [e2, norm_le_iff] at h2
    have hv : (q : ℤ_[q]) ^ n ∣ (v : ℤ_[q]) := by
      have := dvd_sub h1 h2
      rw [show (u + v * r - (u + v * (1 - r)) : ℤ_[q]) = v * (2 * r - 1) by ring] at this
      exact hu.dvd_mul_right.1 this
    have hu' : (q : ℤ_[q]) ^ n ∣ (u : ℤ_[q]) := by
      have := dvd_sub h1 (hv.mul_right r)
      simpa using this
    obtain ⟨a, rfl⟩ := int_dvd hu'
    obtain ⟨b, rfl⟩ := int_dvd hv
    refine ⟨a, b, ?_⟩
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
    push_cast
    field_simp
  · intro m s hsq
    have hsu : IsUnit (s : ℤ_[q]) := by
      rw [PadicInt.isUnit_iff]
      have h1 : ¬ ‖((s : ℤ) : ℤ_[q])‖ < 1 := by
        rw [PadicInt.norm_int_lt_one_iff_dvd]
        have := (Nat.Prime.coprime_iff_not_dvd hq.out).1 hsq.symm
        exact_mod_cast this
      push_cast at h1
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h1)
    obtain ⟨t, ht⟩ := hsu.exists_right_inv
    obtain ⟨u, v, h1, h2⟩ := exists_approx hu t 0 m
    refine ⟨u + v * wK d, ⟨u, v, rfl⟩, ?_, ?_⟩
    · have : ι ((s : ℂ) * (u + v * wK d)) - 1 = zcHom q (s * (u + v * r - t)) := by
        rw [map_mul, e1, mul_sub, ht]; simp
      rw [this, norm_le_iff]
      exact h1.mul_left _
    · rw [e2, norm_le_iff]; simpa using h2
  · intro n
    by_cases h2 : q = 2
    · obtain ⟨u, v, h1, h3⟩ := exists_approx hu 0 1 (n + 1)
      refine ⟨u + v * wK d, ⟨u, v, rfl⟩, ?_, ?_⟩
      · rw [e1, norm_le_iff]
        exact (pow_dvd_pow _ (Nat.le_succ n)).trans (by simpa using h1)
      · rintro ⟨a, b, hab⟩
        have h4 : (u : ℂ) + v * wK d = ((2 * a : ℤ) : ℂ) + ((2 * b : ℤ) : ℂ) * wK d := by
          push_cast; linear_combination 2 * hab
        obtain ⟨rfl, rfl⟩ := coord_unique hd.pos h4
        have h5 : (q : ℤ_[q]) ∣ _ := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h3
        have h6 : (q : ℤ_[q]) ∣ ((2 * a : ℤ) + (2 * b : ℤ) * (1 - r)) := by
          refine ⟨a + b * (1 - r), ?_⟩
          have : (q : ℤ_[q]) = 2 := by
            have := congrArg (Nat.cast : ℕ → ℤ_[q]) h2
            simpa using this
          rw [this]; push_cast; ring
        have h7 := dvd_sub h6 h5
        rw [sub_sub_cancel] at h7
        exact PadicInt.prime_p.not_dvd_one h7
    · refine ⟨(q : ℂ) ^ n, ⟨q ^ n, 0, by simp⟩, ?_, ?_⟩
      · have : ι ((q : ℂ) ^ n) = zcHom q (q ^ n) := by simp
        rw [this, norm_le_iff]
      · rintro ⟨a, b, hab⟩
        have h4 : ((q ^ n : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * wK d
            = ((2 * a : ℤ) : ℂ) + ((2 * b : ℤ) : ℂ) * wK d := by
          push_cast; linear_combination 2 * hab
        have h5 := (coord_unique hd.pos h4).1
        have h6 : (2 : ℕ) ∣ q ^ n := by
          have : (2 : ℤ) ∣ q ^ n := ⟨a, h5⟩
          exact_mod_cast this
        exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.out).1
          (Nat.prime_two.dvd_of_dvd_pow h6)).symm
  · intro x y hx hy
    obtain ⟨u, v, h⟩ := in_mul hk hx (in_conj hy)
    refine ⟨v, ?_⟩
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd.pos)
    unfold h1
    rw [h, Complex.im_ofReal_mul]
    simp [im_w]
    field_simp
end GlobalTheory.MomOne
