-- Prove2me | solution 1 for HZTractability.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:48:12.815157+00:00
-- url     : https://prove2.me/submissions/d202fe90-7e2f-47c2-9cd3-361abbf27071

import Mathlib
import Definitions.hex_10.hex_56.Def_HZTractability_kappa
import Definitions.hex_29.hex_26.Def_HZTractability_admissible
import Definitions.hex_6a.hex_61.Def_HZTractability_Lp
import Definitions.hex_a0.hex_a4.Def_HZTractability_bvQ

section
namespace HZTractability
namespace Dev.A2

lemma den_ge (a : ℚ) (h0 : 0 < a) (h1 : a < 1) : 2 ≤ Da a := by
  unfold Da
  have hp := a.den_pos
  by_contra hc
  have h1' : a.den = 1 := by omega
  have e := (Rat.den_eq_one_iff a).mp h1'
  have p0 : (0:ℚ) < (a.num : ℚ) := by rw [e]; exact h0
  have p1 : (a.num : ℚ) < 1 := by rw [e]; exact h1
  have q0 : 0 < a.num := by exact_mod_cast p0
  have q1 : a.num < 1 := by exact_mod_cast p1
  omega

end Dev.A2

set_option maxHeartbeats 2000000 in
theorem chk_lemma_A_2 (a : ℚ) (ha0 : 0 < a) (ha1 : a < 1) (τ : ℚ) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ kappa / 100) (K : ℕ) (hK : admissible a K) (h o : ℕ) (hh : h ≤ 2)
    (ho1 : 1 ≤ o) (ho2 : o ≤ 2) :
    (o : ℚ) * K < SLQ a K o ∧ SLQ a K o < (o : ℚ) * K + bvQ a h ∧
    ((o : ℚ) * K + bvQ a h) / SLQ a K o < a * Lp a K ∧
    (bb a : ℚ) + 1 < cvQ a K o ∧ cvQ a K o + 10 < a * Lp a K * SMQ a K o ∧
    3 * ((bb a : ℚ) + 1) * (1 + a) / K < 1 ∧
    10 < Lp a K * SHQ a ∧ (Lp a K + eta a τ K) * SHQ a < cvQ a K o ∧
    bvQ a h < cvQ a K o ∧ bvQ a h < a * Lp a K * SMQ a K o := by
  obtain ⟨hKpos, -, hKadm⟩ := hK
  have hD := Dev.A2.den_ge a ha0 ha1
  have hD' : (2:ℚ) ≤ (Da a : ℚ) := by exact_mod_cast hD
  have hCdef : (Cc a : ℚ) = 16 * (Da a : ℚ) ^ 2 := by simp [Cc]
  have hb : (bb a : ℚ) = 4 * (Cc a : ℚ) := by simp [bb]
  have hC : (64:ℚ) ≤ (Cc a : ℚ) := by rw [hCdef]; nlinarith
  have hu : 0 < 1 - a ^ 2 := by nlinarith
  have h1a : 0 < 1 - a := by linarith
  have hp : 0 < a ^ 2 * (1 - a) := by positivity
  have hN : 8 * (bb a : ℚ) + 40000 ≤ K * (a ^ 2 * (1 - a)) := by
    have e : 200 / kappa = (40000:ℚ) := by norm_num [kappa]
    rw [e] at hKadm
    rwa [div_le_iff₀ hp] at hKadm
  have hKq : (0:ℚ) < K := by exact_mod_cast hKpos
  have hτ : τ ≤ 1 := by
    have : kappa = 1/200 := rfl
    rw [this] at hτ1; linarith
  have ho1' : (1:ℚ) ≤ o := by exact_mod_cast ho1
  have ho2' : (o:ℚ) ≤ 2 := by exact_mod_cast ho2
  have hh2 : (h:ℚ) ≤ 2 := by exact_mod_cast hh
  have hh0 : (0:ℚ) ≤ h := by positivity
  generalize hCg : (Cc a : ℚ) = C at *
  generalize hbg : (bb a : ℚ) = b at *
  have ha2 : a ^ 2 < 1 := by nlinarith
  have ha2' : a ^ 2 * (1 - a) ≤ 1 := by nlinarith
  have hKN : 8 * b + 40000 ≤ K := by nlinarith
  have hKa : 8 * b + 40000 ≤ K * (1 - a) := by
    have : K * (a ^ 2 * (1 - a)) ≤ K * (1 - a) := by
      apply mul_le_mul_of_nonneg_left _ hKq.le
      nlinarith
    linarith
  have hKa2 : 8 * b + 40000 ≤ K * a ^ 2 := by
    have : K * (a ^ 2 * (1 - a)) ≤ K * a ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hKq.le
      nlinarith
    linarith
  -- g
  have hgu : gam a * K * (1 - a ^ 2) = a ^ 2 * K := by
    unfold gam; field_simp
  have hgpos : 0 < gam a * K := by
    unfold gam; positivity
  have hgge : a ^ 2 * K ≤ gam a * K := by nlinarith
  -- w
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = 3 * (1 - a ^ 2) / K := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwK : w * K = 3 * (1 - a ^ 2) := by rw [hw]; field_simp
  have hwg : w * (gam a * K) = 3 * a ^ 2 := by
    have hKu : (K:ℚ) * (1 - a ^ 2) ≠ 0 := by positivity
    apply mul_right_cancel₀ hKu
    calc w * (gam a * K) * (K * (1 - a ^ 2)) = (w * K) * (gam a * K * (1 - a ^ 2)) := by ring
      _ = _ := by rw [hwK, hgu]; ring
  have hL : a ^ 2 * Lp a K = 1 - w := by
    have : gam a * K ≠ 0 := hgpos.ne'
    unfold Lp
    have e : a ^ 2 * (1 / a ^ 2 - 3 / (gam a * K)) = 1 - 3 * a ^ 2 / (gam a * K) := by
      field_simp
    rw [e]
    have : 3 * a ^ 2 / (gam a * K) = w := by
      rw [div_eq_iff this]; linarith
    rw [this]
  have hw12 : w ≤ 1 / 2 := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith
  have hcv' : cvQ a K o = o * (gam a * K) - b := by unfold cvQ; rw [hbg]; ring
  have hog : gam a * K ≤ o * (gam a * K) := by
    have := mul_nonneg (sub_nonneg.mpr ho1') hgpos.le
    linarith
  have hog2 : (o:ℚ) * (gam a * K) ≤ 2 * (gam a * K) := by
    have := mul_nonneg (sub_nonneg.mpr ho2') hgpos.le
    linarith
  have hcv : (b + 1) < cvQ a K o := by
    rw [hcv']; linarith
  have hbv : bvQ a h ≤ b + 1 := by unfold bvQ; rw [hbg]; linarith
  have hbvpos : 0 < bvQ a h := by unfold bvQ; rw [hbg]; linarith
  have hSL : SLQ a K o = o * K + C := by unfold SLQ; rw [hCg]
  have h5 : cvQ a K o + 10 < a * Lp a K * SMQ a K o := by
    have e : a * Lp a K * SMQ a K o = (1 - w) * (cvQ a K o + C) := by
      unfold SMQ; rw [hCg]
      rw [← hL]; ring
    rw [e]
    have : w * (cvQ a K o + C) ≤ w * (2 * (gam a * K)) := by
      apply mul_le_mul_of_nonneg_left _ hw0.le
      rw [hcv']; linarith
    have e2 : w * (2 * (gam a * K)) = 6 * a ^ 2 := by linarith [hwg]
    have e3 : (1 - w) * (cvQ a K o + C) = cvQ a K o + C - w * (cvQ a K o + C) := by ring
    rw [e3]; linarith
  have h3 : ((o : ℚ) * K + bvQ a h) / SLQ a K o < a * Lp a K := by
    have hpos : 0 < SLQ a K o := by rw [hSL]; positivity
    rw [div_lt_iff₀ hpos]
    have key : a * (o * K + bvQ a h) < (1 - w) * (o * K + C) := by
      have hCK : C ≤ K := by linarith
      have hoK : (o:ℚ) * K ≤ 2 * K := mul_le_mul_of_nonneg_right ho2' hKq.le
      have t1 : w * (o * K + C) ≤ w * (3 * K) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0.le
      have t2 : w * (3 * K) = 9 * (1 - a ^ 2) := by linarith
      have t3 : (K:ℚ) * (1 - a) ≤ o * K * (1 - a) := by
        have := mul_nonneg (sub_nonneg.mpr ho1') (mul_nonneg hKq.le h1a.le)
        linarith
      have t4 : a * bvQ a h ≤ bvQ a h := by
        have := mul_nonneg (sub_nonneg.mpr ha1.le) hbvpos.le
        linarith
      have e : (1 - w) * (o * K + C) - a * (o * K + bvQ a h)
          = o * K * (1 - a) + C - w * (o * K + C) - a * bvQ a h := by ring
      have : 0 < (1 - w) * (o * K + C) - a * (o * K + bvQ a h) := by
        rw [e]; nlinarith
      linarith
    have e : a * (a * Lp a K * SLQ a K o) = (1 - w) * (o * K + C) := by
      rw [hSL, ← hL]; ring
    have h6 : a * (o * K + bvQ a h) < a * (a * Lp a K * SLQ a K o) := by
      rw [e]; exact key
    exact lt_of_mul_lt_mul_left h6 ha0.le
  refine ⟨?_, ?_, h3, ?_, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSL]; linarith
  · rw [hSL]; unfold bvQ; rw [hbg]; linarith
  · exact hcv
  · rw [div_lt_one hKq]; nlinarith
  · have e : Lp a K * SHQ a = (1 - w) * (2 * C) := by
      unfold SHQ; rw [hbg, hCg]
      calc Lp a K * (a ^ 2 * (b - 2 * C)) = a ^ 2 * Lp a K * (b - 2 * C) := by ring
        _ = _ := by rw [hL, hb]; ring
    rw [e]; nlinarith
  · have hηg : eta a τ K * (gam a * K) = 2 * τ := by
      have hga : gam a ≠ 0 := by
        intro h0; rw [h0] at hgpos; simp at hgpos
      have hKn : (K:ℚ) ≠ 0 := hKq.ne'
      unfold eta wp
      field_simp
    have hη : a ^ 2 * eta a τ K ≤ w := by
      have : a ^ 2 * eta a τ K * (gam a * K) ≤ w * (gam a * K) := by
        have : a ^ 2 * eta a τ K * (gam a * K) = a ^ 2 * (2 * τ) := by rw [← hηg]; ring
        rw [this, hwg]; nlinarith
      exact le_of_mul_le_mul_right this hgpos
    have e : (Lp a K + eta a τ K) * SHQ a = (a ^ 2 * Lp a K + a ^ 2 * eta a τ K) * (2 * C) := by
      unfold SHQ; rw [hbg, hCg]
      have : b = 4 * C := hb
      rw [this]; ring
    rw [e]
    have : (a ^ 2 * Lp a K + a ^ 2 * eta a τ K) ≤ 1 := by linarith
    nlinarith
  · linarith
  · linarith

end HZTractability

end

theorem solution : type_of% @HZTractability.chk_lemma_A_2 := @HZTractability.chk_lemma_A_2
