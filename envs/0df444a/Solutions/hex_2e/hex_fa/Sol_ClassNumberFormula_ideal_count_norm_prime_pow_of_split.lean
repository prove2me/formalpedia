-- Prove2me | solution 1 for ClassNumberFormula.ideal_count_norm_prime_pow_of_split
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T19:19:29.671459+00:00
-- url     : https://prove2.me/submissions/fa3b3252-566e-4221-8178-3b08ccaf60ce

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField

private lemma ideal_eq_of_associated {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  have hu1 : (u : Ideal (𝓞 K)) = 1 := by
    refine le_antisymm (le_top.trans_eq Ideal.one_eq_top.symm) ?_
    calc (1 : Ideal (𝓞 K)) = (u : Ideal (𝓞 K)) * (u⁻¹ : (Ideal (𝓞 K))ˣ) := u.mul_inv.symm
      _ ≤ (u : Ideal (𝓞 K)) := Ideal.mul_le_left
  rw [hu1, mul_one]

theorem solution (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (𝔭 𝔮 : Ideal (𝓞 K)) (hne : 𝔭 ≠ 𝔮) (hpI : 𝔭.IsPrime) (hqI : 𝔮.IsPrime)
    (hnormp : Ideal.absNorm 𝔭 = p) (hnormq : Ideal.absNorm 𝔮 = p)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔭 * 𝔮) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = (k + 1 : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnormp
    omega
  have hq_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnormq
    omega
  have hp_prime : Prime 𝔭 := Ideal.prime_of_isPrime hp_ne_bot hpI
  have hq_prime : Prime 𝔮 := Ideal.prime_of_isPrime hq_ne_bot hqI
  have hdvd_prod : ∀ m n : ℕ, ∀ I : Ideal (𝓞 K),
      I ∣ 𝔭 ^ m * 𝔮 ^ n → ∃ a ≤ m, ∃ b ≤ n, I = 𝔭 ^ a * 𝔮 ^ b := by
    intro m
    induction m with
    | zero =>
      intro n I hdvd
      rw [pow_zero, one_mul] at hdvd
      obtain ⟨b, hbn, hassoc⟩ := (dvd_prime_pow hq_prime n).mp hdvd
      exact ⟨0, Nat.zero_le _, b, hbn, by simpa using ideal_eq_of_associated hassoc⟩
    | succ m ih =>
      intro n I hdvd
      by_cases hdivp : 𝔭 ∣ I
      · obtain ⟨I', rfl⟩ := hdivp
        have hdvd' : I' ∣ 𝔭 ^ m * 𝔮 ^ n := by
          rw [pow_succ', mul_assoc] at hdvd
          exact (mul_dvd_mul_iff_left hp_prime.ne_zero).mp hdvd
        obtain ⟨a, ham, b, hbn, hI'⟩ := ih n I' hdvd'
        exact ⟨a + 1, Nat.succ_le_succ ham, b, hbn, by rw [hI', pow_succ', mul_assoc]⟩
      · obtain ⟨J, hIJ⟩ := hdvd
        have hp_dvd_prod : 𝔭 ∣ I * J := by
          rw [← hIJ, pow_succ', mul_assoc]
          exact dvd_mul_right _ _
        rcases hp_prime.dvd_or_dvd hp_dvd_prod with hpI_dvd | hpJ_dvd
        · exact absurd hpI_dvd hdivp
        · obtain ⟨J', rfl⟩ := hpJ_dvd
          have heq : 𝔭 ^ m * 𝔮 ^ n = I * J' := by
            apply mul_left_cancel₀ hp_prime.ne_zero
            calc 𝔭 * (𝔭 ^ m * 𝔮 ^ n) = 𝔭 ^ (m + 1) * 𝔮 ^ n := by rw [pow_succ', mul_assoc]
              _ = I * (𝔭 * J') := hIJ
              _ = 𝔭 * (I * J') := by ring
          obtain ⟨a, ham, b, hbn, hIeq⟩ := ih n I ⟨J', heq⟩
          exact ⟨a, Nat.le_succ_of_le ham, b, hbn, hIeq⟩
  have hI_form : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ k →
      ∃ a ≤ k, I = 𝔭 ^ a * 𝔮 ^ (k - a) := by
    intro I hI
    have hmem : ((p ^ k : ℕ) : 𝓞 K) ∈ I := by
      rw [← hI]
      exact Ideal.absNorm_mem I
    have hdvd : I ∣ 𝔭 ^ k * 𝔮 ^ k := by
      rw [Ideal.dvd_iff_le, ← mul_pow, ← hfact, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_iff_mem]
      simpa [Nat.cast_pow] using hmem
    obtain ⟨a, hak, b, hbk, hIeq⟩ := hdvd_prod k k I hdvd
    have hnorm_eq : p ^ k = p ^ (a + b) := by
      calc p ^ k = Ideal.absNorm I := hI.symm
        _ = Ideal.absNorm (𝔭 ^ a * 𝔮 ^ b) := by rw [hIeq]
        _ = Ideal.absNorm (𝔭 ^ a) * Ideal.absNorm (𝔮 ^ b) := map_mul Ideal.absNorm _ _
        _ = p ^ a * p ^ b := by rw [map_pow, map_pow, hnormp, hnormq]
        _ = p ^ (a + b) := (pow_add p a b).symm
    have hab : a + b = k := (Nat.pow_right_injective hp.two_le hnorm_eq).symm
    exact ⟨a, hak, by rw [hIeq, show b = k - a by omega]⟩
  have hinj : ∀ a b : ℕ, a ≤ k → b ≤ k →
      𝔭 ^ a * 𝔮 ^ (k - a) = 𝔭 ^ b * 𝔮 ^ (k - b) → a = b := by
    have hlt_absurd : ∀ a b : ℕ, a < b → b ≤ k →
        𝔭 ^ a * 𝔮 ^ (k - a) = 𝔭 ^ b * 𝔮 ^ (k - b) → False := by
      intro a b hab hbk heq
      have hpa_ne : 𝔭 ^ a ≠ 0 := pow_ne_zero a hp_prime.ne_zero
      have heq' : 𝔮 ^ (k - a) = 𝔭 ^ (b - a) * 𝔮 ^ (k - b) := by
        apply mul_left_cancel₀ hpa_ne
        calc 𝔭 ^ a * 𝔮 ^ (k - a) = 𝔭 ^ b * 𝔮 ^ (k - b) := heq
          _ = 𝔭 ^ (a + (b - a)) * 𝔮 ^ (k - b) := by rw [Nat.add_sub_of_le hab.le]
          _ = 𝔭 ^ a * (𝔭 ^ (b - a) * 𝔮 ^ (k - b)) := by rw [pow_add, mul_assoc]
      have hp_dvd_qpow : 𝔭 ∣ 𝔮 ^ (k - a) := by
        rw [heq', show b - a = (b - a - 1) + 1 by omega, pow_succ', mul_assoc]
        exact dvd_mul_right _ _
      have hp_dvd_q : 𝔭 ∣ 𝔮 := hp_prime.dvd_of_dvd_pow hp_dvd_qpow
      have hle : 𝔮 ≤ 𝔭 := Ideal.le_of_dvd hp_dvd_q
      have hq_max : 𝔮.IsMaximal := hqI.isMaximal hq_ne_bot
      exact hne (hq_max.eq_of_le hpI.ne_top hle).symm
    intro a b hak hbk heq
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · exact hlt_absurd a b hlt hbk heq
    · exact hlt_absurd b a hgt hak heq.symm
  let f : Fin (k + 1) → {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} := fun i =>
    ⟨𝔭 ^ (i : ℕ) * 𝔮 ^ (k - (i : ℕ)), by
      rw [map_mul, map_pow, map_pow, hnormp, hnormq, ← pow_add]
      congr 1
      omega⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval : 𝔭 ^ (i : ℕ) * 𝔮 ^ (k - (i : ℕ)) = 𝔭 ^ (j : ℕ) * 𝔮 ^ (k - (j : ℕ)) :=
        congrArg Subtype.val hij
      exact Fin.ext (hinj i.1 j.1 (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2) hval)
    · rintro ⟨I, hI⟩
      obtain ⟨a, hak, hIeq⟩ := hI_form I hI
      exact ⟨⟨a, Nat.lt_succ_of_le hak⟩, Subtype.ext hIeq.symm⟩
  let e : Fin (k + 1) ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
    Equiv.ofBijective f hf_bij
  rw [Nat.card_congr e.symm, Nat.card_fin]
  push_cast
  ring
