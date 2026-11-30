-- Prove2me | solution 1 for ClassNumberFormula.ideal_count_norm_prime_pow_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T19:19:26.11771+00:00
-- url     : https://prove2.me/submissions/3afc0343-fc58-4f5a-bab5-48127e0a93ee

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
    (𝔓 : Ideal (𝓞 K)) (hP : 𝔓.IsPrime) (hnorm : Ideal.absNorm 𝔓 = p ^ 2)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔓) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      (if Even k then (1 : ℂ) else 0) := by
  have hp_pos : 0 < p := hp.pos
  have hP_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnorm
    have : 0 < p ^ 2 := pow_pos hp_pos 2
    omega
  have hP_prime : Prime 𝔓 := Ideal.prime_of_isPrime hP_ne_bot hP
  have hI_form : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ k →
      ∃ j : ℕ, k = 2 * j ∧ I = 𝔓 ^ j := by
    intro I hI
    have hmem : ((p ^ k : ℕ) : 𝓞 K) ∈ I := by
      rw [← hI]
      exact Ideal.absNorm_mem I
    have hdvd : I ∣ 𝔓 ^ k := by
      rw [Ideal.dvd_iff_le, ← hfact, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      simpa [Nat.cast_pow] using hmem
    obtain ⟨j, _, hassoc⟩ := (dvd_prime_pow hP_prime k).mp hdvd
    have hIeq : I = 𝔓 ^ j := ideal_eq_of_associated hassoc
    have hnorm_eq : p ^ k = p ^ (2 * j) := by
      calc p ^ k = Ideal.absNorm I := hI.symm
        _ = Ideal.absNorm (𝔓 ^ j) := by rw [hIeq]
        _ = (Ideal.absNorm 𝔓) ^ j := map_pow Ideal.absNorm 𝔓 j
        _ = (p ^ 2) ^ j := by rw [hnorm]
        _ = p ^ (2 * j) := by rw [← pow_mul]
    exact ⟨j, Nat.pow_right_injective hp.two_le hnorm_eq, hIeq⟩
  by_cases heven : Even k
  · rw [if_pos heven]
    obtain ⟨m, rfl⟩ := heven
    have hnorm_m : Ideal.absNorm (𝔓 ^ m) = p ^ (m + m) := by
      rw [map_pow, hnorm, ← pow_mul, two_mul]
    let f1 : Fin 1 → {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ (m + m)} :=
      fun _ => ⟨𝔓 ^ m, hnorm_m⟩
    have hf1_bij : Function.Bijective f1 := by
      refine ⟨fun i j _ => Fin.ext (by omega), ?_⟩
      rintro ⟨I, hI⟩
      obtain ⟨j, hj, hIeq⟩ := hI_form I hI
      have hjm : j = m := by omega
      subst hjm
      exact ⟨0, Subtype.ext hIeq.symm⟩
    let e1 : Fin 1 ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ (m + m)} :=
      Equiv.ofBijective f1 hf1_bij
    rw [Nat.card_congr e1.symm, Nat.card_fin]
    norm_num
  · rw [if_neg heven]
    have hno : ∀ x : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k}, False := by
      rintro ⟨I, hI⟩
      obtain ⟨j, hj, _⟩ := hI_form I hI
      exact heven ⟨j, by omega⟩
    let e0 : Fin 0 ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
      ⟨Fin.elim0, fun x => False.elim (hno x), fun i => Fin.elim0 i, fun x => False.elim (hno x)⟩
    rw [Nat.card_congr e0.symm, Nat.card_fin]
    norm_num
