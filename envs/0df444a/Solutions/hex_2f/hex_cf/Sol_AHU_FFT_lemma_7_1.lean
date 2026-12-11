-- Prove2me | solution 1 for AHU.FFT.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:53:23.900899+00:00
-- url     : https://prove2.me/submissions/298efce6-803a-462d-bf5f-2f52848fcef6

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT

namespace AHU.FFT

theorem lemma_7_1 {R : Type*} [CommRing R] (n : ℕ) (ω : R) (hω : IsPrincipalRoot ω n)
    (hn : IsUnit (n : R)) :
    IsUnit (dftMatrix ω n) ∧ (dftMatrix ω n)⁻¹ = invDftMatrix ω n := by
  obtain ⟨hωne, hωn, hsum⟩ := hω
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero] at hn
      obtain ⟨u, hu⟩ := hn
      have h01 : (0 : R) = 1 := by
        have hinv := u.inv_mul
        rw [hu, mul_zero] at hinv
        exact hinv
      have hω1 : ω = 1 := by
        calc ω = 1 * ω := (one_mul ω).symm
          _ = 0 * ω := by rw [← h01]
          _ = 0 := zero_mul ω
          _ = 1 := h01
      exact absurd hω1 hωne
    · exact h
  have e1 : ω * ω ^ (n - 1) = 1 := by
    have h := hωn
    rw [← Nat.sub_add_cancel hn1] at h
    rwa [pow_succ'] at h
  have hωu : IsUnit ω := IsUnit.of_mul_eq_one _ e1
  have hηω : Ring.inverse ω * ω = 1 := Ring.inverse_mul_cancel ω hωu
  have hηeq : Ring.inverse ω = ω ^ (n - 1) := by
    calc Ring.inverse ω = Ring.inverse ω * (ω * ω ^ (n - 1)) := by rw [e1, mul_one]
      _ = (Ring.inverse ω * ω) * ω ^ (n - 1) := by ring
      _ = ω ^ (n - 1) := by rw [hηω, one_mul]
  have hηpow : ∀ m : ℕ, (Ring.inverse ω) ^ m = ω ^ ((n - 1) * m) := by
    intro m
    rw [hηeq, ← pow_mul]
  have horth : ∀ i j : Fin n,
      Ring.inverse (n : R) * (∑ k : Fin n, ω ^ ((i : ℕ) * (k : ℕ)) * (Ring.inverse ω) ^ ((k : ℕ) * (j : ℕ)))
        = if i = j then 1 else 0 := by
    intro i j
    set p' : ℕ := (i : ℕ) + (n - 1) * (j : ℕ) with hp'
    set p : ℕ := p' % n with hp
    have hterm : ∀ k : Fin n, ω ^ ((i : ℕ) * (k : ℕ)) * (Ring.inverse ω) ^ ((k : ℕ) * (j : ℕ))
        = ω ^ ((k : ℕ) * p) := by
      intro k
      rw [hηpow, ← pow_add]
      have hexp : (i : ℕ) * (k : ℕ) + (n - 1) * ((k : ℕ) * (j : ℕ)) = (k : ℕ) * p' := by
        rw [hp']; ring
      rw [hexp]
      have hdecomp : (k : ℕ) * p' = (k : ℕ) * p + ((k : ℕ) * (p' / n)) * n := by
        rw [hp]
        conv_lhs => rw [← Nat.mod_add_div p' n]
        ring
      rw [hdecomp, pow_add]
      have hzero : ω ^ (((k : ℕ) * (p' / n)) * n) = 1 := by
        have hexp2 : ((k : ℕ) * (p' / n)) * n = n * ((k : ℕ) * (p' / n)) := by ring
        rw [hexp2, pow_mul, hωn, one_pow]
      rw [hzero, mul_one]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Fin.sum_univ_eq_sum_range (fun k => ω ^ (k * p)) n]
    by_cases hij : i = j
    · subst hij
      have hp0 : p = 0 := by
        have hkey : (i : ℕ) + (n - 1) * (i : ℕ) = n * (i : ℕ) := by
          calc (i : ℕ) + (n - 1) * (i : ℕ) = (1 + (n - 1)) * (i : ℕ) := by ring
            _ = n * (i : ℕ) := by rw [Nat.add_sub_cancel' hn1]
        rw [hp, hp', hkey, Nat.mul_mod_right]
      rw [if_pos rfl, hp0]
      simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact Ring.inverse_mul_cancel (n : R) hn
    · have hpne : p ≠ 0 := by
        intro hp0
        apply hij
        have hcast0 : (p' : ZMod n) = 0 := by
          have h1 : (p : ZMod n) = 0 := by rw [hp0]; simp
          rw [hp] at h1
          rwa [ZMod.natCast_mod] at h1
        have hnm1 : (((n - 1 : ℕ) : ZMod n)) = -1 := by
          have h : (((n - 1 : ℕ) : ZMod n)) + 1 = 0 := by
            have h2 : ((n - 1 : ℕ) : ZMod n) + (1 : ZMod n) = (((n - 1) + 1 : ℕ) : ZMod n) := by
              push_cast; ring
            rw [h2, Nat.sub_add_cancel hn1, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left h
        have hcast : (p' : ZMod n) = (i : ZMod n) - (j : ZMod n) := by
          rw [hp', Nat.cast_add, Nat.cast_mul, hnm1]
          simp [sub_eq_add_neg]
        rw [hcast] at hcast0
        have hijcast : ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) := by
          have hsub := sub_eq_zero.mp hcast0
          exact_mod_cast hsub
        have hmodeq : (i : ℕ) ≡ (j : ℕ) [MOD n] := (ZMod.natCast_eq_natCast_iff i j n).mp hijcast
        have hi : (i : ℕ) < n := i.isLt
        have hj : (j : ℕ) < n := j.isLt
        have hmod : (i : ℕ) % n = (j : ℕ) % n := hmodeq
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
        exact Fin.ext hmod
      rw [if_neg hij, hsum p (Nat.one_le_iff_ne_zero.mpr hpne) (Nat.mod_lt _ (by omega : 0 < n)), mul_zero]
  have hprod : invDftMatrix ω n * dftMatrix ω n = 1 := by
    ext i j
    simp only [invDftMatrix, dftMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum_eq : (∑ k : Fin n, Ring.inverse (n : R) * (Ring.inverse ω) ^ ((i : ℕ) * (k : ℕ)) *
          ω ^ ((k : ℕ) * (j : ℕ)))
        = Ring.inverse (n : R) * (∑ k : Fin n, ω ^ ((j : ℕ) * (k : ℕ)) *
          (Ring.inverse ω) ^ ((k : ℕ) * (i : ℕ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm (i : ℕ) (k : ℕ), mul_comm (k : ℕ) (j : ℕ)]
      ring
    rw [hsum_eq, horth j i]
    by_cases h : i = j <;> simp [h, eq_comm]
  refine ⟨?_, Matrix.inv_eq_left_inv hprod⟩
  exact IsUnit.of_mul_eq_one_right _ hprod

end AHU.FFT

theorem solution {R : Type*} [CommRing R] (n : ℕ) (ω : R) (hω : AHU.FFT.IsPrincipalRoot ω n)
    (hn : IsUnit (n : R)) :
    IsUnit (AHU.FFT.dftMatrix ω n) ∧ (AHU.FFT.dftMatrix ω n)⁻¹ = AHU.FFT.invDftMatrix ω n :=
  AHU.FFT.lemma_7_1 n ω hω hn

