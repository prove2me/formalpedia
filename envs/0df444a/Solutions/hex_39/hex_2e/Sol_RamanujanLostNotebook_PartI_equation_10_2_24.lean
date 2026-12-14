-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_24
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:18.825428+00:00
-- url     : https://prove2.me/submissions/5aaf6ae6-5b6d-4b32-ad15-adab3a98cf3a

import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_3d.hex_f4.Def_RamanujanLostNotebook_PartI_ch10_ch10Mu
import Definitions.hex_90.hex_3f.Def_RamanujanLostNotebook_PartI_ch10_ch10U
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_83.hex_d5.Def_RNotes_P2M_PartI_theorem_10_2_1_aux
import Definitions.hex_7b.hex_07.Def_RNotes_P2M_PartI_equation_10_2_24_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_24`

Title: Finite expansion for the second numerator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 247, eq. (10.2.24).
Follows from: the finite Bailey transformation at `a = q` (`ch10_bailey_b_upTo`) applied with
`beta n = 1/P n`, together with the second Rogers--Ramanujan pair
`∑_r (-1)^r q^(r(3r+1)/2)(1-q^(2r+1))/(P(n-r)P(n+r+1)) = 1/P n`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (N : ℕ)
    (hq : ∀ k : ℕ, 0 < k → k ≤ 2 * N + 1 → q ^ k ≠ 1) :
    ch10Mu q N =
      (∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j *
        q ^ (j * (5 * j + 3) / 2) * (1 - q ^ (2 * j + 1)) *
          ch10U q j N) / qPoch (q ^ (N + 1)) q (N + 1) := by
  have hH : ch10Hyp q (2*N+1) := ch10Hyp_of_powers q (2*N+1) hq
  have hPN : ch10P q N ≠ 0 := hH N (by omega)
  have hQ : qPoch (q^(N+1)) q (N+1) ≠ 0 := by
    rw [qPoch]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hklt : k < N+1 := Finset.mem_range.mp hk
    have hk' : q^(N+1+k) ≠ 1 := hq (N+1+k) (by omega) (by omega)
    have hterm : q^(N+1) * q^k = q^(N+1+k) := by
      rw [← pow_add, show (N+1)+k = N+1+k by omega]
    rw [hterm]
    exact sub_ne_zero.mpr (Ne.symm hk')
  -- Step 1: rewrite ch10Mu in terms of ch10P.
  have hMu : ch10Mu q N =
      ch10P q N * ∑ j ∈ Finset.range (N+1), q^(j^2+j) / ch10P q j := by
    simp only [ch10Mu, ch10P]
  -- Step 2: the second Rogers--Ramanujan pair at a=q.
  have hRR : ∀ n ≤ N, ∑ r ∈ Finset.range (n+1),
      (-1:ℂ)^r * q^(r*(3*r+1)/2) * (1-q^(2*r+1)) /
        (ch10P q (n-r) * ch10P q (n+r+1)) = 1 / ch10P q n := by
    intro n hn
    have hHn : ch10Hyp q (2*n+1) := ch10Hyp_mono (by omega) hH
    rw [← ch10_RR_pair_q q hHn]
    apply Finset.sum_congr rfl
    intro r hr
    have hexp : r*(3*r+1)/2 = r*(r+1) + r*(r-1)/2 := by
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rcases t with _ | u
        · simp
        · have hsub : ((u+1)+(u+1)) - 1 = 2*u+1 := by omega
          have h1 : ((u+1)+(u+1))*(3*((u+1)+(u+1))+1) = 2*((u+1)*(6*(u+1)+1)) := by ring
          have h2 : ((u+1)+(u+1))*(2*u+1) = 2*((u+1)*(2*u+1)) := by ring
          rw [hsub, h1, h2, Nat.mul_div_right _ (by norm_num : 0 < 2),
              Nat.mul_div_right _ (by norm_num : 0 < 2)]
          ring
      · have hsub : (2*t+1) - 1 = 2*t := by omega
        have h1 : (2*t+1)*(3*(2*t+1)+1) = 2*((2*t+1)*(3*t+2)) := by ring
        have h2 : (2*t+1)*(2*t) = 2*((2*t+1)*t) := by ring
        rw [hsub, h1, h2, Nat.mul_div_right _ (by norm_num : 0 < 2),
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
        ring
    simp only [ch10au_q]
    have hq : q^(r*(r+1)) * q^(r*(r-1)/2) = q^(r*(3*r+1)/2) := by
      rw [← pow_add, hexp]
    rw [← hq]
    ring
  -- Step 3: the pair condition for the a=q Bailey transform.
  have hpair : ∀ n ≤ N, 1 / ch10P q n =
      ∑ r ∈ Finset.range (n+1),
        ((-1:ℂ)^r * q^(r*(3*r+1)/2) * (1-q^(2*r+1))/(1-q)) /
          (ch10P q (n-r) * qPoch (q^2) q (n+r)) := by
    intro n hn
    rw [← hRR n hn]
    apply Finset.sum_congr rfl
    intro r hr
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hq1 : (1:ℂ) - q ≠ 0 := by
      have h := ch10_one_sub_ne q hH (k := 1) (by omega) (by omega)
      simpa using h
    have hPnr : ch10P q (n-r) ≠ 0 := hH (n-r) (by omega)
    have hPn1 : ch10P q (n+r+1) ≠ 0 := hH (n+r+1) (by omega)
    have hQ : qPoch (q^2) q (n+r) ≠ 0 := by
      intro hzero
      have h := ch10P_one_sub q (n+r)
      rw [hzero, mul_zero] at h
      exact hPn1 h.symm
    have hrel : (1 - q) * qPoch (q^2) q (n+r) = ch10P q (n+r+1) := ch10P_one_sub q (n+r)
    rw [div_div]
    field_simp [hq1, hPnr, hQ, hPn1]
    rw [mul_assoc, hrel]
  have hBailey := ch10_bailey_b_upTo q N
    (fun r => (-1:ℂ)^r * q^(r*(3*r+1)/2) * (1-q^(2*r+1))/(1-q))
    (fun n => 1 / ch10P q n) hH hpair
  -- Step 4: P (2N+1) = P N * qPoch (q^(N+1)) q (N+1).
  have hP2N1 : ch10P q (2*N+1) = ch10P q N * qPoch (q^(N+1)) q (N+1) := by
    have h := ch10_qPoch_add q q N (N+1)
    rw [show N + (N+1) = 2*N+1 by ring] at h
    rw [show q * q^N = q^(N+1) by rw [pow_succ']] at h
    exact h
  -- Step 5: exponent bookkeeping.
  have hexp : ∀ r : ℕ, r^2 + r + r*(3*r+1)/2 = r*(5*r+3)/2 := by
    intro r
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h3 : (t + t) * (3 * (t + t) + 1) = 2 * (t * (6 * t + 1)) := by ring
      have h5 : (t + t) * (5 * (t + t) + 3) = 2 * (t * (10 * t + 3)) := by ring
      rw [h3, Nat.mul_div_right _ (by norm_num : 0 < 2),
          h5, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      ring
    · have h3 : (2 * t + 1) * (3 * (2 * t + 1) + 1) = 2 * ((2 * t + 1) * (3 * t + 2)) := by ring
      have h5 : (2 * t + 1) * (5 * (2 * t + 1) + 3) = 2 * ((2 * t + 1) * (5 * t + 4)) := by ring
      rw [h3, Nat.mul_div_right _ (by norm_num : 0 < 2),
          h5, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      ring
  -- Step 6: assemble.
  have hmain : ch10P q N * ∑ j ∈ Finset.range (N+1), q^(j^2+j) / ch10P q j
      = (∑ j ∈ Finset.range (N+1), (-1:ℂ)^j * q^(j*(5*j+3)/2) *
          (1-q^(2*j+1)) * ch10U q j N) / qPoch (q^(N+1)) q (N+1) := by
    have hq1 : (1:ℂ) - q ≠ 0 := by
      have h := ch10_one_sub_ne q hH (k := 1) (by omega) (by omega)
      simpa using h
    have hS : (∑ j ∈ Finset.range (N+1), q^(j^2+j) / ch10P q j)
        = ∑ n ∈ Finset.range (N+1), q^(n^2+n) * (1 / ch10P q n) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [div_eq_mul_one_div]
    have hT : (∑ r ∈ Finset.range (N+1), q^(r^2+r) *
        ((-1:ℂ)^r * q^(r*(3*r+1)/2) * (1-q^(2*r+1))/(1-q)) * ch10U q r N)
        = (1/(1-q)) * ∑ r ∈ Finset.range (N+1), (-1:ℂ)^r * q^(r*(5*r+3)/2) *
            (1-q^(2*r+1)) * ch10U q r N := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hqexp : q^(r^2+r) * q^(r*(3*r+1)/2) = q^(r*(5*r+3)/2) := by
        rw [← pow_add, hexp r]
      calc
        q^(r^2+r) * ((-1:ℂ)^r * q^(r*(3*r+1)/2) * (1-q^(2*r+1))/(1-q)) * ch10U q r N
            = ((-1:ℂ)^r * (q^(r^2+r) * q^(r*(3*r+1)/2)) * (1-q^(2*r+1))/(1-q)) * ch10U q r N := by ring
        _ = ((-1:ℂ)^r * q^(r*(5*r+3)/2) * (1-q^(2*r+1))/(1-q)) * ch10U q r N := by rw [hqexp]
        _ = 1/(1-q) * ((-1:ℂ)^r * q^(r*(5*r+3)/2) * (1-q^(2*r+1)) * ch10U q r N) := by ring
    rw [hS, hBailey, hT, hP2N1]
    field_simp [hq1, hPN, hQ]
  rw [hMu]
  exact hmain

