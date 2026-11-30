-- Prove2me | Definitions.hex_28.hex_f5.Def_KCF_Two_H
-- name    : KCF_Two_H
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:47:59.19296+00:00
-- url     : https://prove2.me/theorems/28f52491-21cc-4156-8662-bd1057291787
-- title:
--   2-list-coloring is decided in deterministic polynomial time
-- statement:
--   List coloring restricted to instances in which every list has at most two colours is decided deterministically, without error, in time polynomial in the input bit size:
--
--   $$\mathrm{DetPolyDecides}(\mathrm{encList},\ \mathrm{MaxListLE}\,2,\ \mathrm{ListColorable}).$$
--
--   The running time is at most $5000(\sigma+1)^4$ plus linear terms, where $\sigma$ is the bit size of the input. This is the base case $k\le 2$ of Theorem 5.2, usually obtained via 2-SAT; here it is proved directly by the try-a-colour-and-propagate algorithm.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_b0.hex_89.Def_KCF_Two_G

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

theorem TC_le : TC I ≤ 5000 * (σx I + 1) ^ 4 := by
  have hL := LL_le_σ I
  have hn := n_le_LL I
  obtain ⟨s, hs⟩ : ∃ s, s = σx I + 1 := ⟨_, rfl⟩
  rw [← hs]
  have hLs : LL I ≤ s := by omega
  have hns : I.n ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have eA : forCost (LL I) 1 100 ≤ 118 * s := by
    rw [forCost1]; have := Nat.mul_le_mul_right 110 hLs; omega
  have eUB : UBc I ≤ 158 * s := by unfold UBc; omega
  have e60 : forCost (LL I) 1 60 ≤ 78 * s := by
    rw [forCost1]; have := Nat.mul_le_mul_right 70 hLs; omega
  have eFU : forCost I.n 1 (UBc I) ≤ 168 * (s * s) + 8 := by
    rw [forCost1]
    have := Nat.mul_le_mul hns (show UBc I + 10 ≤ 168 * s by omega)
    have e : s * (168 * s) = 168 * (s * s) := by ring
    omega
  have hss : s ≤ s * s := Nat.le_mul_of_pos_left s (by omega)
  have hsss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
  have hssss : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ (by omega)
  have eST : STc I ≤ 270 * (s * s) := by unfold STc; omega
  have eSC : SCc I ≤ 128 * s := by
    unfold SCc; rw [forCost1]; have := Nat.mul_le_mul_right 110 hns; omega
  have eP1 : P1c I ≤ 600 * (s * s * s) := by
    unfold P1c
    have := Nat.mul_le_mul hns (show STc I + SCc I + 4 ≤ 402 * (s * s) by omega)
    have e : s * (402 * (s * s)) = 402 * (s * s * s) := by ring
    omega
  have eCK : CKc I ≤ 128 * s := by
    unfold CKc; rw [forCost1]; have := Nat.mul_le_mul_right 110 hns; omega
  have eFM : forCost (MM I) 5 12 ≤ 78 * s + 12 := by
    unfold forCost MM
    have := Nat.mul_le_mul_right 26 (show I.n + I.n + LL I ≤ 3 * s by omega)
    omega
  have eRN : RNc I ≤ 2000 * (s * s * s) := by unfold RNc; omega
  have e0 : phase0pre.cost + forCost I.n 1 initBody.cost ≤ 100 * s := by
    rw [forCost1, show phase0pre.cost = 23 by decide, show initBody.cost = 27 by decide]
    have := Nat.mul_le_mul_right 37 hns; omega
  have eL : (I.n + 1) * (RNc I + (1 + 1) + 2) ≤ 2004 * (s * s * s * s) := by
    have := Nat.mul_le_mul (show I.n + 1 ≤ s by omega) (show RNc I + (1 + 1) + 2 ≤ 2004 * (s * s * s) by omega)
    have e : s * (2004 * (s * s * s)) = 2004 * (s * s * s * s) := by ring
    omega
  have e4 : s ^ 4 = s * s * s * s := by ring
  unfold TC; rw [e4]; omega

theorem two_detPoly : DetPolyDecides encList (MaxListLE 2) ListColorable := by
  have hBgW : ∀ I : ListInstance, Bg I < 2 ^ ((bitSize (encList I) + 8) * 2 ^ 55 + 1) := by
    intro I; unfold Bg σx
    apply Nat.pow_lt_pow_right (by norm_num)
    have : 1 ≤ 2 ^ 55 := Nat.one_le_two_pow
    nlinarith
  refine detPoly_of_SHT encList (MaxListLE 2) _ TWO (fun I => [if ListColorable I then 1 else 0])
    (fun I => (bitSize (encList I) + 8) * 2 ^ 55 + 1) TC
    (Polynomial.C 6000 * (Polynomial.X + 1) ^ 4)
    (Polynomial.C (2 ^ 55) * Polynomial.X + Polynomial.C (8 * 2 ^ 55 + 1))
    (fun I _ => ?_) (fun I h2 => TWO_ht I _ (hBgW I) h2) (fun I _ => ?_) (fun I _ => ?_)
    (fun I _ => ?_) (fun I _ => ?_)
  · exact one_le_LL I
  · have h := growL_le_pow proPre (2 ^ (bitSize (encList I) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring_nf; omega
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 := TC_le I
    have h3 := LL_le_σ I
    have hpro : proCost (encList I).length ≤ 7 * LL I + 60 := by unfold proCost LL; omega
    have hem : emCost [if ListColorable I then (1 : ℤ) else 0].length ≤ 100 := by
      simp only [List.length_singleton]; unfold emCost; omega
    have hs : (σx I + 1) ≤ (σx I + 1) ^ 4 := by
      calc σx I + 1 = (σx I + 1) ^ 1 := (pow_one _).symm
        _ ≤ (σx I + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    unfold σx at h1 h3 hs
    omega
  · show [if ListColorable I then (1 : ℤ) else 0] = if ListColorable I then [1] else [0]
    split_ifs <;> rfl

end KColoringFaster.ListBootstrap.Norm


