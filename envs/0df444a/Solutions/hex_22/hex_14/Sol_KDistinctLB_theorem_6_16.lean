-- Prove2me | solution 1 for KDistinctLB.theorem_6_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:42:07.652617+00:00
-- url     : https://prove2.me/submissions/b8cd29ad-f4b6-4a23-977e-738752518450

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_23.hex_e3.Thm_KDistinctLB_proposition_4_4
import Theorems.hex_62.hex_1b.Thm_KDistinctLB_section_6_6_success_bound

open Classical

universe u v w

open KDistinctLB

namespace KD616

/-- The exponent identity `(3·2^{k-2} - 1)/(2^k - 1) = 3/4 - 1/(4(2^k - 1))`. -/
lemma exponent_eq (k : ℕ) (hk : 2 ≤ k) :
    (3 * (2 : ℝ) ^ (k - 2) - 1) / ((2 : ℝ) ^ k - 1) =
      (3 : ℝ) / 4 - 1 / (4 * ((2 : ℝ) ^ k - 1)) := by
  have h2k : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    norm_num
    ring
  have hs : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num)
  rw [h2k]
  generalize (2 : ℝ) ^ (k - 2) = s at hs ⊢
  have hne : (4 * s - 1) ≠ 0 := by linarith
  have hne4 : (4 * (4 * s - 1)) ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, div_add_div _ _ hne hne4,
    div_eq_div_iff (mul_ne_zero hne hne4) (by norm_num)]
  ring

/-- From `(T^a / n^b)^{1/m} ≥ e` deduce `T ≥ e^{m/a} n^{b/a}`. -/
lemma root_bound (T n e a b m : ℝ) (hT : 0 ≤ T) (hn : 0 < n) (he : 0 < e) (ha : 0 < a)
    (hm : 0 < m) (h : e ≤ (T ^ a / n ^ b) ^ (1 / m)) :
    e ^ (m / a) * n ^ (b / a) ≤ T := by
  have hX : 0 ≤ T ^ a / n ^ b := div_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg hn.le _)
  have h1 : e ^ m ≤ T ^ a / n ^ b := by
    have := Real.rpow_le_rpow he.le h hm.le
    rwa [← Real.rpow_mul hX, one_div, inv_mul_cancel₀ hm.ne', Real.rpow_one] at this
  have hnb : 0 < n ^ b := Real.rpow_pos_of_pos hn _
  have h2 : e ^ m * n ^ b ≤ T ^ a := by
    rw [le_div_iff₀ hnb] at h1
    exact h1
  have h3 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg he.le _) hnb.le) h2
    (by positivity : (0 : ℝ) ≤ 1 / a)
  rw [← Real.rpow_mul hT, mul_one_div_cancel ha.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg he.le _) hnb.le, ← Real.rpow_mul he.le,
    ← Real.rpow_mul hn.le] at h3
  calc e ^ (m / a) * n ^ (b / a) = e ^ (m * (1 / a)) * n ^ (b * (1 / a)) := by
        rw [mul_one_div, mul_one_div]
    _ ≤ T := h3

end KD616

open KD616 in
/-- **Theorem 6.16** (k-Distinctness Lower Bound; arXiv:2604.05133v2, p. 45). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ (c₀ cq ε : ℝ), 0 < c₀ → 0 < cq → 0 < ε → ε ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ μk : Setoid (Fin n), IsKDistinctPart k μk →
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → c₀ * n ≤ numBlocksOfSize μk ℓ) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n k)) (T : ℕ),
        ε ≤ (kEqOrbitStrict (q := q) k μk).successProb A T →
          c * (n : ℝ) ^ ((3 : ℝ) / 4 - 1 / (4 * ((2 : ℝ) ^ k - 1))) ≤ T := by
  intro k hk c₀ cq ε hc₀ hcq hε hε1
  obtain ⟨C4, hC4, h44⟩ := proposition_4_4.{0, 0, u} cq hcq
  obtain ⟨C6, hC6, h66⟩ := section_6_6_success_bound.{u} k hk c₀ hc₀
  set D : ℝ := (1 + C4 / cq) * C6 with hD
  have hDpos : 0 < D := by positivity
  set m : ℝ := (2 : ℝ) ^ (k - 2) with hm
  set a : ℝ := (2 : ℝ) ^ k - 1 with ha
  set b : ℝ := 3 * (2 : ℝ) ^ (k - 2) - 1 with hb
  have hmpos : 0 < m := by positivity
  have hapos : 0 < a := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  refine ⟨(ε / (2 * D)) ^ (m / a), by positivity, ⌈2 * D / ε⌉₊ + 1, ?_⟩
  intro n hn q _ hq μk hμk hblocks W _ _ A T hsucc
  have hnR : (2 * D / ε : ℝ) < n := by
    have h1 := Nat.le_ceil (2 * D / ε)
    have h2 : ((⌈2 * D / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hnR
  -- the highlighted partition `(μ_k, B)` with `B` its `k`-block
  obtain ⟨b₀, hb₀, hb₀'⟩ := hμk
  have hbase : IsKDistBase k c₀ (μk, blockSet μk b₀) := by
    refine ⟨⟨b₀, rfl⟩, hb₀, fun b hb => hb₀' b (fun h => hb (h ▸ rfl)), hblocks⟩
  have hrel := h66 n q (μk, blockSet μk b₀) hbase W A T
  -- strict versus relaxed (Proposition 4.4)
  have hne1 : (orbit μk).Nonempty := ⟨μk, by
    simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨1, by
      unfold permPart
      ext x y
      simp only [Setoid.comap_rel]
      rfl⟩⟩
  have hcard : (0 : ℝ) < (orbit μk).card := by exact_mod_cast hne1.card_pos
  have hsum1 : ∑ _μ : orbit μk, 1 / ((orbit μk).card : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  have h44' := h44 n q hq (orbit μk) (KSub n k) W (fun μ => id μ.1)
    (fun _ => 1 / ((orbit μk).card : ℝ)) (fun _ => by positivity) hsum1
    (fun μ ρ => kEqCorrect k μ.1 ρ) A T
  change (kEqOrbitStrict (q := q) k μk).successProb A T ≤
    (1 + C4 * (n : ℝ) ^ 2 / q) * (kEqOrbit (q := q) k μk).successProb A T at h44'
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hfac : 1 + C4 * (n : ℝ) ^ 2 / q ≤ 1 + C4 / cq := by
    have : (n : ℝ) ^ 2 / q ≤ 1 / cq := by
      rw [div_le_div_iff₀ hqR hcq]
      linarith
    have h2 : C4 * (n : ℝ) ^ 2 / q = C4 * ((n : ℝ) ^ 2 / q) := by ring
    have h3 : C4 / cq = C4 * (1 / cq) := by ring
    rw [h2, h3]
    have := mul_le_mul_of_nonneg_left this hC4.le
    linarith
  have hrelax_nonneg : 0 ≤ (kEqOrbit (q := q) k μk).successProb A T := by
    unfold HiddenProblem.successProb
    refine Finset.sum_nonneg (fun j _ => mul_nonneg ?_ ?_)
    · show (0 : ℝ) ≤ 1 / ((orbit μk).card : ℝ) / (q : ℝ) ^ numBlocks j.1.1
      positivity
    · exact Finset.sum_nonneg (fun ρ _ => by split_ifs <;> positivity)
  set Y : ℝ := ((T : ℝ) ^ a / (n : ℝ) ^ b) ^ (1 / m) with hY
  have hrel' : (kEqOrbit (q := q) k μk).successProb A T ≤ C6 * (1 / (n : ℝ) + Y) := hrel
  have hmain : ε ≤ D * (1 / (n : ℝ)) + D * Y := by
    calc ε ≤ (kEqOrbitStrict (q := q) k μk).successProb A T := hsucc
      _ ≤ (1 + C4 * (n : ℝ) ^ 2 / q) * (kEqOrbit (q := q) k μk).successProb A T := h44'
      _ ≤ (1 + C4 / cq) * (kEqOrbit (q := q) k μk).successProb A T :=
          mul_le_mul_of_nonneg_right hfac hrelax_nonneg
      _ ≤ (1 + C4 / cq) * (C6 * (1 / (n : ℝ) + Y)) :=
          mul_le_mul_of_nonneg_left hrel' (by positivity)
      _ = D * (1 / (n : ℝ)) + D * Y := by rw [hD]; ring
  have hsmall : D * (1 / (n : ℝ)) < ε / 2 := by
    rw [mul_one_div, div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hε] at hnR
    linarith
  have hY1 : ε / (2 * D) ≤ Y := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hroot := root_bound (T : ℝ) (n : ℝ) (ε / (2 * D)) a b m (Nat.cast_nonneg _) hnpos
    (by positivity) hapos hmpos hY1
  have hexp : b / a = (3 : ℝ) / 4 - 1 / (4 * ((2 : ℝ) ^ k - 1)) := exponent_eq k hk
  rw [hexp] at hroot
  exact hroot
