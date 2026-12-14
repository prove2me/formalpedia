-- Prove2me | Definitions.hex_e4.hex_54.Def_DSubmissionMultiscaleChargedMask2
-- name    : DSubmissionMultiscaleChargedMask2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:40:42.373232+00:00
-- url     : https://prove2.me/theorems/e4547af4-c2ec-57ac-a0fc-fc14d978ca02
-- title:
--   D module Submission.Multiscale.ChargedMask
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib

set_option autoImplicit false

/-! # The weighted charged mask of the multiscale label cover

Positions carry nonnegative integer weights `r p` (the binary alphabet sizes).
From every complementary pair of position sets choose the lighter member,
breaking ties by a fixed position `p₀`. The rational mask

  `P D = 2^(1-L) ∑_{U chosen} (-1)^|U ∩ D|`

equals `[D = ∅]` on every even set `D`. Expanding each character into
equality indicators gives rank-one equality rectangles on position sets `J`
whose weight is at most half of the total weight.

The multiscale construction is from the balanced-cover research note in
Joseph Bebel's Fourier repository. -/

namespace Multiscale.ChargedMask
open Finset

variable {L : ℕ}

/-- Total weight of a set of positions. -/
def omega (r : Fin L → ℕ) (U : Finset (Fin L)) : ℕ := ∑ p ∈ U, r p

/-- The lighter member of each complementary pair, ties broken by `p₀`. -/
def Chosen (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) : Prop :=
  2 * omega r U < omega r univ ∨ (2 * omega r U = omega r univ ∧ p₀ ∈ U)

instance (r : Fin L → ℕ) (p₀ : Fin L) : DecidablePred (Chosen r p₀) := fun _ => by
  unfold Chosen; infer_instance

def chosen (r : Fin L → ℕ) (p₀ : Fin L) : Finset (Finset (Fin L)) :=
  (univ : Finset (Finset (Fin L))).filter (Chosen r p₀)

/-- The character of `U` at the set `D` of differing positions. -/
def chi (U D : Finset (Fin L)) : ℚ := (-1) ^ (U ∩ D).card

/-- The weighted charged mask. -/
def P (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U ∈ chosen r p₀, chi U D

theorem omega_compl (r : Fin L → ℕ) (U : Finset (Fin L)) :
    omega r U + omega r Uᶜ = omega r univ := by
  unfold omega
  rw [← sum_union disjoint_compl_right, union_compl]

/-- Exactly one member of a complementary pair is chosen. -/
theorem chosen_compl (r : Fin L → ℕ) (p₀ : Fin L) (U : Finset (Fin L)) :
    Chosen r p₀ Uᶜ ↔ ¬ Chosen r p₀ U := by
  have h := omega_compl r U
  unfold Chosen
  constructor
  · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · omega
    · omega
    · omega
    · simp only [mem_compl] at h2; exact h2 h4
  · intro hn
    push Not at hn
    obtain ⟨h1, h2⟩ := hn
    by_cases hp : p₀ ∈ U
    · have : 2 * omega r U ≠ omega r univ := fun he => (h2 he) hp
      left; omega
    · rcases lt_or_eq_of_le (show omega r univ ≤ 2 * omega r U from h1) with hl | he
      · left; omega
      · right; refine ⟨by omega, by simpa using hp⟩

/-- The full character sum on the Boolean cube. -/
theorem chi_sum_univ (D : Finset (Fin L)) :
    ∑ U : Finset (Fin L), chi U D = if D = ∅ then (2 : ℚ) ^ L else 0 := by
  have hchi (U : Finset (Fin L)) : chi U D = ∏ p ∈ U, (if p ∈ D then (-1 : ℚ) else 1) := by
    unfold chi
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
  simp_rw [hchi]
  have hp := (prod_add (fun p => if p ∈ D then (-1 : ℚ) else 1) (fun _ => (1 : ℚ))
    (univ : Finset (Fin L))).symm
  simp only [prod_const_one, mul_one] at hp
  rw [← powerset_univ, hp]
  split_ifs with hD
  · subst hD; simp; norm_num
  · obtain ⟨p, hpD⟩ := nonempty_iff_ne_empty.mpr hD
    apply prod_eq_zero (mem_univ p)
    simp [hpD]

theorem chi_compl_even (U D : Finset (Fin L)) (hD : Even D.card) : chi Uᶜ D = chi U D := by
  unfold chi
  have hsplit : (Uᶜ ∩ D).card + (U ∩ D).card = D.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; by_cases hp : p ∈ U <;> simp [hp]
    · exact disjoint_left.mpr fun p h1 h2 => (mem_compl.mp (mem_inter.mp h1).1) (mem_inter.mp h2).1
  obtain ⟨k, hk⟩ := hD
  have hpar : (-1 : ℚ) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card = 1 := by
    rw [← pow_add, hsplit, hk, ← two_mul, pow_mul]; norm_num
  have hu : ((-1 : ℚ) ^ (U ∩ D).card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (Uᶜ ∩ D).card
      = (-1) ^ (Uᶜ ∩ D).card * ((-1) ^ (U ∩ D).card) ^ 2 := by rw [hu, mul_one]
    _ = ((-1) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card) * (-1) ^ (U ∩ D).card := by ring
    _ = _ := by rw [hpar, one_mul]

theorem chi_compl_odd (U D : Finset (Fin L)) (hD : Odd D.card) : chi Uᶜ D = -chi U D := by
  unfold chi
  have hsplit : (Uᶜ ∩ D).card + (U ∩ D).card = D.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; by_cases hp : p ∈ U <;> simp [hp]
    · exact disjoint_left.mpr fun p h1 h2 => (mem_compl.mp (mem_inter.mp h1).1) (mem_inter.mp h2).1
  have hpar : (-1 : ℚ) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card = -1 := by
    rw [← pow_add, hsplit]; exact hD.neg_one_pow
  have hu : ((-1 : ℚ) ^ (U ∩ D).card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (Uᶜ ∩ D).card
      = (-1) ^ (Uᶜ ∩ D).card * ((-1) ^ (U ∩ D).card) ^ 2 := by rw [hu, mul_one]
    _ = ((-1) ^ (Uᶜ ∩ D).card * (-1) ^ (U ∩ D).card) * (-1) ^ (U ∩ D).card := by ring
    _ = _ := by rw [hpar]; ring

/-- Summing over the chosen sets is half of the full sum on even sets. -/
theorem chosen_sum_even (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) (hD : Even D.card) :
    2 * ∑ U ∈ chosen r p₀, chi U D = ∑ U : Finset (Fin L), chi U D := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin L))) (Chosen r p₀)
    (fun U => chi U D)
  have hbij : ∑ U ∈ univ.filter (fun U => ¬ Chosen r p₀ U), chi U D =
      ∑ U ∈ chosen r p₀, chi U D := by
    apply sum_nbij' (fun U => Uᶜ) (fun U => Uᶜ)
    · intro U hU
      simp only [chosen, mem_filter, mem_univ, true_and] at hU ⊢
      exact (chosen_compl r p₀ U).mpr hU
    · intro U hU
      simp only [chosen, mem_filter, mem_univ, true_and] at hU ⊢
      rw [← compl_compl U] at hU
      exact (chosen_compl r p₀ Uᶜ).mp hU
    · intro U _; exact compl_compl U
    · intro U _; exact compl_compl U
    · intro U _; exact (chi_compl_even U D hD).symm
  rw [← hsplit, hbij, chosen, two_mul]

/-- On even differing sets the charged mask is the label identity. -/
theorem P_even (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) (hD : Even D.card) :
    P r p₀ D = if D = ∅ then 1 else 0 := by
  have hL : 0 < L := Fin.pos p₀
  have h2 := chosen_sum_even r p₀ D hD
  rw [chi_sum_univ] at h2
  unfold P
  have hpow : (2 : ℚ) ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  split_ifs at h2 ⊢ with hDe
  · have hs : ∑ U ∈ chosen r p₀, chi U D = 2 ^ (L - 1) := by
      rw [hpow] at h2; linarith
    rw [hs, ← mul_pow]; norm_num
  · have hs : ∑ U ∈ chosen r p₀, chi U D = 0 := by linarith
    rw [hs, mul_zero]

/-! ## Expansion into equality rectangles -/

/-- `χ_U` at the differing set of a pair, as a product of `2[equal]-1`. -/
theorem chi_expand (U D : Finset (Fin L)) :
    chi U D = ∑ J ∈ U.powerset,
      (2 : ℚ) ^ J.card * (-1) ^ (U.card - J.card) * (if Disjoint J D then 1 else 0) := by
  have hchi : chi U D = ∏ p ∈ U, ((if p ∈ D then 0 else 2) + (-1 : ℚ)) := by
    unfold chi
    rw [show (∏ p ∈ U, ((if p ∈ D then (0 : ℚ) else 2) + (-1 : ℚ))) =
        ∏ p ∈ U, (if p ∈ D then (-1 : ℚ) else 1) from
        prod_congr rfl fun p _ => by split_ifs <;> norm_num]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
  rw [hchi, prod_add]
  apply sum_congr rfl
  intro J hJ
  rw [mem_powerset] at hJ
  rw [prod_const, card_sdiff_of_subset hJ]
  by_cases hd : Disjoint J D
  · rw [if_pos hd, prod_congr rfl (fun p hp => if_neg (disjoint_left.mp hd hp)), prod_const]
    ring
  · rw [if_neg hd]
    obtain ⟨p, hpJ, hpD⟩ := not_disjoint_iff.mp hd
    rw [prod_eq_zero hpJ (by simp [hpD])]
    ring

/-- The coefficient of the equality monomial on `J`. -/
def coeff (r : Fin L → ℕ) (p₀ : Fin L) (J : Finset (Fin L)) : ℚ :=
  (2 : ℚ)⁻¹ ^ (L - 1) * ∑ U ∈ (chosen r p₀).filter (fun U => J ⊆ U),
    (2 : ℚ) ^ J.card * (-1) ^ (U.card - J.card)

/-- The charged mask is the weighted sum of equality indicators. -/
theorem P_expand (r : Fin L → ℕ) (p₀ : Fin L) (D : Finset (Fin L)) :
    P r p₀ D = ∑ J : Finset (Fin L), coeff r p₀ J * (if Disjoint J D then 1 else 0) := by
  unfold P coeff
  simp_rw [chi_expand, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun J => (chosen r p₀).filter (fun U => J ⊆ U))]
  · apply sum_congr rfl; intro J _; apply sum_congr rfl; intro U _; ring
  · intro U J
    simp [mem_powerset]

/-- Only light position sets carry a nonzero coefficient. -/
theorem coeff_support (r : Fin L → ℕ) (p₀ : Fin L) (J : Finset (Fin L))
    (h : coeff r p₀ J ≠ 0) : 2 * omega r J ≤ omega r univ := by
  unfold coeff at h
  obtain ⟨U, hU, _⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  simp only [chosen, mem_filter, mem_univ, true_and] at hU
  obtain ⟨hc, hJU⟩ := hU
  have hmono : omega r J ≤ omega r U := sum_le_sum_of_subset hJU
  rcases hc with hc | ⟨hc, _⟩ <;> omega

end Multiscale.ChargedMask


