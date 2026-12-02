-- Prove2me | solution 1 for DynSetCover.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:09:28.301709+00:00
-- url     : https://prove2.me/submissions/4a5d6fdf-180d-497f-a08d-021072f5e817

import Mathlib
import Definitions.hex_ac.hex_1f.Def_DynSetCover_Rounding

section
namespace DynSetCover.Dev.L410

open DynSetCover

theorem c_pos (inst : Instance) (s : Fin inst.m) : 0 < inst.c s := by
  unfold Instance.c; positivity

/-- geometric tail -/
theorem geom_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) (Ks : Finset ℕ) :
    ∑ k ∈ Ks, min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) ≤ 2 * (1 + Real.log Δ) := by
  set K := Nat.log 2 Δ with hK
  have h1 : 2 ^ K ≤ Δ := Nat.pow_log_le_self 2 (by omega)
  have h2 : Δ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) Δ
  have h1r : (2 : ℝ) ^ K ≤ Δ := by exact_mod_cast h1
  have h2r : (Δ : ℝ) < 2 ^ (K + 1) := by exact_mod_cast h2
  -- split
  have hsplit : ∑ k ∈ Ks, min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) =
      ∑ k ∈ Ks.filter (· ≤ K), min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) +
      ∑ k ∈ Ks.filter (fun k => ¬ k ≤ K), min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hA : ∑ k ∈ Ks.filter (· ≤ K), min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) ≤ (K : ℝ) + 1 := by
    refine le_trans (Finset.sum_le_sum (fun k _ => min_le_left _ _)) ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Ks.filter (· ≤ K)).card ≤ K + 1 := by
      calc _ ≤ (Finset.range (K + 1)).card := by
            apply Finset.card_le_card
            intro k hk; simp at hk ⊢; omega
        _ = K + 1 := Finset.card_range _
    exact_mod_cast this
  have hB : ∑ k ∈ Ks.filter (fun k => ¬ k ≤ K), min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) ≤
      (Δ : ℝ) / 2 ^ K := by
    set M := Ks.sup id + 1
    calc _ ≤ ∑ k ∈ Ks.filter (fun k => ¬ k ≤ K), (Δ : ℝ) * (1 / 2) ^ k :=
          Finset.sum_le_sum (fun k _ => min_le_right _ _)
      _ ≤ ∑ k ∈ Finset.Ico (K + 1) M, (Δ : ℝ) * (1 / 2) ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_filter] at hk
            have : k ≤ Ks.sup id := Finset.le_sup (f := id) hk.1
            simp only [Finset.mem_Ico]; omega
          · intros; positivity
      _ = (Δ : ℝ) * ∑ k ∈ Finset.Ico (K + 1) M, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ (Δ : ℝ) * ((1 / 2) ^ (K + 1) / (1 - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = (Δ : ℝ) / 2 ^ K := by
          rw [pow_succ]; field_simp
          rw [← mul_pow]; norm_num
  rw [hsplit]
  -- numeric part
  set t : ℝ := (Δ : ℝ) / 2 ^ K with ht
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ h2K]; linarith
  have ht2 : t < 2 := by rw [ht, div_lt_iff₀ h2K]; rw [pow_succ] at h2r; linarith
  have hlog : Real.log Δ = K * Real.log 2 + Real.log t := by
    have : (Δ : ℝ) = 2 ^ K * t := by rw [ht]; field_simp
    rw [this, Real.log_mul h2K.ne' (by linarith), Real.log_pow]
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlt : 1 - 1 / t ≤ Real.log t := by
    have := Real.one_sub_inv_le_log_of_pos (x := t) (by linarith)
    simpa [one_div] using this
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have key : (K : ℝ) + 1 + t ≤ 2 * (1 + Real.log Δ) := by
    rw [hlog]
    have h3 : 0 ≤ t - 1 := by linarith
    have h4 : (K : ℝ) * (1 / 2) ≤ K * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hK0
    have h5 : 2 + 2 * (1 - 1 / t) - 1 - t ≥ 0 := by
      have : 2 + 2 * (1 - 1 / t) - 1 - t = (t - 1) * (2 - t) / t := by field_simp; ring
      rw [this]; apply div_nonneg (mul_nonneg h3 (by linarith)) (by linarith)
    nlinarith
  linarith


/-- the count of elements of A^{≥j} in a set -/
noncomputable def nS (inst : Instance) (A : Finset (Fin inst.u)) (S : Fin inst.m) (j : ℤ) : ℝ :=
  ((inst.S S ∩ inst.above A j).card : ℝ)

theorem g_le (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) (T : Finset (Fin inst.m)) :
    inst.g j A ≤ (2 : ℝ) ^ (-j) * (∑ s ∈ T, inst.c s) +
      ((inst.above A j \ T.biUnion inst.S).card : ℝ) := by
  unfold Instance.g
  exact Finset.inf'_le _ (Finset.mem_univ T)

theorem g_le_sum (inst : Instance) (A : Finset (Fin inst.u)) (j : ℤ) (T : Finset (Fin inst.m))
    (hcov : inst.Covers T A) :
    inst.g j A ≤ ∑ S ∈ T, min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) := by
  classical
  set T' := T.filter (fun S => (2 : ℝ) ^ (-j) * inst.c S ≤ nS inst A S j) with hT'
  have h := g_le inst j A T'
  have hsub : inst.above A j \ T'.biUnion inst.S ⊆
      (T \ T').biUnion (fun S => inst.S S ∩ inst.above A j) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have heA : e ∈ A := (Finset.mem_filter.1 he.1).1
    obtain ⟨S, hS, heS⟩ := hcov e heA
    rw [Finset.mem_biUnion]
    refine ⟨S, ?_, Finset.mem_inter.2 ⟨heS, he.1⟩⟩
    rw [Finset.mem_sdiff]
    refine ⟨hS, fun hS' => he.2 (Finset.mem_biUnion.2 ⟨S, hS', heS⟩)⟩
  have hcard : ((inst.above A j \ T'.biUnion inst.S).card : ℝ) ≤ ∑ S ∈ T \ T', nS inst A S j := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    unfold nS
    push_cast
    exact_mod_cast this
  have hsum : ∑ S ∈ T, min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) =
      ∑ S ∈ T', min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) +
      ∑ S ∈ T \ T', min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun S => (2 : ℝ) ^ (-j) * inst.c S ≤ nS inst A S j) T)]; ring
  have h1 : ∑ S ∈ T', min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) =
      (2 : ℝ) ^ (-j) * ∑ S ∈ T', inst.c S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    exact min_eq_left (Finset.mem_filter.1 hS).2
  have h2 : ∑ S ∈ T \ T', nS inst A S j ≤
      ∑ S ∈ T \ T', min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) := by
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro S hS
    have : ¬ ((2 : ℝ) ^ (-j) * inst.c S ≤ nS inst A S j) := by
      intro hh
      exact (Finset.mem_sdiff.1 hS).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hS).1, hh⟩)
    exact (min_eq_right (not_le.1 this).le).symm
  linarith


theorem nS_le (inst : Instance) (A : Finset (Fin inst.u)) (S : Fin inst.m) (j : ℤ) :
    nS inst A S j ≤ (inst.maxLoad A : ℝ) := by
  unfold nS
  have : (inst.S S ∩ inst.above A j).card ≤ inst.maxLoad A := by
    calc _ ≤ (inst.S S ∩ A).card := by
          apply Finset.card_le_card
          intro e he
          simp only [Instance.above, Finset.mem_inter, Finset.mem_filter] at he ⊢
          exact ⟨he.1, he.2.1⟩
      _ ≤ inst.maxLoad A := Finset.le_sup (f := fun s => (inst.S s ∩ A).card) (Finset.mem_univ S)
  exact_mod_cast this

theorem nS_zero (inst : Instance) (A : Finset (Fin inst.u)) (S : Fin inst.m) (j : ℤ)
    (hj : inst.H S < j) : nS inst A S j = 0 := by
  unfold nS
  have : inst.S S ∩ inst.above A j = ∅ := by
    ext e
    simp only [Finset.mem_inter, Instance.above, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨he, -, hb⟩
    have : inst.base e ≤ inst.H S := by
      unfold Instance.base
      apply Finset.min'_le
      exact Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    omega
  rw [this]; simp

theorem term_bound (inst : Instance) (A : Finset (Fin inst.u)) (S : Fin inst.m) (Δ : ℕ)
    (hΔ : (inst.maxLoad A : ℝ) ≤ Δ) (j : ℤ) (hj : j ≤ inst.H S) :
    (2 : ℝ) ^ (j - 1) * min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) ≤
      inst.c S / 2 * min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ (inst.H S - j).toNat) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = inst.H S - k := ⟨(inst.H S - j).toNat, by omega⟩
  have hkk : (inst.H S - j).toNat = k := by omega
  rw [hkk]
  have hc : inst.c S = 2 ^ (inst.H S) := rfl
  have e1 : (2 : ℝ) ^ (j - 1) = inst.c S / 2 * (1 / 2) ^ k := by
    rw [hk, hc]
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    simp [div_eq_mul_inv, inv_pow]
    field_simp
  have e2 : (2 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (-j) * inst.c S) = inst.c S / 2 := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]
    have : j - 1 + -j = -1 := by ring
    rw [this]; simp; ring
  have hp : 0 < (2 : ℝ) ^ (j - 1) := by positivity
  rw [mul_min_of_nonneg _ _ hp.le, mul_min_of_nonneg _ _ (by have := c_pos inst S; positivity)]
  apply min_le_min
  · rw [e2]; simp
  · rw [e1]
    have := nS_le inst A S j
    calc (inst.c S / 2 * (1 / 2) ^ k) * nS inst A S j ≤ (inst.c S / 2 * (1 / 2) ^ k) * Δ :=
          mul_le_mul_of_nonneg_left (this.trans hΔ) (by have := c_pos inst S; positivity)
      _ = _ := by ring

theorem per_set (inst : Instance) (A : Finset (Fin inst.u)) (S : Fin inst.m) (Δ : ℕ)
    (hΔ1 : 1 ≤ Δ) (hΔ : (inst.maxLoad A : ℝ) ≤ Δ) (J : Finset ℤ) :
    ∑ j ∈ J, (2 : ℝ) ^ (j - 1) * min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) ≤
      inst.c S * (1 + Real.log Δ) := by
  classical
  set H := inst.H S
  have hcpos := c_pos inst S
  rw [← Finset.sum_filter_add_sum_filter_not J (fun j => j ≤ H)]
  have hz : ∑ j ∈ J.filter (fun j => ¬ j ≤ H),
      (2 : ℝ) ^ (j - 1) * min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have : H < j := by have := (Finset.mem_filter.1 hj).2; omega
    rw [nS_zero inst A S j this]
    have : 0 ≤ (2 : ℝ) ^ (-j) * inst.c S := by positivity
    rw [min_eq_right this]; simp
  rw [hz, add_zero]
  calc _ ≤ ∑ j ∈ J.filter (fun j => j ≤ H),
        inst.c S / 2 * min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ (H - j).toNat) :=
        Finset.sum_le_sum (fun j hj => term_bound inst A S Δ hΔ j (Finset.mem_filter.1 hj).2)
    _ = inst.c S / 2 * ∑ k ∈ (J.filter (fun j => j ≤ H)).image (fun j => (H - j).toNat),
        min (1 : ℝ) ((Δ : ℝ) * (1 / 2) ^ k) := by
        rw [Finset.sum_image, Finset.mul_sum]
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        simp only at hab
        omega
    _ ≤ inst.c S / 2 * (2 * (1 + Real.log Δ)) :=
        mul_le_mul_of_nonneg_left (geom_bound Δ hΔ1 _) (by positivity)
    _ = _ := by ring

end DynSetCover.Dev.L410

namespace DynSetCover

open Dev.L410 in
theorem chk_lemma_4_10 (inst : Instance) (A : Finset (Fin inst.u)) (hA : A.Nonempty)
    (J : Finset ℤ) :
    ∑ j ∈ J, (2 : ℝ) ^ (j - 1) * inst.g j A ≤
      (1 + Real.log (inst.maxLoad A : ℝ)) * inst.OPT A := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_mem_eq_inf' (inst.coversOf_nonempty A)
    (fun T => ∑ s ∈ T, inst.c s)
  have hOPT : inst.OPT A = ∑ s ∈ T, inst.c s := hmin
  have hcov : inst.Covers T A := (Finset.mem_filter.1 hT).2
  have hΔ1 : 1 ≤ inst.maxLoad A := by
    obtain ⟨e, he⟩ := hA
    obtain ⟨s, -, hes⟩ := hcov e he
    calc 1 ≤ (inst.S s ∩ A).card := Finset.card_pos.2 ⟨e, Finset.mem_inter.2 ⟨hes, he⟩⟩
      _ ≤ _ := Finset.le_sup (f := fun s => (inst.S s ∩ A).card) (Finset.mem_univ s)
  calc ∑ j ∈ J, (2 : ℝ) ^ (j - 1) * inst.g j A
      ≤ ∑ j ∈ J, (2 : ℝ) ^ (j - 1) *
          ∑ S ∈ T, min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (g_le_sum inst A j T hcov)
          (by positivity))
    _ = ∑ S ∈ T, ∑ j ∈ J, (2 : ℝ) ^ (j - 1) *
          min ((2 : ℝ) ^ (-j) * inst.c S) (nS inst A S j) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ S ∈ T, inst.c S * (1 + Real.log (inst.maxLoad A : ℕ)) :=
        Finset.sum_le_sum (fun S _ => per_set inst A S (inst.maxLoad A) hΔ1 le_rfl J)
    _ = _ := by rw [hOPT, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_lemma_4_10 := @DynSetCover.chk_lemma_4_10
