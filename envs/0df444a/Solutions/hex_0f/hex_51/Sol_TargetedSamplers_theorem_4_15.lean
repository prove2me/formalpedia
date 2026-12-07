-- Prove2me | solution 1 for TargetedSamplers.theorem_4_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:37:32.442291+00:00
-- url     : https://prove2.me/submissions/fecab783-befa-4e12-8ca2-bf192f00eab6

import Mathlib
import Definitions.hex_f7.hex_f9.Def_TargetedSamplers_IsCondenser

set_option autoImplicit false

namespace TargetedSamplers.TS415Lib

open SamplingAC0

variable {α β : Type} [Fintype α] [Fintype β]

lemma sum_toReal (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma bind_toReal (P : PMF α) (K : α → PMF β) (b : β) :
    ((P.bind K) b).toReal = ∑ a, (P a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (P.apply_ne_top a) ((K a).apply_ne_top b))]
  simp [ENNReal.toReal_mul]

lemma iSup_pos (P : PMF β) : 0 < ⨆ x, (P x).toReal := by
  have hne : Nonempty β := by
    obtain ⟨a, _⟩ := P.support_nonempty
    exact ⟨a⟩
  by_contra h
  push Not at h
  have hb : BddAbove (Set.range fun x => (P x).toReal) := Set.finite_range _ |>.bddAbove
  have : ∀ x, (P x).toReal ≤ 0 := fun x => (le_ciSup hb x).trans h
  have hs := sum_toReal P
  have : ∑ x, (P x).toReal ≤ 0 := Finset.sum_nonpos (fun x _ => this x)
  linarith

lemma pt_le (P : PMF β) (k : ℝ) (h : k ≤ minEntropy P) (y : β) :
    (P y).toReal ≤ (2 : ℝ) ^ (-k) := by
  have hb : BddAbove (Set.range fun x => (P x).toReal) := Set.finite_range _ |>.bddAbove
  refine (le_ciSup hb y).trans ?_
  rw [← Real.logb_le_iff_le_rpow (by norm_num) (iSup_pos P)]
  unfold minEntropy at h; linarith

lemma map_sum [DecidableEq β] [Nonempty α] (f : α → β) (E : Finset β) :
    ∑ y ∈ E, (((PMF.uniformOfFintype α).map f) y).toReal =
      ((Finset.univ.filter (fun s => f s ∈ E)).card : ℝ) / Fintype.card α := by
  have h1 : ∀ y, (((PMF.uniformOfFintype α).map f) y).toReal =
      ∑ s, if y = f s then ((Fintype.card α : ℝ))⁻¹ else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    apply Finset.sum_congr rfl; intro s _
    split_ifs <;> simp [PMF.uniformOfFintype_apply]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp [div_eq_mul_inv]

end TargetedSamplers.TS415Lib

open TargetedSamplers in
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ Tb : ℕ, N₀ ≤ Tb → ∀ (Ta d : ℕ) (B : (Fin Tb → Bool) → Bool) (σ : Bool),
      ((Finset.univ.filter (fun y => B y = σ)).card : ℝ) ≤ (2 : ℝ) ^ ((1 - β) * Tb) →
      ∀ Con : (Fin Ta → Bool) → (Fin d → Bool) → (Fin Tb → Bool),
        IsCondenser ((Ta : ℝ) ^ (-α)) (1 - β / 2) (1 / 6) Con →
        ((Finset.univ.filter (fun z =>
            decide (2 * (Finset.univ.filter (fun s => B (Con z s) = true)).card > 2 ^ d) = σ)).card
          : ℝ) ≤ (2 : ℝ) ^ ((Ta : ℝ) ^ (1 - α)) := by
  refine ⟨⌈24 / β⌉₊, ?_⟩
  intro Tb hTb Ta d B σ hBσ Con hCon
  set S := Finset.univ.filter (fun z =>
      decide (2 * (Finset.univ.filter (fun s => B (Con z s) = true)).card > 2 ^ d) = σ) with hS
  set E := Finset.univ.filter (fun y => B y = σ) with hE
  by_contra hcon
  push Not at hcon
  have hpos : (0 : ℝ) < S.card := lt_trans (by positivity) hcon
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  set X := PMF.uniformOfFinset S hne with hX
  have hXr : ∀ z, (X z).toReal = if z ∈ S then ((S.card : ℝ))⁻¹ else 0 := by
    intro z; rw [hX, PMF.uniformOfFinset_apply]; split_ifs <;> simp
  -- min-entropy of X
  have hsup : (⨆ z, (X z).toReal) = ((S.card : ℝ))⁻¹ := by
    apply le_antisymm
    · apply ciSup_le; intro z; rw [hXr]; split_ifs
      · exact le_refl _
      · positivity
    · obtain ⟨z0, hz0⟩ := hne
      have hb : BddAbove (Set.range fun x => (X x).toReal) := Set.finite_range _ |>.bddAbove
      refine le_trans (le_of_eq ?_) (le_ciSup hb z0)
      rw [hXr, if_pos hz0]
  have hmin : SamplingAC0.minEntropy X = Real.logb 2 S.card := by
    unfold SamplingAC0.minEntropy; rw [hsup, Real.logb_inv]; ring
  have hsrc : IsSource Ta ((Ta : ℝ) ^ (-α) * Ta) X := by
    unfold IsSource HasMinEntropy; rw [hmin]
    rcases Nat.eq_zero_or_pos Ta with h0 | h0
    · subst h0; simp only [Nat.cast_zero, mul_zero]
      apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      exact this
    · have hTa : (Ta : ℝ) ≠ 0 := by positivity
      have : (Ta : ℝ) ^ (-α) * Ta = (Ta : ℝ) ^ (1 - α) := by
        rw [← Real.rpow_add_one hTa]; ring_nf
      rw [this]
      exact ((Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mpr hcon).le
  obtain ⟨Y, hY, hclose⟩ := hCon X hsrc
  set P := seededOutput Con X with hP
  -- Claim 1: P(E) ≥ 1/2
  have hc1 : (1 / 2 : ℝ) ≤ ∑ y ∈ E, (P y).toReal := by
    have hP' : ∀ y, (P y).toReal = ∑ z, (X z).toReal *
        (((PMF.uniformOfFintype (Fin d → Bool)).map (Con z)) y).toReal := by
      intro y; rw [hP]; unfold seededOutput; rw [TS415Lib.bind_toReal]
    simp_rw [hP']
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, TS415Lib.map_sum]
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = 2 ^ d := by simp
    have hmaj : ∀ z ∈ S, (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun s => Con z s ∈ E)).card : ℝ) / Fintype.card (Fin d → Bool) := by
      intro z hz
      rw [hcard, le_div_iff₀ (by positivity)]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hEz : (Finset.univ.filter (fun s => Con z s ∈ E)) =
          Finset.univ.filter (fun s => B (Con z s) = σ) := by
        ext s; simp [hE]
      rw [hEz]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → Bool)))
        (fun s => B (Con z s) = true)
      rw [Finset.card_univ] at htot
      have h2d : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
      rw [h2d] at htot
      cases σ with
      | true =>
        simp only [decide_eq_true_eq] at hz
        have : (2 : ℝ) * (Finset.univ.filter (fun s => B (Con z s) = true)).card > 2 ^ d := by
          exact_mod_cast hz
        linarith
      | false =>
        simp only [decide_eq_false_iff_not, not_lt] at hz
        have hf : (Finset.univ.filter (fun s => B (Con z s) = false)) =
            Finset.univ.filter (fun s => ¬ B (Con z s) = true) := by
          ext s; simp
        rw [hf]
        have h1 : ((Finset.univ.filter (fun s => B (Con z s) = true)).card : ℝ) +
            (Finset.univ.filter (fun s => ¬ B (Con z s) = true)).card = 2 ^ d := by
          exact_mod_cast htot
        have h2 : (2 : ℝ) * (Finset.univ.filter (fun s => B (Con z s) = true)).card ≤ 2 ^ d := by
          exact_mod_cast hz
        linarith
    calc (1 / 2 : ℝ) = ∑ z ∈ S, ((S.card : ℝ))⁻¹ * (1 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ ∑ z ∈ S, (X z).toReal *
          (((Finset.univ.filter (fun s => Con z s ∈ E)).card : ℝ) /
            Fintype.card (Fin d → Bool)) := by
          apply Finset.sum_le_sum; intro z hz
          rw [hXr, if_pos hz]
          exact mul_le_mul_of_nonneg_left (hmaj z hz) (by positivity)
      _ ≤ ∑ z, (X z).toReal *
          (((Finset.univ.filter (fun s => Con z s ∈ E)).card : ℝ) /
            Fintype.card (Fin d → Bool)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro z _ _; positivity
  -- Claim 2: Y(E) ≤ 2^{-β Tb / 2}
  have hc2 : ∑ y ∈ E, (Y y).toReal ≤ (2 : ℝ) ^ (-(β / 2 * Tb)) := by
    calc ∑ y ∈ E, (Y y).toReal ≤ ∑ y ∈ E, (2 : ℝ) ^ (-((1 - β / 2) * Tb)) :=
          Finset.sum_le_sum (fun y _ => TS415Lib.pt_le Y _ hY y)
      _ = E.card * (2 : ℝ) ^ (-((1 - β / 2) * Tb)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((1 - β) * Tb) * (2 : ℝ) ^ (-((1 - β / 2) * Tb)) :=
          mul_le_mul_of_nonneg_right hBσ (by positivity)
      _ = (2 : ℝ) ^ (-(β / 2 * Tb)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
  -- Claim 3: P(E) - Y(E) ≤ 2 tv ≤ 1/3
  have hc3 : ∑ y ∈ E, (P y).toReal - ∑ y ∈ E, (Y y).toReal ≤ 1 / 3 := by
    unfold IsClose SamplingAC0.tvDist at hclose
    rw [← Finset.sum_sub_distrib]
    calc ∑ y ∈ E, ((P y).toReal - (Y y).toReal) ≤ ∑ y ∈ E, |(P y).toReal - (Y y).toReal| :=
          Finset.sum_le_sum (fun y _ => le_abs_self _)
      _ ≤ ∑ y, |(P y).toReal - (Y y).toReal| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ 1 / 3 := by linarith
  -- Tb large: 2^{-β Tb/2} < 1/6
  have hc4 : (2 : ℝ) ^ (-(β / 2 * Tb)) < 1 / 6 := by
    have hT : (24 / β : ℝ) ≤ Tb := (Nat.le_ceil _).trans (by exact_mod_cast hTb)
    have ht : (12 : ℝ) ≤ β / 2 * Tb := by
      have := mul_le_mul_of_nonneg_left hT (le_of_lt (half_pos hβ))
      rw [show β / 2 * (24 / β) = 12 by field_simp; ring] at this
      linarith
    have hlog : Real.log 2 > 1 / 2 := by have := Real.log_two_gt_d9; linarith
    have hexp : (7 : ℝ) ≤ (2 : ℝ) ^ (β / 2 * Tb) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * (β / 2 * Tb))
      nlinarith
    rw [Real.rpow_neg (by norm_num)]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith
