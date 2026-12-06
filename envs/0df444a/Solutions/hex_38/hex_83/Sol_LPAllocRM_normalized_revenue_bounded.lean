-- Prove2me | solution 1 for LPAllocRM.normalized_revenue_bounded
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:05:16.655068+00:00
-- url     : https://prove2.me/submissions/caeddb41-4b4f-407a-bed9-92fae05bf3f0

import Mathlib
import Definitions.hex_5e.hex_fc.Def_LPAllocRM_IsLPOptimal
import Definitions.hex_3d.hex_ee.Def_LPAllocRM_IsScaledFamily
import Definitions.hex_49.hex_f0.Def_LPAllocRM_lpPolicy
import Definitions.hex_4a.hex_b4.Def_LPAllocRM_revenue
import Definitions.hex_97.hex_3c.Def_LPAllocRM_value
import Definitions.hex_f8.hex_49.Def_LPAllocRM_Admissible
open MeasureTheory Filter Topology Matrix

namespace LPAllocRM

theorem nrb_le_arrivalTime {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ d τ j) : i ≤ d (arrivalTime d j i) j := by
  obtain ⟨h0, -, hrc, -, -⟩ := hd
  have hne : ({t : ℝ | i ≤ d t j}).Nonempty := ⟨τ, hi⟩
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hconst⟩ := hrc (arrivalTime d j i)
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf {t : ℝ | i ≤ d t j}) hε)
  have hle : arrivalTime d j i ≤ t := csInf_le hbdd ht
  have := hconst t ⟨hle, htlt⟩
  simp only [Set.mem_ofPred_eq] at ht
  rw [this] at ht
  exact ht

theorem nrb_accepted_le {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) (hy : 0 ≤ y j) : (accepted τ (lpPolicy y) d j : ℝ) ≤ y j := by
  have hsub : (Finset.Icc 1 (d τ j)).filter
      (fun i => lpPolicy y (arrivalTime d j i) (fun s => d s.1) j = true) ⊆
      Finset.Icc 1 ⌊y j⌋₊ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, lpPolicy, decide_eq_true_eq] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have h4 := nrb_le_arrivalTime hd j i h1 h2
    have h5 : (i : ℝ) ≤ y j := le_trans (by exact_mod_cast h4) h3
    simp only [Finset.mem_Icc]
    exact ⟨h1, Nat.le_floor h5⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold accepted
  calc ((Finset.filter _ (Finset.Icc 1 (d τ j))).card : ℝ) ≤ (⌊y j⌋₊ : ℝ) := by exact_mod_cast hc
    _ ≤ y j := Nat.floor_le hy

theorem nrb_neg_fare {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (f : Fin n → ℝ)
    (μ : Fin n → ℝ) (xstar : Fin n → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hx : IsLPOptimal A c μ f xstar) (j : Fin n) (hf : f j < 0) : xstar j = 0 := by
  obtain ⟨⟨hAx, hx0, hxu⟩, hopt⟩ := hx
  have hxj : 0 ≤ xstar j := hx0 j
  by_contra hne
  have hpos : 0 < xstar j := lt_of_le_of_ne hxj (Ne.symm hne)
  set y : Fin n → ℝ := xstar - xstar j • Pi.single j 1 with hy
  have hyle : ∀ l, y l ≤ xstar l := by
    intro l
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 ≤ xstar j * (Pi.single j (1:ℝ) : Fin n → ℝ) l := by
      by_cases hl : l = j
      · subst hl; simp [hxj]
      · simp [hl]
    linarith
  have hy0 : 0 ≤ y := by
    intro l
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hl : l = j
    · subst hl; simp
    · simpa [hl] using hx0 l
  have hfeas : LPFeasible A c μ y := by
    refine ⟨fun i => le_trans ?_ (hAx i), hy0, fun l => le_trans (hyle l) (hxu l)⟩
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hyle l) (hA i l)
  have h := hopt y hfeas
  have : f ⬝ᵥ y = f ⬝ᵥ xstar - xstar j * f j := by
    simp [hy, dotProduct_sub, dotProduct_smul, dotProduct_single]
  rw [this] at h
  nlinarith

end LPAllocRM

open LPAllocRM in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (f : Fin n → ℝ) (τ : ℝ)
    (μ : Fin n → ℝ) (xstar : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hA : ∀ i j, 0 ≤ A i j) (hτ : 0 < τ)
    (hx : IsLPOptimal A c μ f xstar)
    {Ω : ℕ+ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (D : ∀ k, Ω k → ℝ → Fin n → ℕ)
    (hD : IsScaledFamily τ μ P D) :
    ∀ k : ℕ+, ∀ᵐ ω ∂(P k),
      |((k : ℕ) : ℝ)⁻¹ * revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω)| ≤
        f ⬝ᵥ xstar := by
  intro k
  filter_upwards [hD.path k] with ω hω
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hx0 : ∀ j, 0 ≤ xstar j := fun j => hx.1.2.1 j
  have hN : ∀ j, (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) ≤
      ((k : ℕ) : ℝ) * xstar j := fun j =>
    nrb_accepted_le hω _ j (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hk.le (hx0 j))
  have hterm : ∀ j, 0 ≤ f j * (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) ∧
      f j * (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) ≤
        f j * (((k : ℕ) : ℝ) * xstar j) := by
    intro j
    have hN0 : (0 : ℝ) ≤ (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) :=
      Nat.cast_nonneg _
    rcases lt_or_ge (f j) 0 with hf | hf
    · have h0 := nrb_neg_fare A c f μ xstar hA hx j hf
      have : (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) = 0 :=
        le_antisymm (by simpa [h0] using hN j) hN0
      simp [this, h0]
    · exact ⟨mul_nonneg hf hN0, mul_le_mul_of_nonneg_left (hN j) hf⟩
  have hR0 : 0 ≤ revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) :=
    Finset.sum_nonneg fun j _ => (hterm j).1
  have hR1 : revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) ≤
      ((k : ℕ) : ℝ) * (f ⬝ᵥ xstar) := by
    have : ((k : ℕ) : ℝ) * (f ⬝ᵥ xstar) = ∑ j, f j * (((k : ℕ) : ℝ) * xstar j) := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact Finset.sum_le_sum fun j _ => (hterm j).2
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hk.le) hR0)]
  rw [inv_mul_le_iff₀ hk]
  exact hR1
