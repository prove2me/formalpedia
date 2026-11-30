-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_hamming_margin_bound_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:32.32488+00:00
-- url     : https://prove2.me/submissions/e62ddfe1-40fd-4aaf-9ab4-e2a8ac6bc81b

import Mathlib
import Theorems.hex_3b.hex_d6.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite_rate
import Theorems.hex_7b.hex_f0.Thm_FoundationsML_MultiClass_ecoc_voting_margin_eq_hamming_gap

open Classical MeasureTheory Finset in
theorem solution {X L K : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K] [Nonempty K]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (c : K → X → ℤ) (hc : ∀ k, Measurable (c k)) (T : ℕ) (hT : 0 < T) (M : L → Fin T → ℤ)
    (hJ : 2 ≤ T * Fintype.card K) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    let hd : (Fin T → K) → X → L → ℝ :=
      fun κ x l => ((univ.filter fun t => M l t ≠ c (κ t) x).card : ℝ)
    let Nθ : ℝ → ℕ := fun θ => max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
      Real.log (T * Fintype.card K : ℕ))⌉₊
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ κ : Fin T → K, ∀ θ : ℝ, 0 < θ →
        D.real {z | ¬ ∀ l, l ≠ z.2 → hd κ z.1 z.2 < hd κ z.1 l} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (univ.erase (S i).2).inf' univ_nontrivial.erase_nonempty (hd κ (S i).1) -
              hd κ (S i).1 (S i).2 ≤ θ * T).card : ℝ) +
          Real.sqrt (Real.log (T * Fintype.card K : ℕ) / m) +
          Real.sqrt (Real.log ((Nθ θ : ℝ) * ((Nθ θ : ℝ) + 1) ^ 2 *
            ((T * Fintype.card K : ℕ) : ℝ) ^ Nθ θ / δ) / (2 * m)) := by
  intro hd Nθ
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  let h : Fin T × K → X → L → ℝ := fun j x l => if M l j.1 = c j.2 x then 1 else 0
  have hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1 := by
    intro j x l; simp only [h]; split_ifs <;> simp
  have hmeas : ∀ j l, Measurable fun x => h j x l := by
    intro j l
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hc j.2) (measurableSet_singleton (M l j.1)) |>.congr (by ext x; simp [eq_comm])
  have : Nonempty (Fin T × K) := ⟨(⟨0, hT⟩, Classical.arbitrary K)⟩
  obtain ⟨E, hE, hμ, hgood⟩ :=
    FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_rate
      (by simpa [Fintype.card_prod] using hJ) D h hh hmeas m hm δ hδ
  refine ⟨E, hE, ?_, ?_⟩
  · exact hμ
  intro S hS κ θ hθ
  let a : Fin T × K → ℝ := fun j => if κ j.1 = j.2 then 1 / (T : ℝ) else 0
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [a]; split_ifs <;> positivity
  have ha1 : ∑ j, a j = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [a, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have key : ∀ x l, ∑ j, a j * h j x l =
      (1 / (T : ℝ)) * ∑ t, (if M l t = c (κ t) x then (1 : ℝ) else 0) := by
    intro x l
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [a, h, ite_mul, zero_mul]
    rw [sum_ite_eq]; simp
  have h1 := hgood S hS a ha0 ha1 θ hθ
  simp only [key] at h1
  have hJn : Fintype.card (Fin T × K) = T * Fintype.card K := by
    simp [Fintype.card_prod]
  rw [hJn] at h1
  have ecv := fun x y => FoundationsML.MultiClass.ecoc_voting_margin_eq_hamming_gap T hT M
    (fun t => c (κ t) x) y
  have hset : {z : X × L | ¬ ∀ l, l ≠ z.2 → hd κ z.1 z.2 < hd κ z.1 l} =
      {z : X × L | (1 / (T : ℝ)) * ∑ t, (if M z.2 t = c (κ t) z.1 then (1 : ℝ) else 0) -
        (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
          (fun l => (1 / (T : ℝ)) * ∑ t, (if M l t = c (κ t) z.1 then (1 : ℝ) else 0)) ≤ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [← not_lt, (ecv z.1 z.2).2]
  have hfil : (univ.filter fun i : Fin m =>
      (univ.erase (S i).2).inf' univ_nontrivial.erase_nonempty (hd κ (S i).1) -
        hd κ (S i).1 (S i).2 ≤ θ * T) =
      (univ.filter fun i : Fin m => (1 / (T : ℝ)) *
        ∑ t, (if M (S i).2 t = c (κ t) (S i).1 then (1 : ℝ) else 0) -
        (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
          (fun l => (1 / (T : ℝ)) * ∑ t, (if M l t = c (κ t) (S i).1 then (1 : ℝ) else 0)) ≤ θ) := by
    refine filter_congr fun i _ => ?_
    rw [(ecv (S i).1 (S i).2).1, div_le_iff₀ hTR]
  rw [hset, hfil]
  exact h1
