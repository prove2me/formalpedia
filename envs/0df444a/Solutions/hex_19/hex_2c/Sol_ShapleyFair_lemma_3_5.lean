-- Prove2me | solution 1 for ShapleyFair.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:27.543106+00:00
-- url     : https://prove2.me/submissions/4159e4d3-d4e0-47c5-a491-b652bf766fe8

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel

open ShapleyFair Finset

private def agents {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :=
  A.map π.symm.toEmbedding

private lemma mem_agents {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    i ∈ agents π A ↔ π i ∈ A := by
  simp [agents]

private lemma rank_sum {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ)
    (A : Finset (Fin n)) (k : Fin n) (hk : k ∈ A) :
    (A.card : ℝ) * (∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm k)) =
      ∑ π : Equiv.Perm (Fin n), ∑ i ∈ agents π A, f (agents π A) i := by
  have same (j : Fin n) (hj : j ∈ A) :
      (∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm k)) =
        ∑ π : Equiv.Perm (Fin n), f (agents π A) (π.symm j) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap k j)) _ _ fun π => ?_
    change _ = f (agents (Equiv.swap k j * π) A) ((Equiv.swap k j * π).symm j)
    have ha : agents (Equiv.swap k j * π) A = agents π A := by
      ext i
      rw [mem_agents, mem_agents, Equiv.Perm.mul_apply]
      by_cases hi : π i = k
      · simp [hi, hk, hj]
      by_cases hi' : π i = j
      · simp [hi', hk, hj]
      rw [Equiv.swap_apply_of_ne_of_ne hi hi']
    rw [ha]
    have he : (Equiv.swap k j * π).symm j = π.symm k := by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    rw [he]
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_congr rfl same).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun π _ => (sum_map A π.symm.toEmbedding (f (agents π A))).symm

private noncomputable def rankMean {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ) (k : Fin n) :=
  (∑ π : Equiv.Perm (Fin n), f (agents π (Iic k)) (π.symm k)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

private lemma by_rank {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ i, (∑ π : Equiv.Perm (Fin n), f (insert i (predecessors π i)) i) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) = ∑ k, rankMean f k := by
  unfold rankMean
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := univ) (t := univ (α := Equiv.Perm (Fin n)))]
  congr 1
  apply sum_congr rfl
  intro π _
  refine Fintype.sum_equiv π _ _ fun i => ?_
  have h : insert i (predecessors π i) = agents π (Iic (π i)) := by
    ext j
    rw [mem_agents, mem_Iic, mem_insert]
    simp only [predecessors, mem_filter, mem_univ, true_and]
    rw [← π.injective.eq_iff, or_comm, ← le_iff_lt_or_eq]
  rw [h, Equiv.symm_apply_apply]

private lemma supply_bound {n : ℕ} (f : Finset (Fin n) → Fin n → ℝ)
    (hf : ∀ A, A.Nonempty → ∑ i ∈ A, f A i ≤ 1) (k : Fin n) :
    rankMean f k ≤ ((↑(k.val + 1) : ℝ))⁻¹ := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  have h := rank_sum f (Iic k) k (mem_Iic.mpr le_rfl)
  rw [Fin.card_Iic] at h
  have hb := h.trans_le (sum_le_sum fun π _ => hf _
    ⟨π.symm k, (mem_agents π _ _).mpr (by simp)⟩)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hb
  rw [rankMean, ← one_div, div_le_div_iff₀ hc (by positivity), one_mul, mul_comm]
  exact hb

private lemma demand_bound {n : ℕ} (hn : 0 < n) (f : Finset (Fin n) → Fin n → ℝ)
    (d : Fin n → ℝ) (hd : ∀ A i, f A i ≤ d i) (k : Fin n) :
    rankMean f k ≤ (∑ i, d i) / n := by
  have hall (π : Equiv.Perm (Fin n)) : agents π univ = univ := by
    ext i; simp [mem_agents]
  have h := rank_sum (fun _ i => d i) univ k (mem_univ k)
  simp only [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold rankMean
  apply (div_le_div_of_nonneg_right (sum_le_sum fun π _ => hd _ (π.symm k))
    (by positivity : 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ))).trans
  apply le_of_eq
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, h, mul_comm]

private lemma capped_harmonic (n : ℕ) (hn : 0 < n) (D : ℝ) (hD : 1 < D) :
    (∑ k ∈ range n, min ((↑(k + 1) : ℝ))⁻¹ (D / n)) ≤ Real.log D + 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hd : 0 < D := by linarith
  let r := ⌊(n : ℝ) / D⌋₊
  have hr : (r : ℝ) ≤ (n : ℝ) / D := Nat.floor_le (by positivity)
  have hrn : r ≤ n := by
    exact_mod_cast hr.trans (div_le_self hn'.le hD.le)
  have hsmall : (∑ _k ∈ range r, D / n) ≤ 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hn', one_mul]
    exact (le_div_iff₀ hd).mp hr
  have hh (s : ℕ) : (∑ k ∈ range s, ((↑(k + 1) : ℝ))⁻¹) = (harmonic s : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hlog : Real.log ((n : ℝ) / D) ≤ (harmonic r : ℝ) :=
    log_le_harmonic_floor _ (by positivity)
  rw [Real.log_div hn'.ne' hd.ne'] at hlog
  rw [← sum_range_add_sum_Ico _ hrn]
  calc
    _ ≤ 1 + ∑ k ∈ Ico r n, ((↑(k + 1) : ℝ))⁻¹ :=
      add_le_add ((sum_le_sum (fun _ _ => min_le_right _ _)).trans hsmall)
        (sum_le_sum fun _ _ => min_le_left _ _)
    _ ≤ _ := by
      rw [sum_Ico_eq_sub _ hrn, hh, hh]
      linarith [harmonic_le_one_add_log n]

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (I : Instance n m)
    (hI : IsConcaveInstance I) (C : CappedData I) (hC : DemandsExceedSupply C)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedCappedTemporary C X i e ≤
      Real.log (aggregateDemand C e) + 2 := by
  intro e
  let f := fun A i => min (X A i e) (C.demand i e)
  have hf : ∀ A, A.Nonempty → ∑ i ∈ A, f A i ≤ 1 := by
    intro A h
    exact (sum_le_sum (s := A) (fun i _ => min_le_left (X A i e) (C.demand i e))).trans_eq
      ((hX A h).1.2.2 e)
  apply (by_rank f).trans_le
  apply le_trans _ (capped_harmonic n hn (aggregateDemand C e) (hC e))
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun k _ => le_min (supply_bound f hf k)
    (demand_bound hn f (fun i => C.demand i e) (fun _ _ => min_le_right _ _) k)
