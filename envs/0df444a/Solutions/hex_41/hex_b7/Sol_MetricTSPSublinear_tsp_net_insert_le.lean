-- Prove2me | solution 1 for MetricTSPSublinear.tsp_net_insert_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:26.880142+00:00
-- url     : https://prove2.me/submissions/1a6278cd-f556-406e-91d1-3063f6127a20

import Theorems.hex_fa.hex_64.Thm_MetricTSPSublinear_tsp_le_closed_walk

namespace TspNetAux

theorem rot_val : ∀ (N : ℕ) (i : Fin N), (finRotate N i : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1
  | 0, i => i.elim0
  | K + 1, i => by
    rw [coe_finRotate]
    by_cases h : i = Fin.last K
    · subst h; simp
    · have : (i : ℕ) + 1 ≠ K + 1 := by
        intro h'; apply h; ext; simp; omega
      have hK : (i : ℕ) ≠ K := by omega
      simp [h, hK]

theorem sum_range_mul (f : ℕ → ℝ) (a b : ℕ) :
    ∑ p ∈ Finset.range (a * b), f p = ∑ j ∈ Finset.range a, ∑ s ∈ Finset.range b, f (j * b + s) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

end TspNetAux

open MetricTSPSublinear TspNetAux in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (ρ : Fin n → Fin m) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) +
      2 * ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  classical
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (ι ⟨0, hm⟩).isLt)
  set R := ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) with hR
  have hd0 : ∀ u, d u u = 0 := fun u => (hd.1 u u).2 rfl
  have key : ∀ σ : Equiv.Perm (Fin m),
      MetricTSP.tspOpt d ≤ MetricTSP.tourCost (fun i j => d (ι i) (ι j)) σ + 2 * R := by
    intro σ
    set B := n + 1 with hB
    have hmpos : 0 < m := by omega
    set x : ℕ → Fin n := fun j => ι (σ ⟨j % m, Nat.mod_lt _ hmpos⟩) with hx
    set y : ℕ → ℕ → Fin n := fun j t =>
      if h : t < n then (if (⟨t, h⟩ : Fin n) ∉ Set.range ι ∧ σ ⟨j % m, Nat.mod_lt _ hmpos⟩ = ρ ⟨t, h⟩
        then ⟨t, h⟩ else x j) else x j with hy
    set z : ℕ → ℕ → Fin n := fun j s => if s = 0 then x j else y j (s - 1) with hz
    set G : ℕ → Fin n := fun p => z (p / B) (p % B) with hG
    have hGjs : ∀ j s, s < B → G (j * B + s) = z j s := by
      intro j s hs
      simp only [hG]
      rw [Nat.mul_comm j B, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs,
        zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    set K := m * B with hK
    have hidx : ∀ j s, j < m → s < B → j * B + s < K := by
      intro j s hj hs
      calc j * B + s < j * B + B := by omega
        _ = (j + 1) * B := by ring
        _ ≤ m * B := Nat.mul_le_mul_right _ hj
    set g : Fin K → Fin n := fun i => G i with hg
    have hsurj : Function.Surjective g := by
      intro u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨j', rfl⟩ := hu
        refine ⟨⟨(σ.symm j' : ℕ) * B + 0, hidx _ _ (σ.symm j').isLt (by omega)⟩, ?_⟩
        simp only [hg]
        rw [hGjs _ _ (by omega)]
        simp only [hz, if_true, hx]
        congr 1
        rw [show (⟨(σ.symm j' : ℕ) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = σ.symm j' from
          Fin.ext (Nat.mod_eq_of_lt (σ.symm j').isLt)]
        simp
      · refine ⟨⟨(σ.symm (ρ u) : ℕ) * B + ((u : ℕ) + 1),
          hidx _ _ (σ.symm (ρ u)).isLt (by have := u.isLt; omega)⟩, ?_⟩
        simp only [hg]
        rw [hGjs _ _ (by have := u.isLt; omega)]
        have hj : (⟨(σ.symm (ρ u) : ℕ) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = σ.symm (ρ u) :=
          Fin.ext (Nat.mod_eq_of_lt (σ.symm (ρ u)).isLt)
        simp only [hz, hy, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, u.isLt, dif_pos, hj,
          Equiv.apply_symm_apply]
        simp [hu]
    have hwalk := tsp_le_closed_walk hn d hd g hsurj
    -- the walk sum in ℕ-indexed form
    have hGK : G K = G 0 := by
      simp only [hG, hK, hz]
      rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left, Nat.zero_div, Nat.zero_mod]
      simp [hx, Nat.mod_self]
    have hwsum : ∑ i, d (g i) (g (finRotate K i)) = ∑ p ∈ Finset.range K, d (G p) (G (p + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun p => d (G p) (G (p + 1)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hg]
      congr 1
      rw [rot_val]
      split_ifs with h
      · rw [h, hGK]
      · rfl
    rw [hwsum] at hwalk
    -- triangle through the block anchor
    set X : ℕ → Fin n := fun p => x (p / B) with hX
    have hstep : ∑ p ∈ Finset.range K, d (G p) (G (p + 1)) ≤
        ∑ p ∈ Finset.range K, d (G p) (X p) + ∑ p ∈ Finset.range K, d (X p) (G (p + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun p _ => hd.2.2 _ _ _)
    have hXjs : ∀ j s, s < B → X (j * B + s) = x j := by
      intro j s hs
      simp only [hX]
      rw [Nat.mul_comm j B, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs,
        zero_add]
    have hA : ∑ p ∈ Finset.range K, d (G p) (X p) =
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range n, d (x j) (y j t) := by
      rw [hK, sum_range_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_congr rfl (fun s hs => by
        rw [hGjs j s (Finset.mem_range.mp hs), hXjs j s (Finset.mem_range.mp hs)])]
      rw [hB, Finset.sum_range_succ']
      simp only [hz, if_true, hd0, add_zero, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl (fun t _ => hd.2.1 _ _)
    have hC : ∑ p ∈ Finset.range K, d (X p) (G (p + 1)) =
        ∑ j ∈ Finset.range m, (∑ t ∈ Finset.range n, d (x j) (y j t) + d (x j) (x (j + 1))) := by
      rw [hK, sum_range_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_congr rfl (fun s hs => by rw [hXjs j s (Finset.mem_range.mp hs)])]
      rw [hB, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        have ht' := Finset.mem_range.mp ht
        rw [show j * (n + 1) + t + 1 = j * (n + 1) + (t + 1) by ring, hGjs j (t + 1) (by omega)]
        simp [hz]
      · rw [show j * (n + 1) + n + 1 = (j + 1) * (n + 1) + 0 by ring, hGjs (j + 1) 0 (by omega)]
        simp [hz]
    have htour : MetricTSP.tourCost (fun i j => d (ι i) (ι j)) σ =
        ∑ j ∈ Finset.range m, d (x j) (x (j + 1)) := by
      unfold MetricTSP.tourCost
      rw [← Fin.sum_univ_eq_sum_range (fun j => d (x j) (x (j + 1)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hx]
      congr 3
      · exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
      · apply Fin.ext
        rw [rot_val]
        split_ifs with h
        · simp [h]
        · simp only; rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have hY : ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range n, d (x j) (y j t) = R := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ t ∈ Finset.range n, d (x j) (y j t))]
      have hin : ∀ j : Fin m, ∑ t ∈ Finset.range n, d (x j) (y j t) =
          ∑ v : Fin n, if v ∉ Set.range ι ∧ σ j = ρ v then d (ι (σ j)) v else 0 := by
        intro j
        rw [← Fin.sum_univ_eq_sum_range (fun t => d (x j) (y j t))]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hj : (⟨(j : ℕ) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        simp only [hy, hx, v.isLt, dif_pos, hj, Fin.eta]
        split_ifs <;> simp [hd0]
      rw [Finset.sum_congr rfl (fun j _ => hin j), Finset.sum_comm]
      rw [hR, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Equiv.sum_comp σ.symm]
      simp only [Equiv.apply_symm_apply]
      by_cases hv : v ∈ Set.range ι
      · simp [hv]
      · simp only [hv, not_false_eq_true, true_and, if_true]
        rw [Finset.sum_ite_eq']
        simp [hd.2.1]
    have hfin := hwalk.trans hstep
    rw [hA, hC, Finset.sum_add_distrib, hY, ← htour] at hfin
    linarith
  rw [← sub_le_iff_le_add]
  conv_rhs => unfold MetricTSP.tspOpt
  refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
  rintro t ⟨σ, rfl⟩
  have := key σ
  linarith
