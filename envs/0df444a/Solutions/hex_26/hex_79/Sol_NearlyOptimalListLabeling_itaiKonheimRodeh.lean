-- Prove2me | solution 1 for NearlyOptimalListLabeling.itaiKonheimRodeh
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:14:14.173128+00:00
-- url     : https://prove2.me/submissions/bae96844-fec8-4c4d-94ee-0e2b673e6ffd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_d2.hex_56.Def_NearlyOptimalListLabeling_Leaves
import Theorems.hex_74.hex_05.Thm_NearlyOptimalListLabeling_pma_amortized_step
set_option autoImplicit false
open NearlyOptimalListLabeling

theorem solution :
    ∃ leaf : LeafRule, leaf.valid ∧ leaf.efficient := by
  obtain ⟨step, Φ, C, hC, hΦ0, hΦnn, hstep⟩ := NearlyOptimalListLabeling.pma_amortized_step
  have hEven : ∀ m s : ℕ, 5 * s ≤ 4 * m → ValidPositions m s (evenPlacement m s) := by
    intro m s hs
    refine ⟨by simp [evenPlacement], ?_, ?_⟩
    · unfold evenPlacement
      rw [List.pairwise_map]
      refine (List.pairwise_lt_range (n := s)).imp_of_mem ?_
      intro i j hi hj hij
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      have hspos : 0 < s := by omega
      show i * m / s < j * m / s
      rw [Nat.div_lt_iff_lt_mul hspos]
      have h1 := Nat.div_add_mod (i * m) s
      have h2 := Nat.mod_lt (i * m) hspos
      have h3 := Nat.div_add_mod (j * m) s
      have h6 := Nat.mod_lt (j * m) hspos
      have h4 : s ≤ (j - i) * m := by
        calc s ≤ 1 * m := by omega
          _ ≤ (j - i) * m := Nat.mul_le_mul_right _ (by omega)
      have h5 : (j - i) * m + i * m = j * m := by
        rw [← Nat.add_mul]; congr 1; omega
      nlinarith
    · intro j hj
      unfold evenPlacement at hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      have hi' := List.mem_range.1 hi
      have hspos : 0 < s := by omega
      rw [Nat.div_lt_iff_lt_mul hspos]
      have : 0 < m := by omega
      nlinarith
  have hP : ∀ (m s : ℕ) (ranks : List ℕ) (k : ℕ) (hk : k < ranks.length),
      (ranks.take (k+1)).foldl (step m s) (evenPlacement m s) =
        step m s ((ranks.take k).foldl (step m s) (evenPlacement m s)) ranks[k] := by
    intro m s ranks k hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
    rfl
  have key : ∀ (m s : ℕ) (ranks : List ℕ), ValidRanks s ranks → 5 * (s + ranks.length) ≤ 4 * m →
      ∀ k, k ≤ ranks.length →
        ValidPositions m (s + k) ((ranks.take k).foldl (step m s) (evenPlacement m s)) ∧
        (∑ i ∈ Finset.range k, (insertionCharge (ranks.getD i 0)
            ((ranks.take i).foldl (step m s) (evenPlacement m s))
            ((ranks.take (i+1)).foldl (step m s) (evenPlacement m s)) : ℝ))
          + Φ m s ((ranks.take k).foldl (step m s) (evenPlacement m s))
          ≤ k * (C * logSize m ^ 2) := by
    intro m s ranks hr hocc k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simp only [List.take_zero, List.foldl_nil, Nat.add_zero]
        exact hEven m s (by omega)
      · simp [hΦ0]
    | succ k ih =>
      intro hk
      obtain ⟨hv, hs⟩ := ih (by omega)
      have hlen : ((ranks.take k).foldl (step m s) (evenPlacement m s)).length = s + k := hv.1
      have hrk : ranks[k] ≤ s + k := by
        have := hr ⟨k, by omega⟩
        simpa using this
      have h := hstep m s _ ranks[k] (by rw [hlen]; exact hv) (by rw [hlen]; exact hrk)
        (by rw [hlen]; omega)
      rw [← hP m s ranks k (by omega)] at h
      rw [hlen] at h
      obtain ⟨h1, h2⟩ := h
      have hg : ranks.getD k 0 = ranks[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < ranks.length by omega)]
      refine ⟨by simpa [Nat.add_assoc] using h1, ?_⟩
      rw [Finset.sum_range_succ, hg]
      push_cast
      nlinarith
  refine ⟨fun m s ranks => ranks.foldl (step m s) (evenPlacement m s), ⟨?_, ?_⟩, ?_⟩
  · intro m s; rfl
  · intro m s ranks hr hocc
    simpa using (key m s ranks hr hocc ranks.length le_rfl).1
  · refine ⟨C, hC, ?_⟩
    intro m s ranks hr hocc
    have h := (key m s ranks hr hocc ranks.length le_rfl).2
    have hnn := hΦnn m s ((ranks.take ranks.length).foldl (step m s) (evenPlacement m s))
    have : (LeafRule.work (fun m s ranks => ranks.foldl (step m s) (evenPlacement m s)) m s ranks : ℝ)
        = ∑ i ∈ Finset.range ranks.length, (insertionCharge (ranks.getD i 0)
            ((ranks.take i).foldl (step m s) (evenPlacement m s))
            ((ranks.take (i+1)).foldl (step m s) (evenPlacement m s)) : ℝ) := by
      unfold LeafRule.work
      push_cast
      rw [Finset.sum_range (fun i => (insertionCharge (ranks.getD i 0)
            ((ranks.take i).foldl (step m s) (evenPlacement m s))
            ((ranks.take (i+1)).foldl (step m s) (evenPlacement m s)) : ℝ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [List.getD_eq_getElem?_getD]
    rw [this]
    nlinarith
