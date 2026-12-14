-- Prove2me | solution 1 for UnitCapMCF.Excess.lemma5_small_band_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:23.42189+00:00
-- url     : https://prove2.me/submissions/45f5f47b-ec4f-42ac-bade-6b1faf382987

import Mathlib
import Definitions.hex_f2.hex_13.Def_UnitCapMCF_Excess_Setting

open UnitCapMCF.Excess

private lemma card_Eplus_le_numArcs {V : Type*} [Fintype V] [DecidableEq V]
    (N : CostScaling.Refine.Network V) (hN : IsUnitCapacity N)
    (f' f : V → V → ℝ)
    (hf' : CostScaling.Refine.IsPseudoflow N f')
    (hf : CostScaling.Refine.IsPseudoflow N f) :
    (Eplus N f' f).card ≤ numArcs N := by
  classical
  have hrev : ∀ a : V × V, a ∈ Eplus N f' f → a.swap ∉ Eplus N f' f := by
    rintro ⟨v, w⟩ ha hb
    change (w, v) ∈ Eplus N f' f at hb
    simp only [Eplus, Finset.mem_filter] at ha hb
    linarith only [ha.2, hb.2, hf.2 v w ha.1, hf'.2 v w ha.1]
  let orient (a : V × V) := if N.u a.1 a.2 = 1 then a else a.swap
  unfold numArcs
  apply Finset.card_le_card_of_injOn orient
  · rintro ⟨v, w⟩ ha
    have he : (v, w) ∈ N.E := (Finset.mem_filter.mp ha).1
    rcases hN v w he with ⟨h, _⟩ | ⟨h, h'⟩
    · exact Finset.mem_filter.mpr (by simp [orient, h, he])
    · have hw := (N.symm v w).mp he
      exact Finset.mem_filter.mpr (by simp [orient, h, h', hw])
  · intro a ha b hb hab
    unfold orient at hab
    split_ifs at hab
    · exact hab
    · exact (hrev b hb (hab ▸ ha)).elim
    · exact (hrev a ha (hab.symm ▸ hb)).elim
    · exact Prod.swap_injective hab

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (N : CostScaling.Refine.Network V) (hN : IsUnitCapacity N)
    (ε : ℝ) (f' f : V → V → ℝ) (p' p : V → ℝ)
    (hf' : CostScaling.Refine.IsEpsOptimal N (2 * ε) f' p')
    (hf : CostScaling.Refine.IsEpsOptimal N ε f p)
    (lam : ℕ) (hlampos : 0 < lam) (h3 : 3 ∣ lam)
    (hlam : (lam : ℝ) = Real.sqrt (numArcs N : ℝ)) :
    ∃ i : ℕ, 1 ≤ i ∧ 3 * i ≤ lam ∧
      ((bandArcs N f' f ε p' p i).card : ℝ) ≤
        3 * Real.sqrt (numArcs N : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := h3
  let I := Finset.Ioc 0 k
  have hI : I.Nonempty := ⟨1, Finset.mem_Ioc.mpr ⟨by decide, by omega⟩⟩
  let A := bandArcs N f' f ε p' p
  have bounds (i : ℕ) (a : V × V) (ha : a ∈ A i) :
      3 * (i : ℝ) - 2 ≤ dlevel ε p' p a.1 ∧ dlevel ε p' p a.1 ≤ 3 * (i : ℝ) := by
    rcases (Finset.mem_filter.mp ha).2.1 with h | h | h <;>
      constructor <;> linarith only [h]
  have sep (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    refine Finset.disjoint_left.mpr ?_
    intro a hi hj
    have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith only [(bounds i a hi).2, (bounds j a hj).1, h]
  have hd : (I : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j h
    · exact (sep j i h).symm
  have hsq : lam ^ 2 = numArcs N := by
    have h : (lam : ℝ) ^ 2 = (numArcs N : ℝ) := by
      rw [hlam, Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  have hsum : ∑ i ∈ I, (A i).card ≤ ∑ _i ∈ I, 3 * lam := by
    calc
      ∑ i ∈ I, (A i).card = (I.biUnion A).card := (Finset.card_biUnion hd).symm
      _ ≤ (Eplus N f' f).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp hi).1
      _ ≤ numArcs N := card_Eplus_le_numArcs N hN f' f hf'.1 hf.1
      _ = ∑ _i ∈ I, 3 * lam := by
        rw [← hsq, Finset.sum_const, smul_eq_mul, hk]
        simp only [I, Nat.card_Ioc, Nat.sub_zero]
        ring
  obtain ⟨i, hi, hsize⟩ := Finset.exists_le_of_sum_le hI hsum
  obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hi
  refine ⟨i, hpos, by omega, ?_⟩
  rw [← hlam]
  exact_mod_cast hsize
