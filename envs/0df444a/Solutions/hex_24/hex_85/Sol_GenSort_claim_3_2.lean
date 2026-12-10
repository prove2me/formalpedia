-- Prove2me | solution 1 for GenSort.claim_3_2
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T11:55:11.059418+00:00
-- url     : https://prove2.me/submissions/cd58d817-448d-4fe3-a770-d624101b5780

import Mathlib
import Definitions.hex_c2.hex_9f.Def_GenSort_dPar
import Definitions.hex_88.hex_98.Def_GenSort_orient
import Definitions.hex_21.hex_07.Def_GenSort_Split
import Definitions.hex_c6.hex_bb.Def_GenSort_Hedges
import Definitions.hex_72.hex_21.Def_GenSort_copyVerts

/- Khanna, Putterman and Song, A Near-Optimal Generalized Sorting Algorithm,
   §3.2, Claim 3.2 (STOC 2027 submission 1433, p. 6). -/

open GenSort Finset

-- Forgetting the orientation is injective because the permutation is strict.
private lemma orient_le {n : ℕ} (F : Finset (Sym2 (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (orient F σ).card ≤ F.card := by
  apply card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1, p.2))
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with h | ⟨h₁,h₂⟩
    · exact Prod.ext h.1 h.2
    · have lt := (mem_filter.mp hp).2.2
      rw [h₁, h₂] at lt
      exact (lt_asymm lt (mem_filter.mp hq).2.2).elim

-- Charge each copy to its original vertex or to a group of d incident edges.
-- Using the same argument for either projection avoids any assumption of
-- symmetry between in-degrees and out-degrees.
private lemma copies_le {n d : ℕ} (E : Finset (Fin n × Fin n))
    (side : Fin n × Fin n → Fin n) (hd : 0 < d) (he : E.card ≤ n * d) :
    (copyVerts (fun u => (E.filter fun q => side q = u).card) d).card ≤ 2 * n := by
  let deg := fun u => (E.filter fun q => side q = u).card
  let V := copyVerts deg d
  have hv := card_eq_sum_card_fiberwise (s := V) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)
  have hs : E.card = ∑ u, deg u :=
    card_eq_sum_card_fiberwise (f := side) (fun _ _ => mem_univ _)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have bound (u : Fin n) :
      ((V.filter fun p => p.1 = u).card : ℝ) ≤ 1 + (deg u : ℝ) / d := by
    let b := max 1 ⌈(deg u : ℝ) / d⌉₊
    have hc : (V.filter fun p => p.1 = u).card ≤ (range b).card := by
      apply card_le_card_of_injOn (fun p : Fin n × Fin n => p.2.val)
      · intro p hp
        obtain ⟨hV,hu⟩ := mem_filter.mp hp
        apply mem_range.mpr
        unfold b
        rw [← hu]
        exact (mem_filter.mp hV).2
      · intro p hp q hq eq
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Fin.ext eq)
    rw [card_range] at hc
    refine le_trans (Nat.cast_le.mpr hc) ?_
    unfold b
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_right (by positivity))
      (by rw [add_comm]; exact (Nat.ceil_lt_add_one (by positivity)).le)
  have total : (V.card : ℝ) ≤ ↑(2 * n : ℕ) := by
    rw [hv, Nat.cast_sum]
    refine (sum_le_sum (fun u _ => bound u)).trans ?_
    rw [sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum, ← hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have div : (E.card : ℝ) / d ≤ n := (div_le_iff₀ hd').mpr (by exact_mod_cast he)
    push_cast
    linarith
  exact Nat.cast_le.mp total


theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (σ : Equiv.Perm (Fin n)) (sp : Split F σ (dPar n F.card)) :
    (∀ x : Fin n × Fin n, ((Hedges sp).filter fun p => p.1 = x).card ≤ dPar n F.card ∧
      ((Hedges sp).filter fun p => p.2 = x).card ≤ dPar n F.card) ∧
    (copyVerts (fun u => ((orient F σ).filter fun q => q.1 = u).card) (dPar n F.card)).card ≤ 2 * n ∧
    (copyVerts (fun v => ((orient F σ).filter fun q => q.2 = v).card) (dPar n F.card)).card ≤ 2 * n ∧
    (dPar n F.card ≤ n ∧ (2 : ℝ) ^ 24 * Real.logb 2 n ^ 2 < dPar n F.card ∧
      F.card ≤ n * dPar n F.card ∧ n * dPar n F.card ≤ 2 * F.card) := by
  classical
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hf
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    exact (Nat.ne_of_gt (show 0 < F.card by exact_mod_cast pos)) (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have log : 1 ≤ Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hn2
    simpa [Real.logb, Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne'] using h
  let d := dPar n F.card
  have ge : (F.card : ℝ) / n ≤ d := Nat.le_ceil _
  have big : (2 : ℝ)^24 * Real.logb 2 n ^ 2 < F.card / (n : ℝ) := by
    apply (lt_div_iff₀ hn0).mpr
    rw [mul_right_comm]
    exact hf
  have one : (1 : ℝ) ≤ (F.card : ℝ) / n := by
    apply le_trans _ big.le
    nlinarith [sq_nonneg (Real.logb 2 n - 1)]
  have hd : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  have cover : F.card ≤ n * d := by
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ hn0).mp ge
  have size := (orient_le F σ).trans cover
  refine ⟨?_, copies_le _ Prod.fst hd size, copies_le _ Prod.snd hd size, ?_,
    big.trans_le ge, cover, ?_⟩
  · rintro ⟨u,j⟩
    unfold Hedges
    rw [filter_image, filter_image]
    constructor
    · refine card_image_le.trans ?_
      simpa only [Prod.mk.injEq] using sp.lc_card u j
    · refine card_image_le.trans ?_
      simpa only [Prod.mk.injEq] using sp.rc_card u j
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hn0).mpr
    have h := edges.trans (Nat.choose_le_pow n 2)
    rw [sq] at h
    exact_mod_cast h
  · have lt : (d : ℝ) < F.card / (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h : (d : ℝ) ≤ 2 * (F.card / (n : ℝ)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm (d : ℝ)] at h
    exact_mod_cast h
