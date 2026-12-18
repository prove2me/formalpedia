-- Prove2me | solution 1 for NudgeCongestion.theorem_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:18.706592+00:00
-- url     : https://prove2.me/submissions/f56c761f-03dc-4e0e-9274-e1cfbb08d0e3

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov
import Theorems.hex_fc.hex_53.Thm_NudgeCongestion_level_augmentation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace NudgeCongestion
namespace AugAux

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem numNudges_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (i : S) :
    numNudges (insert p X) i = numNudges X i + if i = p.1 then 1 else 0 := by
  unfold numNudges
  by_cases h : i = p.1
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem load_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (j : J) :
    load (insert p X) j = load X j + if j = p.2 then 1 else 0 := by
  unfold load
  by_cases h : j = p.2
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem numNudges_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (i : S) :
    numNudges (X.erase q) i + (if i = q.1 then 1 else 0) = numNudges X i := by
  unfold numNudges; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.1 = i) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem load_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (j : J) :
    load (X.erase q) j + (if j = q.2 then 1 else 0) = load X j := by
  unfold load; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.2 = j) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem card_eq_sum (X : Finset (S × J)) : X.card = ∑ i : S, numNudges X i := by
  unfold numNudges
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))

theorem load_le_cbar (Z X : Finset (S × J)) (h : X ⊆ Z) (j : J) : load X j ≤ cbar Z j := by
  unfold load cbar; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem numNudges_le_card (X : Finset (S × J)) (i : S) : numNudges X i ≤ X.card := by
  unfold numNudges; exact Finset.card_filter_le _ _

theorem sum_Cov_eq (X : Finset (S × J)) (t : ℕ) :
    ∑ r ∈ Icc 1 t, Cov r X = ∑ i : S, min (numNudges X i) t := by
  unfold Cov
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have : (Icc 1 t).filter (fun r => r ≤ numNudges X i) = Icc 1 (min (numNudges X i) t) := by
    ext r; simp; omega
  rw [this]; simp

theorem trim (Y : Finset (S × J)) (t : ℕ) :
    ∃ Y0 ⊆ Y, ∀ i, numNudges Y0 i = min (numNudges Y i) t := by
  have h : ∀ i : S, ∃ s ⊆ Y.filter (fun p => p.1 = i), s.card = min (numNudges Y i) t :=
    fun i => Finset.exists_subset_card_eq (min_le_left _ _)
  choose s hs hcard using h
  refine ⟨univ.biUnion s, fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_filter.1 (hs i hi)).1
  · rw [← hcard i]; unfold numNudges; congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i', hi'⟩, rfl⟩
      have := (Finset.mem_filter.1 (hs i' hi')).2; rw [this]; exact hi'
    · intro hp; exact ⟨⟨i, hp⟩, (Finset.mem_filter.1 (hs i hp)).2⟩

theorem sum_add_ind (f : S → ℕ) (m : S) :
    ∑ i : S, (f i + if i = m then 1 else 0) = ∑ i : S, f i + 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ m (fun _ => 1)]; simp

theorem feasible_of_subset (Z : Finset (S × J)) (C : J → ℕ) (X Y : Finset (S × J))
    (hX : IsFeasible Z C X) (h : Y ⊆ X) : IsFeasible Z C Y :=
  ⟨h.trans hX.1, fun j hj => le_trans
    (by unfold load; exact Finset.card_le_card (Finset.filter_subset_filter _ h)) (hX.2 j hj)⟩

end AugAux
end NudgeCongestion

namespace NudgeCongestion
namespace UtilAux

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem util_add (u : ℕ → ℝ) (X X' : Finset (S × J)) (i0 : S)
    (h : ∀ i, numNudges X' i = numNudges X i + if i = i0 then 1 else 0) :
    utility u X' = utility u X + (u (numNudges X i0 + 1) - u (numNudges X i0)) := by
  unfold utility
  have : ∑ i : S, u (numNudges X' i) - ∑ i : S, u (numNudges X i) =
      u (numNudges X i0 + 1) - u (numNudges X i0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
    · rw [h i0]; simp
    · intro i _ hi; rw [h i, if_neg hi]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  linarith

theorem util_swap (u : ℕ → ℝ) (X X' : Finset (S × J)) (i0 l : S) (hne : l ≠ i0)
    (h : ∀ i, numNudges X' i + (if i = l then 1 else 0) = numNudges X i + if i = i0 then 1 else 0) :
    utility u X' = utility u X + (u (numNudges X i0 + 1) - u (numNudges X i0)) -
      (u (numNudges X l) - u (numNudges X l - 1)) := by
  unfold utility
  have h0 : numNudges X' i0 = numNudges X i0 + 1 := by
    have := h i0; simp [Ne.symm hne] at this; omega
  have hl : numNudges X' l = numNudges X l - 1 := by
    have := h l; simp [hne] at this; omega
  have : ∑ i : S, u (numNudges X' i) - ∑ i : S, u (numNudges X i) =
      (u (numNudges X i0 + 1) - u (numNudges X i0)) +
        (u (numNudges X l - 1) - u (numNudges X l)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i0 l (Ne.symm hne)]
    · rw [h0, hl]
    · intro i _ ⟨h1, h2⟩
      have := h i; simp [h1, h2] at this; rw [this]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro h'; exact absurd (Finset.mem_univ _) h'
  linarith

theorem strict_incr_lt (u : ℕ → ℝ) (hu : StrictDiscConcave u) (a b : ℕ) (hab : a < b) :
    u (b + 1) - u b < u (a + 1) - u a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := hu b
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · have := ih h; linarith
    · subst h; linarith

theorem incr_le (u : ℕ → ℝ) (hu : DiscConcave u) (a b : ℕ) (hab : a ≤ b) :
    u (b + 1) - u b ≤ u (a + 1) - u a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ b ih =>
    have := hu b
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hab) with h | h
    · have := ih (Nat.lt_succ_iff.1 h); linarith
    · rw [h]

theorem incr_nonneg (u : ℕ → ℝ) (hu : Monotone u) (a : ℕ) : 0 ≤ u (a + 1) - u a :=
  sub_nonneg.2 (hu (Nat.le_succ a))

/-- Summation by parts. -/
theorem abel (d c : ℕ → ℝ) (N : ℕ) :
    ∑ r ∈ Icc 1 N, d r * c r =
      ∑ t ∈ Icc 1 N, (d t - d (t + 1)) * ∑ r ∈ Icc 1 t, c r + d (N + 1) * ∑ r ∈ Icc 1 N, c r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    ring

theorem telescope (f : ℕ → ℝ) (k : ℕ) : ∑ r ∈ Icc 1 k, (f r - f (r - 1)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp

theorem repr_one (f : ℕ → ℝ) (k N : ℕ) (hk : k ≤ N) :
    f k = f 0 + ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (if r ≤ k then 1 else 0) := by
  have : ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (if r ≤ k then (1:ℝ) else 0) =
      ∑ r ∈ Icc 1 k, (f r - f (r - 1)) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext r; simp; omega
  rw [this, telescope]; ring

theorem Cov_real (r : ℕ) (X : Finset (S × J)) :
    (Cov r X : ℝ) = ∑ i : S, (if r ≤ numNudges X i then (1:ℝ) else 0) := by
  unfold Cov; rw [Finset.card_filter]; push_cast; rfl

theorem repr_sum (f : ℕ → ℝ) (X : Finset (S × J)) (N : ℕ) (hN : ∀ i, numNudges X i ≤ N) :
    ∑ i : S, f (numNudges X i) =
      Fintype.card S * f 0 + ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (Cov r X : ℝ) := by
  simp_rw [Cov_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : (Fintype.card S : ℝ) * f 0 = ∑ _i : S, f 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => repr_one f _ N (hN i)

end UtilAux
end NudgeCongestion

namespace NudgeCongestion
namespace B2Aux
open Finset UtilAux

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem card_eq_sum_load (Z X : Finset (S × J)) (h : X ⊆ Z) :
    X.card = ∑ j ∈ elig Z, load X j := by
  unfold load
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun p hp => Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, h hp, rfl⟩))

theorem extend_full (Z : Finset (S × J)) (C : J → ℕ) (hC : capLE Z C (cbar Z))
    (X : Finset (S × J)) (hX : IsFeasible Z C X) :
    ∃ X', X ⊆ X' ∧ IsFeasible Z C X' ∧ X'.card = capSum Z C := by
  classical
  let F := (feasibleSet Z C).filter (fun Y => X ⊆ Y)
  have memF : ∀ Y, Y ∈ F ↔ IsFeasible Z C Y ∧ X ⊆ Y := by
    intro Y; simp only [F, feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h1⟩, h2⟩
  obtain ⟨Y, hYF, hYmax⟩ := Finset.exists_max_image F Finset.card ⟨X, (memF X).2 ⟨hX, subset_rfl⟩⟩
  obtain ⟨hYf, hXY⟩ := (memF Y).1 hYF
  refine ⟨Y, hXY, hYf, ?_⟩
  have hfull : ∀ j ∈ elig Z, load Y j = C j := by
    intro j hj
    refine le_antisymm (hYf.2 j hj) ?_
    by_contra hlt; push_neg at hlt
    have hlc : load Y j < cbar Z j := lt_of_lt_of_le hlt (hC j hj)
    obtain ⟨p, hpZ, hpY, hp2⟩ : ∃ p ∈ Z, p ∉ Y ∧ p.2 = j := by
      by_contra hcon; push_neg at hcon
      have : Z.filter (fun p => p.2 = j) ⊆ Y.filter (fun p => p.2 = j) := by
        intro p hp; rw [Finset.mem_filter] at hp ⊢
        exact ⟨by by_contra h; exact hcon p hp.1 h hp.2, hp.2⟩
      have := Finset.card_le_card this
      unfold load cbar at *; omega
    have hins : insert p Y ∈ F := by
      refine (memF _).2 ⟨⟨Finset.insert_subset hpZ hYf.1, fun j' hj' => ?_⟩,
        hXY.trans (Finset.subset_insert _ _)⟩
      rw [AugAux.load_insert Y p hpY]
      split_ifs with h
      · rw [h, hp2]; omega
      · simpa using hYf.2 j' hj'
    have := hYmax _ hins
    rw [Finset.card_insert_of_notMem hpY] at this; omega
  rw [card_eq_sum_load Z Y hYf.1, capSum]
  exact Finset.sum_congr rfl hfull

theorem coverage_mono (X Y : Finset (S × J)) (h : X ⊆ Y) : coverage X ≤ coverage Y := by
  unfold coverage Cov
  apply Finset.card_le_card
  intro i hi; rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, le_trans hi.2 ?_⟩
  unfold numNudges; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem covmax_of (Z : Finset (S × J)) (C : J → ℕ) (hC : capLE Z C (cbar Z))
    (Xs : Finset (S × J)) (hXs : IsFeasible Z C Xs)
    (h : ∀ X, IsFeasible Z C X → coverage X ≤ coverage Xs) : IsCovMax Z C (coverage Xs) := by
  obtain ⟨X', hsub, hX'f, hcard⟩ := extend_full Z C hC Xs hXs
  exact ⟨⟨X', hX'f, hcard, le_antisymm (h X' hX'f) (coverage_mono _ _ hsub)⟩,
    fun X hX _ => h X hX⟩

theorem coverage_eq_sum (X : Finset (S × J)) : coverage X = ∑ r ∈ Icc 1 1, Cov r X := by
  simp [coverage]

theorem coverage_sum (X : Finset (S × J)) :
    coverage X = ∑ i : S, (if 1 ≤ numNudges X i then 1 else 0) := by
  unfold coverage Cov; rw [Finset.card_filter]

theorem coverage_succ (Xs X' : Finset (S × J)) (i0 : S) (hi0 : numNudges Xs i0 = 0)
    (h : ∀ i, i ≠ i0 → (1 ≤ numNudges X' i ↔ 1 ≤ numNudges Xs i))
    (h0 : 1 ≤ numNudges X' i0) : coverage X' = coverage Xs + 1 := by
  rw [coverage_sum, coverage_sum, ← AugAux.sum_add_ind (fun i => if 1 ≤ numNudges Xs i then 1 else 0) i0]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = i0
  · subst hi; simp [hi0, h0]
  · simp only [if_neg hi, add_zero]
    by_cases h1 : 1 ≤ numNudges Xs i
    · rw [if_pos ((h i hi).2 h1), if_pos h1]
    · rw [if_neg (fun h2 => h1 ((h i hi).1 h2)), if_neg h1]

/-- The augmenting move at level 1 from an allocation `Xs`: either it strictly increases
the utility (`hstrict`), or it weakly increases utility and coverage goes up by one. -/
theorem move_props (u : ℕ → ℝ) (hm : Monotone u) (hc : DiscConcave u)
    (Xs X' : Finset (S × J)) (i0 : S) (hi0 : numNudges Xs i0 < 1)
    (hcase : (∀ i, numNudges X' i = numNudges Xs i + if i = i0 then 1 else 0) ∨
       ∃ l, 1 < numNudges Xs l ∧
         ∀ i, numNudges X' i + (if i = l then 1 else 0) =
           numNudges Xs i + if i = i0 then 1 else 0) :
    coverage X' = coverage Xs + 1 ∧ utility u Xs ≤ utility u X' ∧
      (u 2 - u 1 < u 1 - u 0 → utility u Xs < utility u X') := by
  have hz : numNudges Xs i0 = 0 := by omega
  rcases hcase with ha | ⟨l, hl, hrel⟩
  · refine ⟨coverage_succ Xs X' i0 hz (fun i hi => by rw [ha i, if_neg hi, add_zero])
      (by rw [ha i0]; simp), ?_, ?_⟩
    · rw [util_add u Xs X' i0 ha, hz]; have := incr_nonneg u hm 0; simp at this ⊢; linarith
    · intro hs; rw [util_add u Xs X' i0 ha, hz]
      have := incr_nonneg u hm 1; norm_num at this hs ⊢; linarith
  · have hne : l ≠ i0 := by rintro rfl; omega
    have hU := util_swap u Xs X' i0 l hne hrel
    rw [hz] at hU
    have hle := incr_le u hc 1 (numNudges Xs l - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hle
    have h2 := incr_le u hc 0 1 (by omega)
    refine ⟨coverage_succ Xs X' i0 hz (fun i hi => ?_) ?_, ?_, ?_⟩
    · have := hrel i
      by_cases hil : i = l
      · subst hil; simp [hi] at this; omega
      · simp [hi, hil] at this; rw [this]
    · have := hrel i0; simp [Ne.symm hne] at this; omega
    · rw [hU]; norm_num at hle h2 ⊢; linarith
    · intro hs; rw [hU]; norm_num at hle h2 hs ⊢; linarith

end B2Aux
end NudgeCongestion

open NudgeCongestion NudgeCongestion.UtilAux NudgeCongestion.B2Aux Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ)
    (hC : capLE Z C (cbar Z)) (hmono : Monotone u) (hconc : DiscConcave u) (hu0 : u 0 = 0) :
    (∃ Xs : Finset (S × J), IsCNAOpt Z C u Xs ∧ IsCovMax Z C (coverage Xs) ∧
      ∀ Xt : Finset (S × J), IsLinearOpt Z C Xt → coverage Xt ≤ coverage Xs) ∧
    (u 2 - u 1 < u 1 - u 0 →
      ∀ Xs : Finset (S × J), IsCNAOpt Z C u Xs → IsCovMax Z C (coverage Xs)) := by
  classical
  have hemp : IsFeasible Z C (∅ : Finset (S × J)) :=
    ⟨Finset.empty_subset _, fun j _ => by unfold load; simp⟩
  have memFS : ∀ Y, Y ∈ feasibleSet Z C ↔ IsFeasible Z C Y := by
    intro Y; simp only [feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  -- an optimum exists
  obtain ⟨X0, hX0, hX0max⟩ := Finset.exists_max_image (feasibleSet Z C) (utility u)
    ⟨∅, (memFS ∅).2 hemp⟩
  have hX0opt : IsCNAOpt Z C u X0 :=
    ⟨(memFS X0).1 hX0, fun Y hY => hX0max Y ((memFS Y).2 hY)⟩
  let O := (feasibleSet Z C).filter (IsCNAOpt Z C u)
  have memO : ∀ Y, Y ∈ O ↔ IsCNAOpt Z C u Y := by
    intro Y; simp only [O, Finset.mem_filter, memFS]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  constructor
  · obtain ⟨Xs, hXsO, hXsmax⟩ := Finset.exists_max_image O coverage ⟨X0, (memO X0).2 hX0opt⟩
    have hopt := (memO Xs).1 hXsO
    have hcovall : ∀ X, IsFeasible Z C X → coverage X ≤ coverage Xs := by
      intro X hX
      by_contra hlt; push_neg at hlt
      rw [coverage_eq_sum, coverage_eq_sum] at hlt
      obtain ⟨X', i0, hX'f, hi0, hcase⟩ := level_augmentation Z C Xs X hopt.1 hX 1 hlt
      obtain ⟨hcov, hutil, _⟩ := move_props u hmono hconc Xs X' i0 hi0 hcase
      have hX'opt : IsCNAOpt Z C u X' :=
        ⟨hX'f, fun Y hY => (hopt.2 Y hY).trans hutil⟩
      have := hXsmax X' ((memO X').2 hX'opt)
      omega
    exact ⟨Xs, hopt, covmax_of Z C hC Xs hopt.1 hcovall, fun Xt hXt => hcovall Xt hXt.1⟩
  · intro hs Xs hopt
    refine covmax_of Z C hC Xs hopt.1 fun X hX => ?_
    by_contra hlt; push_neg at hlt
    rw [coverage_eq_sum, coverage_eq_sum] at hlt
    obtain ⟨X', i0, hX'f, hi0, hcase⟩ := level_augmentation Z C Xs X hopt.1 hX 1 hlt
    obtain ⟨_, _, hstrict⟩ := move_props u hmono hconc Xs X' i0 hi0 hcase
    have := hopt.2 X' hX'f
    have := hstrict hs
    linarith
