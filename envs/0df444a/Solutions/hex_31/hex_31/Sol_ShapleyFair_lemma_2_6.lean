-- Prove2me | solution 1 for ShapleyFair.lemma_2_6
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:33:12.104486+00:00
-- url     : https://prove2.me/submissions/84325854-c8a5-40b0-9c39-ffd61241a2de

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair Finset

noncomputable section

private def v (t : ℝ) := if 1 / 2 < t then 1 / (t - 1 / 2) else 0
private def game : Instance 2 1 := ⟨fun _ x => v (x 0)⟩

private lemma v_nonneg (t : ℝ) : 0 ≤ v t := by
  unfold v
  split_ifs with h
  · exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)
  · exact le_rfl

private def totals (S : Finset (Fin 2)) (y : Bundle 1) : Set ℝ :=
  {w | ∃ z : Allocation 2 1, (∀ i ∈ S, InCube (z i)) ∧ (∀ i, i ∉ S → z i = 0) ∧
    (∀ e, ∑ i ∈ S, z i e = y e) ∧ w = ∑ i ∈ S, game.value i (z i)}

private lemma single_value (i : Fin 2) (y : Bundle 1) (hy : InCube y) :
    groupWelfare game {i} y = v (y 0) := by
  have h : totals {i} y = {v (y 0)} := by
    ext w
    constructor
    · rintro ⟨z, _, _, hsum, rfl⟩
      have hz : z i = y := funext fun e => by simpa using hsum e
      simp [game, hz]
    · intro hw
      change w = v (y 0) at hw
      exact ⟨fun j => if j = i then y else 0, by simp [hy],
        by intro j hj; simp at hj; simp [hj], by simp, by simp [game, hw]⟩
  unfold groupWelfare
  rw [if_neg (singleton_nonempty i).ne_empty]
  change sSup (totals {i} y) = _
  rw [h, csSup_singleton]

private lemma pair_value (y : Bundle 1) (hy : InCube y) : groupWelfare game univ y = 0 := by
  unfold groupWelfare
  rw [if_neg univ_nonempty.ne_empty]
  change sSup (totals univ y) = 0
  have hy0 := (hy 0).1
  have hy1 := (hy 0).2
  by_cases h : y 0 ≤ 1 / 2
  · have he : totals univ y = {0} := by
      ext w
      constructor
      · rintro ⟨z, hz, _, hsum, rfl⟩
        change (∑ i, game.value i (z i)) = 0
        refine sum_eq_zero fun i _ => ?_
        have hi : z i 0 ≤ y 0 := (single_le_sum (f := fun j => z j 0)
          (fun j hj => (hz j hj 0).1) (mem_univ i)).trans_eq (hsum 0)
        exact if_neg (not_lt.mpr (hi.trans h))
      · intro hw
        change w = 0 at hw
        refine ⟨fun _ => fun e => y e / 2, ?_, by simp, ?_, ?_⟩
        · intro i _ e
          constructor <;> linarith [(hy e).1, (hy e).2]
        · intro e; simp; ring
        · have hv : v (y 0 / 2) = 0 := if_neg (by linarith)
          simp [game, hv, hw]
    rw [he, csSup_singleton]
  · apply Real.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    let d := min (y 0 - 1 / 2) (1 / (|b| + 1))
    have hd : 0 < d := lt_min (sub_pos.mpr (not_le.mp h)) (by positivity)
    have hdy : d ≤ y 0 - 1 / 2 := min_le_left _ _
    have hdb : d ≤ 1 / (|b| + 1) := min_le_right _ _
    have big : b < v (1 / 2 + d) := by
      rw [v, if_pos (by linarith), add_sub_cancel_left]
      apply lt_of_lt_of_le (show b < |b| + 1 by linarith [le_abs_self b])
      rw [le_div_iff₀ hd, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hdb
    let z : Allocation 2 1 := fun i _ => if i = 0 then 1 / 2 + d else y 0 - (1 / 2 + d)
    have mem : (∑ i, game.value i (z i)) ∈ totals univ y := by
      refine ⟨z, ?_, by simp, ?_, rfl⟩
      · intro i _ e
        unfold z
        split <;> constructor <;> linarith
      · intro e
        fin_cases e
        simp [Fin.sum_univ_two, z]
        <;> ring
    have bnd := hb mem
    simp [Fin.sum_univ_two, z, game] at bnd
    linarith [v_nonneg (y 0 - (1 / 2 + d))]

private lemma maxima : HasGroupWelfareMaxima game := by
  intro S y hs hy
  by_cases hu : S = univ
  · subst S
    refine ⟨fun _ e => y e / 2, ?_, by simp, ?_, ?_⟩
    · intro i _ e
      constructor <;> linarith [(hy e).1, (hy e).2]
    · intro e; simp; ring
    · have hv : v (y 0 / 2) = 0 := if_neg (by linarith [(hy 0).2])
      rw [pair_value y hy]
      simp [game, hv]
  · have hs' : ∃ i, S = {i} := by
      exact (by decide : ∀ T : Finset (Fin 2), T.Nonempty → T ≠ univ → ∃ i, T = {i}) S hs hu
    obtain ⟨i, rfl⟩ := hs'
    exact ⟨fun j => if j = i then y else 0, by simp [hy],
      by intro j hj; simp at hj; simp [hj], by simp, by rw [single_value i y hy]; simp [game]⟩

private lemma zero_share (i : Fin 2) : shapleyValue game i = 0 := by
  have hf : InCube (fullBundle 1) := fun _ => ⟨zero_le_one, le_rfl⟩
  have val (j : Fin 2) : coalitionValue game {j} = 2 := by
    rw [coalitionValue, single_value j _ hf]
    norm_num [fullBundle, v]
  have empty : coalitionValue game ∅ = 0 := by simp [coalitionValue, groupWelfare]
  have full : coalitionValue game univ = 0 := pair_value _ hf
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have all : (univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin, card_insert_of_notMem, card_singleton]
    · decide
    · simp only [mem_singleton]
      intro he
      have h := DFunLike.congr_fun he 0
      simp [τ] at h
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by
    simp only [mem_singleton]
    intro he
    have h := DFunLike.congr_fun he 0
    simp [τ] at h
  unfold shapleyValue
  rw [all, sum_insert hne, sum_singleton]
  have p0 : predecessors (1 : Equiv.Perm (Fin 2)) 0 = ∅ := by decide
  have p1 : predecessors (1 : Equiv.Perm (Fin 2)) 1 = {0} := by decide
  have q0 : predecessors τ 0 = {1} := by unfold τ; decide
  have q1 : predecessors τ 1 = ∅ := by unfold τ; decide
  have a : ({0, 1} : Finset (Fin 2)) = univ := by decide
  have b : ({1, 0} : Finset (Fin 2)) = univ := by decide
  fin_cases i <;> simp [marginalContribution, p0, p1, q0, q1, a, b, val, empty, full]

theorem solution : ¬ (∀ {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : I.Valid) (hmax : HasGroupWelfareMaxima I) (α : ℝ) (x : Allocation n m)
    (hx : IsAllocation x) (hsvf : IsSVF I α x),
    IsProportional I α x ∧ ∑ i, I.value i (x i) ≥ coalitionValue I Finset.univ / α) := by
  intro h
  let x : Allocation 2 1 := fun _ _ => 1 / 2
  have hv : game.Valid := ⟨fun _ y _ => v_nonneg (y 0), by intro i; norm_num [game, v]⟩
  have hx : IsAllocation x := by intro i e; norm_num [x]
  have hsvf : IsSVF game 1 x := by
    refine ⟨le_rfl, fun i => ?_⟩
    rw [zero_share]
    norm_num [game, v, x]
  have bad := (h (by decide) game hv maxima 1 x hx hsvf).1.2 0
  norm_num [game, v, x, fullBundle] at bad
