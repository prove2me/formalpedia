-- Prove2me | solution 1 for JailletLu.claim4_constraints
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T23:05:44.28004+00:00
-- url     : https://prove2.me/submissions/8ca2e889-12d8-4478-ae1e-dd621cdbcfaa

import Mathlib

import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible

import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder

import Definitions.hex_f8.hex_f4.Def_JailletLu_fTot

import Definitions.hex_fe.hex_ab.Def_JailletLu_fStar

import Definitions.hex_dd.hex_09.Def_JailletLu_mi

import Definitions.hex_71.hex_5e.Def_JailletLu_m

import Definitions.hex_99.hex_f3.Def_JailletLu_Astar

import Definitions.hex_f1.hex_0f.Def_JailletLu_beta

import Definitions.hex_45.hex_f2.Def_JailletLu_sA

import Theorems.hex_b7.hex_c0.Thm_JailletLu_m_symm


open MeasureTheory Set
set_option autoImplicit false

namespace MatchingPartition
variable {B : Type*} [DecidableEq B]

noncomputable def seg (w : B → ℝ) (l : List B) (a : ℝ) (b : B) : Set ℝ :=
  if b ∈ l then
    Ico (a + ((l.takeWhile fun c => decide (c ≠ b)).map w).sum)
      (a + ((l.takeWhile fun c => decide (c ≠ b)).map w).sum + w b)
  else ∅

theorem seg_cons_head (w : B → ℝ) (l : List B) (a : ℝ) (b : B) :
    seg w (b :: l) a b = Ico a (a+w b) := by
  simp [seg, List.takeWhile_cons]

theorem seg_cons_tail (w : B → ℝ) (l : List B) (a : ℝ) {b c : B}
    (h : c ≠ b) :
    seg w (b::l) a c = seg w l (a+w b) c := by
  by_cases hc : c ∈ l
  · simp [seg, List.takeWhile_cons, h, Ne.symm h, hc, add_assoc]
  · simp [seg, h, hc]

theorem list_sum_nonneg (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (l : List B) : 0 ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons d ds hd => simp only [List.map_cons,List.sum_cons]; exact add_nonneg (hw d) hd

theorem seg_subset (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (l : List B) (a : ℝ) (b : B) :
    seg w l a b ⊆ Ico a (a+(l.map w).sum) := by
  induction l generalizing a with
  | nil => simp [seg]
  | cons c l ih =>
    by_cases he : b=c
    · subst b
      rw [seg_cons_head]
      have hsum := list_sum_nonneg w hw l
      intro x hx
      exact ⟨hx.1, by simp only [List.map_cons,List.sum_cons]; linarith [hx.2]⟩
    · rw [seg_cons_tail w l a he]
      intro x hx
      have h := ih (a+w c) hx
      exact ⟨by linarith [h.1,hw c], by simp only [List.map_cons,List.sum_cons]; linarith [h.2]⟩

theorem seg_cover (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (l : List B) (hn : l.Nodup) (a : ℝ) {x : ℝ} (hx : x ∈ Ico a (a+(l.map w).sum)) :
    ∃ b, x ∈ seg w l a b := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    by_cases h : x < a+w b
    · exact ⟨b, by rw [seg_cons_head]; exact ⟨hx.1,h⟩⟩
    · obtain ⟨c,hc⟩ := ih (List.nodup_cons.mp hn).2 (a+w b) ⟨le_of_not_gt h, by
        have h' := hx.2
        simp only [List.map_cons,List.sum_cons] at h'
        linarith⟩
      by_cases he : c=b
      · subst c
        simp [seg, (List.nodup_cons.mp hn).1] at hc
      · exact ⟨c, by rw [seg_cons_tail w l a he]; exact hc⟩

theorem seg_disjoint (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (l : List B) (a : ℝ) {b c : B} (hbc : b ≠ c) : Disjoint (seg w l a b) (seg w l a c) := by
  induction l generalizing a with
  | nil => simp [seg]
  | cons d l ih =>
    by_cases hb : b=d
    · subst b
      rw [seg_cons_head,seg_cons_tail w l a (Ne.symm hbc)]
      exact Set.disjoint_left.2 (fun x hx hy => (not_lt_of_ge (seg_subset w hw l (a+w d) c hy).1) hx.2)
    · by_cases hc : c=d
      · subst c
        rw [seg_cons_tail w l a hb,seg_cons_head]
        exact Set.disjoint_left.2 (fun x hx hy => (not_lt_of_ge (seg_subset w hw l (a+w d) b hx).1) hy.2)
      · rw [seg_cons_tail w l a hb,seg_cons_tail w l a hc]
        exact ih (a+w d)

theorem seg_measurable (w : B → ℝ) (l : List B) (a : ℝ) (b : B) : MeasurableSet (seg w l a b) := by
  unfold seg; split_ifs <;> simp [measurableSet_Ico]

theorem seg_volume (w : B → ℝ) (l : List B) (a : ℝ) (b : B) (hb : b ∈ l) :
    volume (seg w l a b) = ENNReal.ofReal (w b) := by
  rw [seg, if_pos hb,Real.volume_Ico]; congr 1; ring

theorem list_sum_eq_finset (w : B → ℝ) (l : List B) (hn : l.Nodup) :
    (l.map w).sum = ∑ b ∈ l.toFinset, w b := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h := List.nodup_cons.mp hn
    simp [List.toFinset_cons,Finset.sum_insert (show b ∉ l.toFinset by simpa using h.1),ih h.2]

end MatchingPartition



set_option autoImplicit false

open scoped BigOperators

namespace JailletLu

theorem fA_nonneg {A I : Type*} [Fintype A] [Fintype I]
    (E : Set (A × I)) (r : I → ℝ) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (b : Option A) (i : I) :
    0 ≤ fA r f b i := by
  cases b with
  | none =>
      simp only [fA]
      exact sub_nonneg.mpr (hf.2.2.2.1 i)
  | some a =>
      simpa only [fA] using hf.1 a i

theorem sum_fA_eq_rate {A I : Type*} [Fintype A]
    (r : I → ℝ) (f : A → I → ℝ) (i : I) :
    ∑ b : Option A, fA r f b i = r i := by
  simp [fA]

theorem admissible_order_weight_sum {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (E : Set (A × I)) (r : I → ℝ) (n : ℕ)
    (f : A → I → ℝ) (hf : LP4Feasible E r n f)
    (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (i : I) :
    ((ord i).map (fun b => fA r f b i)).sum = r i := by
  rw [MatchingPartition.list_sum_eq_finset _ _ (hord i).1]
  have hsum :
      ∑ b ∈ (ord i).toFinset, fA r f b i = ∑ b : Option A, fA r f b i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b hbU hb
    cases b with
    | none =>
        exfalso
        apply hb
        simp only [List.mem_toFinset]
        exact (hord i).2 none |>.2 (Or.inl rfl)
    | some a =>
        simp only [fA]
        apply hf.2.1 a i
        intro hae
        apply hb
        simp only [List.mem_toFinset]
        exact (hord i).2 (some a) |>.2 (Or.inr ⟨a, rfl, hae⟩)
  rw [hsum]
  exact sum_fA_eq_rate r f i


theorem model_seg_subset_rate {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (E : Set (A × I)) (r : I → ℝ) (n : ℕ)
    (f : A → I → ℝ) (hf : LP4Feasible E r n f)
    (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord)
    (i : I) (b : Option A) :
    MatchingPartition.seg (fun c => fA r f c i) (ord i) 0 b ⊆ Set.Ico 0 (r i) := by
  rw [← admissible_order_weight_sum E r n f hf ord hord i]
  simpa only [zero_add] using
    (MatchingPartition.seg_subset (fun c => fA r f c i)
      (fun c => fA_nonneg E r n f hf c i) (ord i) 0 b)

theorem model_seg_cover_rate {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (E : Set (A × I)) (r : I → ℝ) (n : ℕ)
    (f : A → I → ℝ) (hf : LP4Feasible E r n f)
    (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord)
    (i : I) {x : ℝ} (hx : x ∈ Set.Ico 0 (r i)) :
    ∃ b, x ∈ MatchingPartition.seg (fun c => fA r f c i) (ord i) 0 b := by
  apply MatchingPartition.seg_cover _ (fun c => fA_nonneg E r n f hf c i) _ (hord i).1 0
  simpa only [zero_add, admissible_order_weight_sum E r n f hf ord hord i] using hx

theorem model_seg_pairwise_disjoint {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] (E : Set (A × I)) (r : I → ℝ) (n : ℕ)
    (f : A → I → ℝ) (hf : LP4Feasible E r n f)
    (ord : I → List (Option A)) (i : I) {b c : Option A} (hbc : b ≠ c) :
    Disjoint
      (MatchingPartition.seg (fun d => fA r f d i) (ord i) 0 b)
      (MatchingPartition.seg (fun d => fA r f d i) (ord i) 0 c) := by
  exact MatchingPartition.seg_disjoint _ (fun d => fA_nonneg E r n f hf d i) _ _ hbc

end JailletLu


open MeasureTheory Set
set_option autoImplicit false
namespace MatchingHalfTurn
noncomputable def turn (r x : ℝ) : ℝ :=
  if x < r/2 then x+r/2 else x-r/2

theorem overlap_set (r l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ r) :
    {x : ℝ | x ∈ Ico 0 r ∧ x ∈ Ico l u ∧ turn r x ∈ Ico l u} =
      Ico l (u-r/2) ∪ Ico (l+r/2) u := by
  ext x
  simp only [mem_setOf_eq, mem_Ico, mem_union]
  constructor
  · rintro ⟨hx, hI, hT⟩
    by_cases h : x < r/2
    · rw [turn, if_pos h] at hT
      exact Or.inl ⟨hI.1, by linarith [hT.2]⟩
    · rw [turn, if_neg h] at hT
      exact Or.inr ⟨by linarith [hT.1], hI.2⟩
  · intro h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hr : 0 ≤ r := by linarith
      have hlt : x < r/2 := by linarith
      rw [turn, if_pos hlt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    · have hr : 0 ≤ r := by linarith
      have hge : r/2 ≤ x := by linarith
      rw [turn, if_neg (not_lt.mpr hge)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2⟩,
        ⟨by linarith, by linarith⟩⟩

theorem overlap_volume (r l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ r) :
    (volume {x : ℝ | x ∈ Ico 0 r ∧ x ∈ Ico l u ∧ turn r x ∈ Ico l u}).toReal =
      max (2*(u-l)-r) 0 := by
  rw [overlap_set r l u hl hu]
  have hd : Disjoint (Ico l (u-r/2)) (Ico (l+r/2) u) := by
    apply Set.disjoint_left.2
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [measure_union hd measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]
  rw [show u-r/2-l = u-(l+r/2) by ring]
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal']
  rcases le_total (u-(l+r/2)) 0 with h | h
  · rw [max_eq_right h, max_eq_right (show 2*(u-l)-r ≤ 0 by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (show 0 ≤ 2*(u-l)-r by linarith)]
    ring

end MatchingHalfTurn



open MeasureTheory Set
set_option autoImplicit false

namespace MatchingEndpointBridge
noncomputable def turn (r x : ℝ) : ℝ :=
  if x < r / 2 then x + r / 2 else x - r / 2

theorem turn_mem (r x : ℝ) (hx : x ∈ Ico 0 r) :
    turn r x ∈ Ico 0 r := by
  rcases hx with ⟨hx0,hxr⟩
  unfold turn
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem closed_pair_eq_half_open (r l u p v : ℝ) :
    volume {x : ℝ | x ∈ Icc 0 r ∧ x ∈ Icc l u ∧ turn r x ∈ Icc p v} =
    volume {x : ℝ | x ∈ Ico 0 r ∧ x ∈ Ico l u ∧ turn r x ∈ Ico p v} := by
  let C := {x : ℝ | x ∈ Icc 0 r ∧ x ∈ Icc l u ∧ turn r x ∈ Icc p v}
  let O := {x : ℝ | x ∈ Ico 0 r ∧ x ∈ Ico l u ∧ turn r x ∈ Ico p v}
  have hOC : O ⊆ C := by
    intro x hx
    exact ⟨⟨hx.1.1,hx.1.2.le⟩,⟨hx.2.1.1,hx.2.1.2.le⟩,
      ⟨hx.2.2.1,hx.2.2.2.le⟩⟩
  let N : Set ℝ := {r,u,v-r/2,v+r/2}
  have hn : volume N = 0 := by
    apply Set.Finite.measure_zero
    simp [N]
  have hsub : C \ O ⊆ N := by
    rintro x ⟨hx, hno⟩
    change x ∈ Icc 0 r ∧ x ∈ Icc l u ∧ turn r x ∈ Icc p v at hx
    by_cases h1 : x < r
    · by_cases h2 : x < u
      · by_cases h3 : turn r x < v
        · exact False.elim (hno ⟨⟨hx.1.1,h1⟩,⟨hx.2.1.1,h2⟩,⟨hx.2.2.1,h3⟩⟩)
        · have he : turn r x = v := le_antisymm hx.2.2.2 (le_of_not_gt h3)
          unfold turn at he
          split_ifs at he <;> simp only [N,mem_insert_iff,mem_singleton_iff]
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
          · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · have he : x = u := le_antisymm hx.2.1.2 (le_of_not_gt h2)
        simp [N,he]
    · have he : x = r := le_antisymm hx.1.2 (le_of_not_gt h1)
      simp [N,he]
  have hz : volume (C \ O) = 0 := measure_mono_null hsub hn
  have hnull : volume (C ∩ (C \ O)) = 0 :=
    measure_mono_null inter_subset_right hz
  have he : C \ (C \ O) = O := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hc,hh⟩
      by_contra ho
      exact hh ⟨hc,ho⟩
    · intro ho
      exact ⟨hOC ho, fun h => h.2 ho⟩
  change volume C = volume O
  rw [← he, measure_sdiff_null' hnull]

end MatchingEndpointBridge


open JailletLu MeasureTheory Set
open scoped BigOperators

namespace MatchingConstraints

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
variable (E : Set (A × I)) (r : I → ℝ) (n : ℕ) (f : A → I → ℝ)
variable (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord)

private noncomputable def P (i : I) (b : Option A) : Set ℝ :=
  MatchingPartition.seg (fun c => fA r f c i) (ord i) 0 b

private theorem P_eq (i : I) (b : Option A) :
    P r f ord i b = if b ∈ ord i then Ico (lo r f ord i b) (lo r f ord i b + fA r f b i) else ∅ := by
  simp [P, MatchingPartition.seg, lo]

private theorem mi_eq (i : I) (b c : Option A) :
    mi r f ord i b c =
      (volume {x : ℝ | x ∈ Ico 0 (r i) ∧ x ∈ P r f ord i b ∧
        rot (r i) x ∈ P r f ord i c}).toReal := by
  unfold mi
  rw [P_eq, P_eq, J, J]
  by_cases hb : b ∈ ord i <;> by_cases hc : c ∈ ord i <;>
    simp [hb,hc]
  exact congrArg ENNReal.toReal (MatchingEndpointBridge.closed_pair_eq_half_open _ _ _ _ _)

include hf hord in
private theorem row (i : I) (a : A) :
    ∑ b : Option A, mi r f ord i (some a) b = f a i := by
  classical
  let T := fun b : Option A => {x : ℝ | x ∈ Ico 0 (r i) ∧ x ∈ P r f ord i (some a) ∧ rot (r i) x ∈ P r f ord i b}
  have hrot : Measurable (rot (r i)) := by
    unfold rot
    exact ((measurable_id.add measurable_const).ite (measurableSet_lt measurable_id measurable_const) (measurable_id.sub measurable_const))
  have hmeas (b : Option A) : MeasurableSet (P r f ord i b) :=
    MatchingPartition.seg_measurable _ _ _ _
  have ht (b : Option A) : MeasurableSet (T b) :=
    measurableSet_Ico.inter ((hmeas _).inter (hrot (hmeas b)))
  have hd : Pairwise (fun b c : Option A => Disjoint (T b) (T c)) := by
    intro b c hbc
    apply Set.disjoint_left.2
    intro x hx hy
    exact Set.disjoint_left.mp (model_seg_pairwise_disjoint E r n f hf ord i hbc) hx.2.2 hy.2.2
  have hu : (⋃ b, T b) = P r f ord i (some a) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      exact hb.2.1
    · intro hx
      have hxR := model_seg_subset_rate E r n f hf ord hord i (some a) hx
      have hrotR : rot (r i) x ∈ Ico 0 (r i) := MatchingEndpointBridge.turn_mem _ _ hxR
      obtain ⟨b,hb⟩ := model_seg_cover_rate E r n f hf ord hord i hrotR
      exact ⟨b,hxR,hx,hb⟩
  have hvol : volume (P r f ord i (some a)) = ENNReal.ofReal (f a i) := by
    by_cases ha : some a ∈ ord i
    · exact MatchingPartition.seg_volume _ _ _ _ ha
    · have hf0 : f a i = 0 := hf.2.1 a i (fun he => ha ((hord i).2 _ |>.2 (Or.inr ⟨a,rfl,he⟩)))
      simp [P_eq, ha, hf0]
  have hsum : (∑ b : Option A, volume (T b)) = volume (P r f ord i (some a)) := by
    rw [← hu, measure_iUnion hd ht, tsum_fintype]
  have hfinite (b : Option A) : volume (T b) ≠ ⊤ := by
    apply measure_ne_top_of_subset (show T b ⊆ P r f ord i (some a) from fun x hx => hx.2.1)
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  simp only [mi_eq]
  change (∑ b : Option A, (volume (T b)).toReal) = _
  rw [← ENNReal.toReal_sum (fun b _ => hfinite b), hsum, hvol, ENNReal.toReal_ofReal (hf.1 a i)]

include hf hord in
private theorem diagonal (i : I) (a : A) :
    mi r f ord i (some a) (some a) = max (2 * f a i - r i) 0 := by
  have hr : 0 ≤ r i := (Finset.sum_nonneg (fun a _ => hf.1 a i)).trans (hf.2.2.2.1 i)
  rw [mi_eq, P_eq]
  by_cases ha : some a ∈ ord i
  · simp only [if_pos ha]
    let l := lo r f ord i (some a)
    let u := l + f a i
    change (volume {x : ℝ | x ∈ Ico 0 (r i) ∧ x ∈ Ico l u ∧ rot (r i) x ∈ Ico l u}).toReal = _
    by_cases hz : f a i = 0
    · simp [u,hz,hr]
    · have hp : 0 < f a i := lt_of_le_of_ne (hf.1 a i) (Ne.symm hz)
      have hsub : Ico l u ⊆ Ico 0 (r i) := by
        have hh : P r f ord i (some a) ⊆ Ico 0 (r i) := model_seg_subset_rate E r n f hf ord hord i (some a)
        simpa only [P_eq, if_pos ha, fA] using hh
      have hl : 0 ≤ l := (hsub ⟨le_rfl,by dsimp [u]; linarith⟩).1
      have hu : u ≤ r i := by
        by_contra! h
        have hx : max l (r i) ∈ Ico l u :=
          ⟨le_max_left _ _, max_lt (by dsimp [u]; linarith) h⟩
        exact (not_lt_of_ge (le_max_right _ _)) (hsub hx).2
      rw [show rot (r i) = MatchingHalfTurn.turn (r i) by rfl]
      rw [MatchingHalfTurn.overlap_volume _ _ _ hl hu]
      congr 1
      dsimp [u]
      ring
  · have hf0 : f a i = 0 := hf.2.1 a i (fun he => ha ((hord i).2 _ |>.2 (Or.inr ⟨a,rfl,he⟩)))
    simp [ha,hf0,max_eq_right (show -(r i) ≤ 0 by linarith)]

end MatchingConstraints


 
open MatchingConstraints
open JailletLu MeasureTheory Set
theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (a : A) :
    0 ≤ beta r f ord a ∧ beta r f ord a ≤ sA r f ord a ∧ sA r f ord a ≤ fTot f a ∧
      fTot f a ≤ 1 ∧
      fTot f a - sA r f ord a = m r f ord (some a) (some a) ∧
      (∀ i, mi r f ord i (some a) (some a) = max (2 * f a i - r i) 0) ∧
      fTot f a - sA r f ord a = ∑ i, max (2 * f a i - r i) 0 ∧
      fTot f a - sA r f ord a ≤ (1 - Real.log 2) + 1 / (n : ℝ) ∧
      (∀ b ∈ Astar a, m r f ord b (some a) ≤ fStar f b) := by
  classical
  have hm0 (b c : Option A) : 0 ≤ m r f ord b c := by
    unfold m
    exact Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hrow (u : A) : ∑ b : Option A, m r f ord (some u) b = fTot f u := by
    unfold m fTot
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => MatchingConstraints.row E r n f hf ord hord i u
  have hdiag := MatchingConstraints.diagonal E r n f hf ord hord
  have htotal : sA r f ord a + m r f ord (some a) (some a) = fTot f a := by
    unfold sA Astar
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ (some a)), hrow]
  have hn : (Astar a).Nonempty := ⟨none,Finset.mem_erase.mpr ⟨by simp,Finset.mem_univ _⟩⟩
  obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_sup' hn (fun b => m r f ord (some a) b)
  have hbeta : beta r f ord a = m r f ord (some a) b := he
  have hb0 : 0 ≤ beta r f ord a := by rw [hbeta]; exact hm0 _ _
  have hbs : beta r f ord a ≤ sA r f ord a := by
    rw [hbeta]
    exact Finset.single_le_sum (fun j _ => hm0 _ j) hb
  have hsf : sA r f ord a ≤ fTot f a := by linarith [hm0 (some a) (some a)]
  have hgap : fTot f a - sA r f ord a = m r f ord (some a) (some a) := by linarith
  have hsum : fTot f a - sA r f ord a = ∑ i, max (2 * f a i - r i) 0 := by
    rw [hgap]
    unfold m
    exact Finset.sum_congr rfl fun i _ => hdiag i a
  refine ⟨hb0,hbs,hsf,hf.2.2.1 a,hgap,fun i => hdiag i a,hsum,?_,?_⟩
  · rw [hsum]; exact hf.2.2.2.2 a
  · intro j hj
    cases j with
    | none =>
        rw [fStar, (m_symm E r hr n f hf ord hord).2 none (some a)]
        exact (Finset.single_le_sum (fun j _ => hm0 (some a) j) (Finset.mem_univ none)).trans (by rw [hrow]; exact hf.2.2.1 a)
    | some u =>
        change m r f ord (some u) (some a) ≤ fTot f u
        exact (Finset.single_le_sum (fun j _ => hm0 (some u) j) (Finset.mem_univ (some a))).trans_eq (hrow u)
