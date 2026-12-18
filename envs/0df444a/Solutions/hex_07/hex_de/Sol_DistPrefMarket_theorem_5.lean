-- Prove2me | solution 1 for DistPrefMarket.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:57:44.22352+00:00
-- url     : https://prove2.me/submissions/e6a3b8a4-12a8-4474-aa77-f2147c8c102f

import Definitions.hex_a1.hex_95.Def_DistPrefMarket_Matching
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
section Frontier
variable (M : SchoolModel Student)
lemma strictPref_irrefl (A : Finset Student) : ¬ StrictPref M A A := fun h => h.2 h.1
lemma strictPref_trans {A B C : Finset Student} (h1 : StrictPref M A B) (h2 : StrictPref M B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1.1 h2.1, fun h => h1.2 (M.pref_trans h2.1 h)⟩
lemma strictPref_of_pref_strict {A B C : Finset Student} (h1 : M.pref A B) (h2 : StrictPref M B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1 h2.1, fun h => h2.2 (M.pref_trans h h1)⟩
lemma strictPref_of_strict_pref {A B C : Finset Student} (h1 : StrictPref M A B) (h2 : M.pref B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1.1 h2, fun h => h1.2 (M.pref_trans h2 h)⟩
variable {M}
lemma frontier_subset {A X : Finset Student} (h : X ∈ frontier M A) : X ⊆ A := h.1.1
lemma frontier_card {A X : Finset Student} (h : X ∈ frontier M A) : X.card = min M.q A.card :=
  h.1.2
lemma frontier_nw {A X : Finset Student} (h : X ∈ frontier M A) : X ∈ nonwastefulSets M A := h.1
lemma frontier_not_dom {A X C : Finset Student} (h : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) : ¬ StrictPref M C X := fun h' => h.2 ⟨C, hC, h'⟩
lemma nw_card_le_q {A X : Finset Student} (h : X ∈ nonwastefulSets M A) : X.card ≤ M.q := by
  rw [h.2]; exact min_le_left _ _
lemma exists_frontier_above (A C : Finset Student) (hC : C ∈ nonwastefulSets M A) :
    ∃ X, X ∈ frontier M A ∧ M.pref X C := by
  classical
  let r : Finset Student → Finset Student → Prop := fun X Y => StrictPref M X Y
  have : IsTrans (Finset Student) r := ⟨fun a b c h1 h2 => strictPref_trans M h1 h2⟩
  have : IsIrrefl (Finset Student) r := ⟨fun a h => strictPref_irrefl M a h⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let S : Set (Finset Student) := {X | X ∈ nonwastefulSets M A ∧ M.pref X C}
  have hS : S.Nonempty := ⟨C, hC, M.pref_refl C⟩
  obtain ⟨X, ⟨hXnw, hXC⟩, hmin⟩ := wf.has_min S hS
  refine ⟨X, ⟨hXnw, ?_⟩, hXC⟩
  rintro ⟨D, hD, hDX⟩
  exact hmin D ⟨hD, M.pref_trans hDX.1 hXC⟩ hDX
lemma nw_nonempty (A : Finset Student) : ∃ C, C ∈ nonwastefulSets M A := by
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := A) (n := min M.q A.card)
    (min_le_right _ _)
  exact ⟨t, ht, htc⟩
lemma frontier_nonempty (A : Finset Student) : ∃ X, X ∈ frontier M A := by
  obtain ⟨C, hC⟩ := nw_nonempty (M := M) A
  obtain ⟨X, hX, -⟩ := exists_frontier_above A C hC
  exact ⟨X, hX⟩
lemma mem_frontier_of_pref {A X C : Finset Student} (hX : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) (hCX : M.pref C X) : C ∈ frontier M A := by
  refine ⟨hC, ?_⟩
  rintro ⟨D, hD, hDC⟩
  exact frontier_not_dom hX hD (strictPref_of_strict_pref M hDC hCX)
lemma nw_eq_self_of_card_le {A C : Finset Student} (hC : C ∈ nonwastefulSets M A)
    (hA : A.card ≤ M.q) : C = A := by
  apply Finset.eq_of_subset_of_card_le hC.1
  rw [hC.2, min_eq_right hA]
lemma nw_card_eq_q {A C : Finset Student} (hC : C ∈ nonwastefulSets M A) (hA : M.q < A.card) :
    C.card = M.q := by
  rw [hC.2, min_eq_left hA.le]
lemma frontier_pref (hub : HasUpperBound M) {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) : M.pref X Y := by
  by_cases hA : A.card ≤ M.q
  · rw [nw_eq_self_of_card_le hX.1 hA, nw_eq_self_of_card_le hY.1 hA]; exact M.pref_refl A
  push Not at hA
  have hXq := nw_card_eq_q hX.1 hA
  have hYq := nw_card_eq_q hY.1 hA
  by_contra hXY
  by_cases hYX : M.pref Y X
  · exact frontier_not_dom hX hY.1 ⟨hYX, hXY⟩
  obtain ⟨C, hC, hC'⟩ := hub X Y hXq hYq ⟨hXY, hYX⟩
  have hCA : C ∈ nonwastefulSets M A := by
    refine ⟨hC.1.trans (Finset.union_subset hX.1.1 hY.1.1), ?_⟩
    rw [hC.2, min_eq_left, min_eq_left hA.le]
    rw [← hXq]; exact Finset.card_le_card Finset.subset_union_left
  rcases hC' with h | h
  · exact frontier_not_dom hX hCA h
  · exact frontier_not_dom hY hCA h
lemma frontier_indiff (hub : HasUpperBound M) {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) : Indifferent M X Y :=
  ⟨frontier_pref hub hX hY, frontier_pref hub hY hX⟩
lemma frontier_pref_nw (hub : HasUpperBound M) {A X C : Finset Student} (hX : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) : M.pref X C := by
  obtain ⟨Y, hY, hYC⟩ := exists_frontier_above A C hC
  exact M.pref_trans (frontier_pref hub hX hY) hYC
lemma strictPref_of_not_frontier (hub : HasUpperBound M) {A X C : Finset Student}
    (hX : X ∈ frontier M A) (hC : C ∈ nonwastefulSets M A) (hCf : C ∉ frontier M A) :
    StrictPref M X C :=
  ⟨frontier_pref_nw hub hX hC, fun h => hCf (mem_frontier_of_pref hX hC h)⟩
lemma mem_frontier_iff (hub : HasUpperBound M) {A X C : Finset Student} (hX : X ∈ frontier M A) :
    C ∈ frontier M A ↔ C ∈ nonwastefulSets M A ∧ M.pref C X :=
  ⟨fun h => ⟨h.1, frontier_pref hub h hX⟩, fun h => mem_frontier_of_pref hX h.1 h.2⟩
lemma frontier_of_subset {A B X : Finset Student} (hX : X ∈ frontier M A) (hXB : X ⊆ B)
    (hBA : B ⊆ A) : X ∈ frontier M B := by
  have hcard : X.card = min M.q B.card := by
    rw [hX.1.2]
    by_cases hA : A.card ≤ M.q
    · have := nw_eq_self_of_card_le hX.1 hA
      subst this
      rw [Finset.Subset.antisymm hBA hXB]
    · push Not at hA
      rw [min_eq_left hA.le, min_eq_left]
      rw [← nw_card_eq_q hX.1 hA]; exact Finset.card_le_card hXB
  refine ⟨⟨hXB, hcard⟩, ?_⟩
  rintro ⟨C, hC, hCX⟩
  refine frontier_not_dom hX ⟨hC.1.trans hBA, ?_⟩ hCX
  rw [hC.2, ← hcard, hX.1.2]
lemma frontier_card_eq {A X Y : Finset Student} (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) :
    X.card = Y.card := by rw [hX.1.2, hY.1.2]
lemma frontier_eq_of_card_le {A X : Finset Student} (hX : X ∈ frontier M A) (hA : A.card ≤ M.q) :
    X = A := nw_eq_self_of_card_le hX.1 hA
lemma swap_card {X : Finset Student} {a b : Student} (ha : a ∈ X) (hb : b ∉ X) :
    (insert b (X.erase a)).card = X.card := by
  rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha]
  have : 0 < X.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega
lemma swap_nw {A X : Finset Student} (hX : X ∈ nonwastefulSets M A) {a b : Student} (ha : a ∈ X)
    (hb : b ∉ X) (hbA : b ∈ A) : insert b (X.erase a) ∈ nonwastefulSets M A := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbA
    · exact hX.1 (Finset.mem_of_mem_erase hx)
  · rw [swap_card ha hb, hX.2]
lemma card_gt_of_frontier_ne {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) (hne : X ≠ Y) : M.q < A.card := by
  by_contra h
  push Not at h
  exact hne ((frontier_eq_of_card_le hX h).trans (frontier_eq_of_card_le hY h).symm)
end Frontier
section Exchange
variable {M : SchoolModel Student}
lemma maximizer_hyp_of_frontier (hub : HasUpperBound M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) (hA : M.q < A.card) :
    ∀ C, C ∈ nonwastefulSets M (X ∪ Y) → M.pref X C ∧ M.pref Y C := by
  intro C hC
  have hXq := nw_card_eq_q hX.1 hA
  have hCA : C ∈ nonwastefulSets M A := by
    refine ⟨hC.1.trans (Finset.union_subset hX.1.1 hY.1.1), ?_⟩
    rw [hC.2, min_eq_left, min_eq_left hA.le]
    rw [← hXq]; exact Finset.card_le_card Finset.subset_union_left
  exact ⟨frontier_pref_nw hub hX hCA, frontier_pref_nw hub hY hCA⟩
lemma frontier_max_swap (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) (hne : X ≠ Y) :
    ∃ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ frontier M A ∧
      insert a (Y.erase b) ∈ frontier M A := by
  have hA := card_gt_of_frontier_ne hX hY hne
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hmax X Y hne (nw_card_eq_q hX.1 hA) (nw_card_eq_q hY.1 hA)
    (maximizer_hyp_of_frontier hub hX hY hA)
  rw [Finset.mem_sdiff] at ha hb
  refine ⟨a, Finset.mem_sdiff.mpr ha, b, Finset.mem_sdiff.mpr hb, ?_, ?_⟩
  · exact mem_frontier_of_pref hX (swap_nw hX.1 ha.1 hb.2 (hY.1.1 hb.1)) h1.1
  · exact mem_frontier_of_pref hY (swap_nw hY.1 hb.1 ha.2 (hX.1.1 ha.1)) h2.1
lemma exch_left (hub : HasUpperBound M) (hmax : HasMaximizer M) {A : Finset Student} :
    ∀ (n : ℕ) (X Y : Finset Student), (X \ Y).card = n → X ∈ frontier M A → Y ∈ frontier M A →
      ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, insert y (X.erase x) ∈ frontier M A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY x hx
  have hne : X ≠ Y := by rintro rfl; simp at hx
  obtain ⟨a, ha, b, hb, h1, h2⟩ := frontier_max_swap hub hmax hX hY hne
  rw [Finset.mem_sdiff] at ha hb hx
  by_cases hax : a = x
  · subst hax; exact ⟨b, Finset.mem_sdiff.mpr hb, h1⟩
  set Y' := insert a (Y.erase b) with hY'
  have hx' : x ∈ X \ Y' := by
    rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase]
    exact ⟨hx.1, by rintro (h | ⟨_, h⟩); exact hax h.symm; exact hx.2 h⟩
  have hsub : X \ Y' ⊆ (X \ Y).erase a := by
    intro z hz
    rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨fun h => hz.2 (Or.inl h), hz.1, fun h => hz.2 (Or.inr ⟨?_, h⟩)⟩
    rintro rfl; exact hb.2 hz.1
  have hlt : (X \ Y').card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)] at this
    have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ha⟩
    omega
  obtain ⟨y, hy, hyF⟩ := ih _ hlt X Y' rfl hX h2 x hx'
  refine ⟨y, ?_, hyF⟩
  rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase] at hy
  rw [Finset.mem_sdiff]
  rcases hy.1 with h | h
  · exact absurd (h ▸ ha.1) hy.2
  · exact ⟨h.2, hy.2⟩
lemma exch_right (hub : HasUpperBound M) (hmax : HasMaximizer M) {A : Finset Student} :
    ∀ (n : ℕ) (X Y : Finset Student), (X \ Y).card = n → X ∈ frontier M A → Y ∈ frontier M A →
      ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, insert x (Y.erase y) ∈ frontier M A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY x hx
  have hne : X ≠ Y := by rintro rfl; simp at hx
  obtain ⟨a, ha, b, hb, h1, h2⟩ := frontier_max_swap hub hmax hX hY hne
  rw [Finset.mem_sdiff] at ha hb hx
  by_cases hax : a = x
  · subst hax; exact ⟨b, Finset.mem_sdiff.mpr hb, h2⟩
  set X' := insert b (X.erase a) with hX'
  have hx' : x ∈ X' \ Y := by
    rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase]
    exact ⟨Or.inr ⟨fun h => hax h.symm, hx.1⟩, hx.2⟩
  have hsub : X' \ Y ⊆ (X \ Y).erase a := by
    intro z hz
    rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    rcases hz.1 with h | h
    · exact absurd (h ▸ hb.1) hz.2
    · exact ⟨h.1, h.2, hz.2⟩
  have hlt : (X' \ Y).card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)] at this
    have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ha⟩
    omega
  obtain ⟨y, hy, hyF⟩ := ih _ hlt X' Y rfl h1 hY x hx'
  refine ⟨y, ?_, hyF⟩
  rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase] at hy
  rw [Finset.mem_sdiff]
  refine ⟨hy.1, fun hyX => hy.2 (Or.inr ⟨?_, hyX⟩)⟩
  rintro rfl; exact ha.2 hy.1
lemma exch_left' (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) {x : Student} (hx : x ∈ X \ Y) :
    ∃ y ∈ Y \ X, insert y (X.erase x) ∈ frontier M A :=
  exch_left hub hmax _ X Y rfl hX hY x hx
lemma exch_right' (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) {x : Student} (hx : x ∈ X \ Y) :
    ∃ y ∈ Y \ X, insert x (Y.erase y) ∈ frontier M A :=
  exch_right hub hmax _ X Y rfl hX hY x hx
end Exchange
end DistPrefMarket
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
def plt (π : LinearOrder Student) (a b : Student) : Prop := letI := π; a < b
lemma plt_irrefl (π : LinearOrder Student) (a : Student) : ¬ plt π a a := by
  letI := π; exact lt_irrefl a
lemma plt_trans (π : LinearOrder Student) {a b c : Student} (h1 : plt π a b) (h2 : plt π b c) :
    plt π a c := by
  letI := π; exact lt_trans (α := Student) h1 h2
lemma plt_asymm (π : LinearOrder Student) {a b : Student} (h1 : plt π a b) : ¬ plt π b a := by
  letI := π; exact lt_asymm (α := Student) h1
lemma plt_total (π : LinearOrder Student) {a b : Student} (h : a ≠ b) : plt π a b ∨ plt π b a := by
  letI := π; exact lt_or_gt_of_ne (α := Student) h
lemma priorityAbove_iff (π : LinearOrder Student) (a b : Student) :
    PriorityAbove π a b ↔ a = b ∨ plt π a b := Iff.rfl
noncomputable def before (π : LinearOrder Student) (G : Finset Student) (x : Student) :
    Finset Student := by
  classical exact G.filter (fun y => plt π y x)
@[simp] lemma mem_before {π : LinearOrder Student} {G : Finset Student} {x y : Student} :
    y ∈ before π G x ↔ y ∈ G ∧ plt π y x := by
  unfold before; simp
lemma before_subset (π : LinearOrder Student) (G : Finset Student) (x : Student) :
    before π G x ⊆ G := fun y hy => (mem_before.mp hy).1
lemma mem_priorityList {π : LinearOrder Student} {A : Finset Student} {x : Student} :
    x ∈ priorityList π A ↔ x ∈ A := by
  unfold priorityList; exact Finset.mem_sort _
lemma priorityList_pairwise (π : LinearOrder Student) (A : Finset Student) :
    (priorityList π A).Pairwise (plt π) := by
  letI := π
  have h1 := Finset.pairwise_sort A (fun a b : Student => a ≤ b)
  have h2 := Finset.sort_nodup A (fun a b : Student => a ≤ b)
  unfold priorityList
  exact (h1.and h2).imp (fun {_ _} h => lt_of_le_of_ne h.1 h.2)
variable (M : SchoolModel Student)
def Indep (A B : Finset Student) : Prop := ∃ F, F ∈ frontier M A ∧ B ⊆ F
lemma greedyStep_pos {A B : Finset Student} {s : Student} (h : Indep M A (insert s B)) :
    greedyStep M A B s = insert s B := by
  unfold greedyStep; exact if_pos h
lemma greedyStep_neg {A B : Finset Student} {s : Student} (h : ¬ Indep M A (insert s B)) :
    greedyStep M A B s = B := by
  unfold greedyStep; exact if_neg h
lemma fold_spec (π : LinearOrder Student) (A : Finset Student) :
    ∀ (l : List Student) (B0 : Finset Student), l.Pairwise (plt π) →
      (∀ b ∈ B0, ∀ x ∈ l, plt π b x) →
      (l.foldl (greedyStep M A) B0 ⊆ B0 ∪ l.toFinset) ∧ B0 ⊆ l.foldl (greedyStep M A) B0 ∧
      ∀ x ∈ l, (x ∈ l.foldl (greedyStep M A) B0 ↔
        Indep M A (insert x (before π (l.foldl (greedyStep M A) B0) x))) := by
  intro l
  induction l with
  | nil =>
    intro B0 _ _
    simp
  | cons x t ih =>
    intro B0 hP hB0
    rw [List.pairwise_cons] at hP
    set B1 := greedyStep M A B0 x with hB1
    have hB1sub : B1 ⊆ insert x B0 := by
      by_cases hQ : Indep M A (insert x B0)
      · rw [hB1, greedyStep_pos M hQ]
      · rw [hB1, greedyStep_neg M hQ]; exact Finset.subset_insert _ _
    have hB0B1 : B0 ⊆ B1 := by
      by_cases hQ : Indep M A (insert x B0)
      · rw [hB1, greedyStep_pos M hQ]; exact Finset.subset_insert _ _
      · rw [hB1, greedyStep_neg M hQ]
    have hB1t : ∀ b ∈ B1, ∀ y ∈ t, plt π b y := by
      intro b hb y hy
      rcases Finset.mem_insert.mp (hB1sub hb) with rfl | hb
      · exact hP.1 y hy
      · exact hB0 b hb y (List.mem_cons_of_mem _ hy)
    obtain ⟨ih1, ih2, ih3⟩ := ih B1 hP.2 hB1t
    simp only [List.foldl_cons]
    have hxt : x ∉ t := fun h => plt_irrefl π x (hP.1 x h)
    refine ⟨?_, hB0B1.trans ih2, ?_⟩
    · intro z hz
      have := ih1 hz
      rw [Finset.mem_union] at this ⊢
      rcases this with h | h
      · rcases Finset.mem_insert.mp (hB1sub h) with rfl | h
        · right; simp
        · left; exact h
      · right; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at h ⊢
        exact Or.inr h
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have hbef : before π (t.foldl (greedyStep M A) B1) y = B0 := by
          ext z
          rw [mem_before]
          constructor
          · rintro ⟨hz, hzy⟩
            rcases Finset.mem_union.mp (ih1 hz) with h | h
            · rcases Finset.mem_insert.mp (hB1sub h) with rfl | h
              · exact absurd hzy (plt_irrefl π _)
              · exact h
            · exact absurd hzy (plt_asymm π (hP.1 z (List.mem_toFinset.mp h)))
          · intro hz
            exact ⟨ih2 (hB0B1 hz), hB0 z hz y (List.mem_cons_self)⟩
        rw [hbef]
        have hyB0 : y ∉ B0 := fun h => plt_irrefl π y (hB0 y h y List.mem_cons_self)
        constructor
        · intro hyR
          rcases Finset.mem_union.mp (ih1 hyR) with h | h
          · by_contra hQ
            rw [hB1, greedyStep_neg M hQ] at h
            exact hyB0 h
          · exact absurd (List.mem_toFinset.mp h) hxt
        · intro hQ
          apply ih2
          rw [hB1, greedyStep_pos M hQ]
          exact Finset.mem_insert_self _ _
      · exact ih3 y hy
lemma fold_indep (A : Finset Student) :
    ∀ (l : List Student) (B0 : Finset Student), Indep M A B0 →
      Indep M A (l.foldl (greedyStep M A) B0) := by
  intro l
  induction l with
  | nil => intro B0 h; exact h
  | cons x t ih =>
    intro B0 h
    simp only [List.foldl_cons]
    apply ih
    by_cases hQ : Indep M A (insert x B0)
    · rw [greedyStep_pos M hQ]; exact hQ
    · rw [greedyStep_neg M hQ]; exact h
variable {M}
lemma dc_subset (π : LinearOrder Student) (A : Finset Student) :
    distributionalChoice M π A ⊆ A := by
  have := (fold_spec M π A (priorityList π A) ∅ (priorityList_pairwise π A) (by simp)).1
  intro x hx
  have := this hx
  simp only [Finset.empty_union, List.mem_toFinset] at this
  exact mem_priorityList.mp this
lemma mem_dc_iff (π : LinearOrder Student) (A : Finset Student) {x : Student} (hx : x ∈ A) :
    x ∈ distributionalChoice M π A ↔
      Indep M A (insert x (before π (distributionalChoice M π A) x)) :=
  (fold_spec M π A (priorityList π A) ∅ (priorityList_pairwise π A) (by simp)).2.2 x
    (mem_priorityList.mpr hx)
lemma dc_indep (π : LinearOrder Student) (A : Finset Student) :
    Indep M A (distributionalChoice M π A) := by
  obtain ⟨F, hF⟩ := frontier_nonempty (M := M) A
  exact fold_indep M A _ ∅ ⟨F, hF, Finset.empty_subset _⟩
lemma dc_mem_frontier (π : LinearOrder Student) (A : Finset Student) :
    distributionalChoice M π A ∈ frontier M A := by
  obtain ⟨F, hF, hGF⟩ := dc_indep (M := M) π A
  suffices hFG : F ⊆ distributionalChoice M π A by
    rw [Finset.Subset.antisymm hGF hFG]; exact hF
  intro x hxF
  rw [mem_dc_iff π A (frontier_subset hF hxF)]
  refine ⟨F, hF, Finset.insert_subset hxF ((before_subset _ _ _).trans hGF)⟩
lemma dc_card (π : LinearOrder Student) (A : Finset Student) :
    (distributionalChoice M π A).card = min M.q A.card :=
  frontier_card (dc_mem_frontier π A)
lemma dc_isChoiceRule (π : LinearOrder Student) : IsChoiceRule M (distributionalChoice M π) :=
  fun A => ⟨dc_subset π A, by rw [dc_card]; exact min_le_left _ _⟩
lemma dc_nonWasteful (π : LinearOrder Student) : NonWasteful M (distributionalChoice M π) :=
  fun A => dc_card π A
lemma distMax_of_frontier {Ch : ChoiceRule Student} (h : ∀ A, Ch A ∈ frontier M A) :
    DistributionallyMaximal M Ch := by
  intro A B hBA hcard hB
  exact frontier_not_dom (h A) ⟨hBA, by rw [hcard]; exact (h A).1.2⟩ hB
lemma frontier_of_nw_dm {Ch : ChoiceRule Student} (hnw : NonWasteful M Ch)
    (hdm : DistributionallyMaximal M Ch) (hCh : IsChoiceRule M Ch) (A : Finset Student) :
    Ch A ∈ frontier M A := by
  refine ⟨⟨(hCh A).1, hnw A⟩, ?_⟩
  rintro ⟨C, hC, hCA⟩
  exact hdm A C hC.1 (by rw [hC.2, hnw A]) hCA
lemma dc_distMax (π : LinearOrder Student) : DistributionallyMaximal M (distributionalChoice M π) :=
  distMax_of_frontier (dc_mem_frontier π)
lemma prefix_subset_dc (π : LinearOrder Student) {A K F : Finset Student} (hKA : K ⊆ A)
    (hpre : ∀ k ∈ K, ∀ a ∈ A, plt π a k → a ∈ K) (hF : F ∈ frontier M A) (hKF : K ⊆ F) :
    K ⊆ distributionalChoice M π A := by
  intro k hk
  rw [mem_dc_iff π A (hKA hk)]
  refine ⟨F, hF, Finset.insert_subset (hKF hk) ?_⟩
  intro z hz
  rw [mem_before] at hz
  exact hKF (hpre k hk z (dc_subset π A hz.1) hz.2)
lemma dc_plt_of_swap (π : LinearOrder Student) {A : Finset Student} {s s' : Student}
    (hs : s ∈ distributionalChoice M π A) (hs' : s' ∈ A \ distributionalChoice M π A)
    (hF : Indep M A (insert s' ((distributionalChoice M π A).erase s))) : plt π s s' := by
  set G := distributionalChoice M π A
  rw [Finset.mem_sdiff] at hs'
  have hne : s ≠ s' := by rintro rfl; exact hs'.2 hs
  rcases plt_total π hne with h | h
  · exact h
  exfalso
  apply hs'.2
  rw [mem_dc_iff π A hs'.1]
  obtain ⟨F, hF, hYF⟩ := hF
  refine ⟨F, hF, (Finset.insert_subset_insert _ ?_).trans hYF⟩
  intro z hz
  rw [mem_before] at hz
  rw [Finset.mem_erase]
  refine ⟨?_, hz.1⟩
  rintro rfl; exact plt_asymm π h hz.2
lemma dc_fje (π : LinearOrder Student) : FreeOfJustifiedEnvy M π (distributionalChoice M π) := by
  intro A s s' hs hs' hpref
  right
  apply dc_plt_of_swap π hs hs'
  have hG := dc_mem_frontier (M := M) π A
  rw [Finset.mem_sdiff] at hs'
  refine ⟨_, mem_frontier_of_pref hG (swap_nw hG.1 hs hs'.2 hs'.1) hpref, le_rfl⟩
lemma not_mem_minimal (π : LinearOrder Student) {A Y : Finset Student} (hY : Indep M A Y)
    {x : Student} (hxA : x ∈ A) (hxY : x ∈ Y)
    (hmin : ∀ z ∈ distributionalChoice M π A, plt π z x → z ∈ Y) :
    x ∈ distributionalChoice M π A := by
  rw [mem_dc_iff π A hxA]
  obtain ⟨F, hF, hYF⟩ := hY
  refine ⟨F, hF, Finset.insert_subset (hYF hxY) ?_⟩
  intro z hz
  rw [mem_before] at hz
  exact hYF (hmin z hz.1 hz.2)
lemma indep_of_frontier {A Y : Finset Student} (hY : Y ∈ frontier M A) : Indep M A Y :=
  ⟨Y, hY, le_rfl⟩
lemma exists_plt_min (π : LinearOrder Student) (D : Finset Student) (hD : D.Nonempty) :
    ∃ x ∈ D, ∀ z ∈ D, ¬ plt π z x := by
  letI := π
  refine ⟨D.min' hD, D.min'_mem hD, fun z hz h => ?_⟩
  exact not_lt.mpr (D.min'_le z hz) h
lemma eq_dc_of_frontier_fje (hub : HasUpperBound M) (hmax : HasMaximizer M)
    (π : LinearOrder Student) {A X : Finset Student} (hX : X ∈ frontier M A)
    (hfje : ∀ s ∈ X, ∀ s' ∈ A \ X, M.pref (insert s' (X.erase s)) X → PriorityAbove π s s') :
    X = distributionalChoice M π A := by
  set G := distributionalChoice M π A with hGdef
  have hG := dc_mem_frontier (M := M) π A
  by_contra hne
  have hD : (X \ G ∪ G \ X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨x, hxD, hxmin⟩ := exists_plt_min π _ hD
  rcases Finset.mem_union.mp hxD with hx | hx
  · rw [Finset.mem_sdiff] at hx
    apply hx.2
    refine not_mem_minimal π (indep_of_frontier hX) (frontier_subset hX hx.1) hx.1 ?_
    intro z hz hzx
    by_contra hzX
    exact hxmin z (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzX⟩)) hzx
  · obtain ⟨y, hy, hyF⟩ := exch_right' hub hmax hG hX hx
    rw [Finset.mem_sdiff] at hx hy
    have hpref : M.pref (insert x (X.erase y)) X := frontier_pref hub hyF hX
    rcases hfje y hy.1 x (Finset.mem_sdiff.mpr ⟨frontier_subset hG hx.1, hx.2⟩) hpref with h | h
    · exact hx.2 (h ▸ hy.1)
    · exact hxmin y (Finset.mem_union_left _ (Finset.mem_sdiff.mpr hy)) h
end DistPrefMarket
namespace DistPrefMarket.MatroidBridge
variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false
def BaseFamily (𝓑 : Set (Finset α)) : Prop :=
  (∃ X, X ∈ 𝓑) ∧ ∀ X, X ∈ 𝓑 → ∀ Y, Y ∈ 𝓑 → ∀ e ∈ X \ Y, ∃ f ∈ Y \ X, insert f (X.erase e) ∈ 𝓑
def SetBase (𝓑 : Set (Finset α)) (B : Set α) : Prop := ∃ X ∈ 𝓑, (X : Set α) = B
lemma setBase_exchange {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) :
    Matroid.ExchangeProperty (SetBase 𝓑) := by
  rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ a ha
  have ha' : a ∈ X \ Y := by simpa using ha
  obtain ⟨f, hf, hfB⟩ := h.2 X hX Y hY a ha'
  refine ⟨f, by simpa using hf, insert f (X.erase a), hfB, ?_⟩
  ext x; simp [and_comm]
noncomputable def toMatroid {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) : Matroid α :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ (SetBase 𝓑)
    (by obtain ⟨X, hX⟩ := h.1; exact ⟨_, X, hX, rfl⟩) (setBase_exchange h)
    (fun _ _ => Set.subset_univ _)
lemma toMatroid_E {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) : (toMatroid h).E = Set.univ := rfl
lemma toMatroid_isBase {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (B : Set α) :
    (toMatroid h).IsBase B ↔ SetBase 𝓑 B := Iff.rfl
lemma isBase_coe_iff {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (X : Finset α) :
    (toMatroid h).IsBase (X : Set α) ↔ X ∈ 𝓑 := by
  rw [toMatroid_isBase]
  constructor
  · rintro ⟨W, hW, hWX⟩
    rw [Finset.coe_inj] at hWX; rwa [← hWX]
  · intro hX; exact ⟨X, hX, rfl⟩
lemma indep_coe_iff {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (I : Finset α) :
    (toMatroid h).Indep (I : Set α) ↔ ∃ B ∈ 𝓑, I ⊆ B := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B, ⟨X, hX, rfl⟩, hIB⟩
    exact ⟨X, hX, by simpa using hIB⟩
  · rintro ⟨B, hB, hIB⟩
    exact ⟨B, ⟨B, hB, rfl⟩, by simpa using hIB⟩
theorem symm_exchange {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) {X Y : Finset α}
    (hX : X ∈ 𝓑) (hY : Y ∈ 𝓑) {e : α} (he : e ∈ X \ Y) :
    ∃ f ∈ Y \ X, insert f (X.erase e) ∈ 𝓑 ∧ insert e (Y.erase f) ∈ 𝓑 := by
  set M := toMatroid h with hM
  have hXb : M.IsBase (X : Set α) := (isBase_coe_iff h X).2 hX
  have hYb : M.IsBase (Y : Set α) := (isBase_coe_iff h Y).2 hY
  have heX : e ∈ X := (Finset.mem_sdiff.1 he).1
  have heY : e ∉ Y := (Finset.mem_sdiff.1 he).2
  have heX' : e ∈ (X : Set α) := by simpa using heX
  have heY' : e ∉ (Y : Set α) := by simpa using heY
  have hEuniv : ∀ x : α, x ∈ M.E := fun x => by rw [hM, toMatroid_E]; trivial
  have heclY : e ∈ M.closure (Y : Set α) := by rw [hYb.closure_eq]; exact hEuniv e
  have hC := hYb.indep.fundCircuit_isCircuit heclY heY'
  have hK := Matroid.fundCocircuit_isCocircuit heX' hXb
  have hne : (M.fundCircuit e (Y : Set α) ∩ M.fundCocircuit e (X : Set α)).Nonempty :=
    ⟨e, M.mem_fundCircuit e _, M.mem_fundCocircuit e _⟩
  obtain ⟨f, ⟨hfC, hfK⟩, hfe⟩ := (hC.isCocircuit_inter_nontrivial hK hne).exists_ne e
  have hfY : f ∈ (Y : Set α) := by
    have := M.fundCircuit_subset_insert e (Y : Set α) hfC
    rcases this with h1 | h1
    · exact absurd h1 hfe
    · exact h1
  have hfX : f ∉ (X : Set α) := by
    have := M.fundCocircuit_subset_insert_compl e (X : Set α) hfK
    rcases this with h1 | h1
    · exact absurd h1 hfe
    · exact h1.2
  have hind2 : M.Indep (insert e (Y : Set α) \ {f}) :=
    (hYb.indep.mem_fundCircuit_iff heclY heY').1 hfC
  have hb2 := hYb.exchange_isBase_of_indep' hfY heY' hind2
  have hfclX : f ∈ M.closure (X : Set α) := by rw [hXb.closure_eq]; exact hEuniv f
  have h1 : e ∈ M.fundCircuit f (X : Set α) :=
    (hXb.mem_fundCocircuit_iff_mem_fundCircuit (e := f) (f := e)).1 hfK
  have hind1 : M.Indep (insert f (X : Set α) \ {e}) :=
    (hXb.indep.mem_fundCircuit_iff hfclX hfX).1 h1
  have hb1 := hXb.exchange_isBase_of_indep' heX' hfX hind1
  refine ⟨f, Finset.mem_sdiff.2 ⟨by simpa using hfY, by simpa using hfX⟩, ?_, ?_⟩
  · rw [← isBase_coe_iff h]
    convert hb1 using 1
    ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨Or.inl rfl, fun h4 => hfe h4⟩
      · exact ⟨Or.inr h2, h3⟩
    · rintro ⟨rfl | h3, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h2⟩
  · rw [← isBase_coe_iff h]
    convert hb2 using 1
    ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨Or.inl rfl, fun h4 => hfe h4.symm⟩
      · exact ⟨Or.inr h2, h3⟩
    · rintro ⟨rfl | h3, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h2⟩
theorem closure_claim {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) {J : Finset α} {s : α}
    (hs : s ∉ J) (hJs : insert s J ∈ 𝓑) {I : Finset α} (hI : ∃ B ∈ 𝓑, I ⊆ B)
    (hIs : ¬ ∃ B ∈ 𝓑, insert s I ⊆ B) : ∃ y ∈ I, y ∉ J ∧ insert y J ∈ 𝓑 := by
  set M := toMatroid h with hM
  have hEuniv : ∀ x : α, x ∈ M.E := fun x => by rw [hM, toMatroid_E]; trivial
  by_contra hno
  push Not at hno
  have hJsb : M.IsBase ((insert s J : Finset α) : Set α) := (isBase_coe_iff h _).2 hJs
  have hJsb' : M.IsBase (insert s (J : Set α)) := by simpa using hJsb
  have hJi : M.Indep (J : Set α) := hJsb'.indep.subset (Set.subset_insert _ _)
  have hIi : M.Indep (I : Set α) := (indep_coe_iff h I).2 hI
  have hs' : s ∉ (J : Set α) := by simpa using hs
  have hIcl : (I : Set α) ⊆ M.closure (J : Set α) := by
    intro y hy
    have hyI : y ∈ I := by simpa using hy
    by_cases hyJ : y ∈ J
    · exact M.subset_closure _ (fun x hx => hEuniv x) (by simpa using hyJ)
    · by_contra hycl
      have hyJ' : y ∉ (J : Set α) := by simpa using hyJ
      have hind : M.Indep (insert y (J : Set α)) :=
        (hJi.notMem_closure_iff_of_notMem hyJ' (hEuniv y)).1 hycl
      have hb := Matroid.insert_isBase_of_insert_indep hs' hyJ' hJsb' hind
      have hb' : M.IsBase ((insert y J : Finset α) : Set α) := by simpa using hb
      exact hno y hyI hyJ ((isBase_coe_iff h _).1 hb')
  have hsI : s ∉ I := by
    intro hsI
    obtain ⟨B, hB, hIB⟩ := hI
    exact hIs ⟨B, hB, by rw [Finset.insert_eq_of_mem hsI]; exact hIB⟩
  have hsI' : s ∉ (I : Set α) := by simpa using hsI
  have hscl : s ∈ M.closure (I : Set α) := by
    by_contra hn
    have hind : M.Indep (insert s (I : Set α)) :=
      (hIi.notMem_closure_iff_of_notMem hsI' (hEuniv s)).1 hn
    have hind' : M.Indep ((insert s I : Finset α) : Set α) := by simpa using hind
    exact hIs ((indep_coe_iff h _).1 hind')
  have hsJ : s ∈ M.closure (J : Set α) :=
    M.closure_subset_closure_of_subset_closure hIcl hscl
  have hnot : s ∉ M.closure (J : Set α) :=
    (hJi.notMem_closure_iff_of_notMem hs' (hEuniv s)).2 hJsb'.indep
  exact hnot hsJ
end DistPrefMarket.MatroidBridge
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
lemma blockKey_injective (blk : Student → ℕ) :
    Function.Injective (fun x : Student =>
      blk x * Fintype.card Student + (Fintype.equivFin Student x : ℕ)) := by
  intro a b h
  simp only at h
  have hN : ∀ x : Student, (Fintype.equivFin Student x : ℕ) < Fintype.card Student :=
    fun x => (Fintype.equivFin Student x).isLt
  have h1 : (blk a * Fintype.card Student + (Fintype.equivFin Student a : ℕ)) %
      Fintype.card Student = (Fintype.equivFin Student a : ℕ) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hN a)]
  have h2 : (blk b * Fintype.card Student + (Fintype.equivFin Student b : ℕ)) %
      Fintype.card Student = (Fintype.equivFin Student b : ℕ) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hN b)]
  rw [h] at h1
  rw [h1] at h2
  exact (Fintype.equivFin Student).injective (Fin.ext h2)
noncomputable def blockOrder (blk : Student → ℕ) : LinearOrder Student :=
  LinearOrder.lift' _ (blockKey_injective blk)
lemma blockOrder_plt_iff (blk : Student → ℕ) (a b : Student) :
    plt (blockOrder blk) a b ↔
      blk a * Fintype.card Student + (Fintype.equivFin Student a : ℕ) <
        blk b * Fintype.card Student + (Fintype.equivFin Student b : ℕ) := Iff.rfl
lemma blockOrder_plt (blk : Student → ℕ) {a b : Student} (h : blk a < blk b) :
    plt (blockOrder blk) a b := by
  rw [blockOrder_plt_iff]
  have hN : ∀ x : Student, (Fintype.equivFin Student x : ℕ) < Fintype.card Student :=
    fun x => (Fintype.equivFin Student x).isLt
  have := hN a
  have h2 : (blk a + 1) * Fintype.card Student ≤ blk b * Fintype.card Student :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at h2
  omega
lemma blockOrder_le (blk : Student → ℕ) {a b : Student} (h : plt (blockOrder blk) a b) :
    blk a ≤ blk b := by
  by_contra h'
  push Not at h'
  exact plt_asymm _ h (blockOrder_plt blk h')
variable {M : SchoolModel Student}
theorem dc_isUnique (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student) :
    IsUniqueAxiomaticChoice M π (distributionalChoice M π) := by
  refine ⟨dc_isChoiceRule π, dc_nonWasteful π, dc_distMax π, dc_fje π, ?_⟩
  intro Ch hCh hnw hdm hfje
  funext A
  exact eq_dc_of_frontier_fje hub hmax π (frontier_of_nw_dm hnw hdm hCh A)
    (fun s hs s' hs' hp => hfje A s s' hs hs' hp)
lemma swap_count_le (π : LinearOrder Student) {Y : Finset Student} {x y : Student} (hy : y ∈ Y)
    (hx : x ∉ Y) (hxy : plt π x y) (z : Student) :
    priorityUpperCount π Y z ≤ priorityUpperCount π (insert x (Y.erase y)) z := by
  unfold priorityUpperCount
  letI := π
  have hYe : Y = insert y (Y.erase y) := (Finset.insert_erase hy).symm
  have hxe : x ∉ Y.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  have hye : y ∉ Y.erase y := Finset.notMem_erase y Y
  conv_lhs => rw [hYe]
  rw [Finset.filter_insert, Finset.filter_insert]
  have hxy' : x < y := hxy
  by_cases hyz : y ≤ z
  · have hxz : x ≤ z := le_trans hxy'.le hyz
    rw [if_pos hyz, if_pos hxz,
      Finset.card_insert_of_notMem (fun h => hye (Finset.mem_of_mem_filter _ h)),
      Finset.card_insert_of_notMem (fun h => hxe (Finset.mem_of_mem_filter _ h))]
  · rw [if_neg hyz]
    split_ifs
    · exact Finset.card_le_card (Finset.subset_insert _ _)
    · exact le_rfl
lemma priorityDominates_refl (π : LinearOrder Student) (A : Finset Student) :
    PriorityDominates π A A := ⟨le_rfl, fun _ => le_rfl⟩
lemma priorityDominates_trans (π : LinearOrder Student) {A B C : Finset Student}
    (h1 : PriorityDominates π A B) (h2 : PriorityDominates π B C) : PriorityDominates π A C :=
  ⟨h2.1.trans h1.1, fun x => (h2.2 x).trans (h1.2 x)⟩
lemma dc_dominates (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    {A : Finset Student} :
    ∀ (n : ℕ) (Y : Finset Student), (Y \ distributionalChoice M π A).card = n →
      Y ∈ frontier M A → PriorityDominates π (distributionalChoice M π A) Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn hY
  have hG := dc_mem_frontier (M := M) π A
  obtain ⟨G, hGdef⟩ : ∃ G, G = distributionalChoice M π A := ⟨_, rfl⟩
  rw [← hGdef] at hn hG ⊢
  by_cases hYG : Y = G
  · rw [hYG]; exact priorityDominates_refl π G
  have hD : (Y \ G ∪ G \ Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hYG (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨x, hxD, hxmin⟩ := exists_plt_min π _ hD
  have hxG : x ∈ G \ Y := by
    rcases Finset.mem_union.mp hxD with hx | hx
    · exfalso
      rw [Finset.mem_sdiff] at hx
      apply hx.2
      rw [hGdef]
      refine not_mem_minimal π (indep_of_frontier hY) (frontier_subset hY hx.1) hx.1 ?_
      intro z hz hzx
      by_contra hzY
      rw [← hGdef] at hz
      exact hxmin z (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzY⟩)) hzx
    · exact hx
  obtain ⟨y, hy, hyF⟩ := exch_right' hub hmax hG hY hxG
  have hxy : plt π x y := by
    rcases plt_total π (show x ≠ y by
      rintro rfl; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hxG).1) with h | h
    · exact h
    · exact absurd h (hxmin y (Finset.mem_union_left _ hy))
  rw [Finset.mem_sdiff] at hy hxG
  have hsub : insert x (Y.erase y) \ G ⊆ (Y \ G).erase y := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    rcases hz.1 with rfl | h
    · exact absurd hxG.1 hz.2
    · exact ⟨h.1, h.2, hz.2⟩
  have hlt : (insert x (Y.erase y) \ G).card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hy)] at this
    have : 0 < (Y \ G).card := Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr hy⟩
    have hn' : (Y \ G).card = n := hn
    omega
  have h1 := ih _ hlt (insert x (Y.erase y)) (by rw [hGdef]) hyF
  rw [← hGdef] at h1
  refine priorityDominates_trans π h1 ⟨?_, swap_count_le π hy.1 hxG.2 hxy⟩
  rw [swap_card hy.1 hxG.2]
theorem dc_theorem2 (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) (A : Finset Student)
    (hne : Ch A ≠ distributionalChoice M π A) :
    (Ch A).card < (distributionalChoice M π A).card ∨
      StrictPref M (distributionalChoice M π A) (Ch A) ∨
      PriorityDominates π (distributionalChoice M π A) (Ch A) := by
  by_cases hlt : (Ch A).card < (distributionalChoice M π A).card
  · exact Or.inl hlt
  right
  push Not at hlt
  rw [dc_card] at hlt
  have hle : (Ch A).card ≤ min M.q A.card :=
    le_min (hCh A).2 (Finset.card_le_card (hCh A).1)
  have hnw : Ch A ∈ nonwastefulSets M A := ⟨(hCh A).1, le_antisymm hle hlt⟩
  by_cases hF : Ch A ∈ frontier M A
  · exact Or.inr (dc_dominates hub hmax π _ _ rfl hF)
  · exact Or.inl (strictPref_of_not_frontier hub (dc_mem_frontier π A) hnw hF)
section PI
variable (Ch : ChoiceRule Student) (hsub : ∀ X, Ch X ⊆ X)
include hsub in
lemma gen_irs (hirs : ∀ X s, s ∈ X → s ∉ Ch X → Ch (X.erase s) = Ch X) :
    ∀ (n : ℕ) (Y X : Finset Student), (Y \ X).card = n → X ⊆ Y → Ch Y ⊆ X → Ch X = Ch Y := by
  intro n
  induction n with
  | zero =>
    intro Y X hn hXY _
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    rw [Finset.Subset.antisymm hXY hn]
  | succ n ih =>
    intro Y X hn hXY hChY
    obtain ⟨z, hz⟩ : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hz
    have hzc : z ∉ Ch Y := fun h => hz.2 (hChY h)
    have he := hirs Y z hz.1 hzc
    have hcard : (Y.erase z \ X).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hz)]; omega
    have := ih (Y.erase z) X hcard (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hz.2 (h ▸ hx), hXY hx⟩) (he ▸ hChY)
    rw [this, he]
include hsub in
lemma gen_sub (hs : ∀ X s t, s ∈ Ch X → t ∈ X → t ≠ s → s ∈ Ch (X.erase t)) :
    ∀ (n : ℕ) (Y X : Finset Student), (Y \ X).card = n → X ⊆ Y →
      ∀ s ∈ Ch Y, s ∈ X → s ∈ Ch X := by
  intro n
  induction n with
  | zero =>
    intro Y X hn hXY s hs' _
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    rwa [Finset.Subset.antisymm hXY hn]
  | succ n ih =>
    intro Y X hn hXY s hsY hsX
    obtain ⟨z, hz⟩ : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hz
    have hzs : z ≠ s := fun h => hz.2 (h ▸ hsX)
    have h1 := hs Y s z hsY hz.1 hzs
    have hcard : (Y.erase z \ X).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hz)]; omega
    exact ih (Y.erase z) X hcard (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hz.2 (h ▸ hx), hXY hx⟩) s h1 hsX
include hsub in
lemma pi_of_irs_sub (hirs : ∀ X s, s ∈ X → s ∉ Ch X → Ch (X.erase s) = Ch X)
    (hs : ∀ X s t, s ∈ Ch X → t ∈ X → t ≠ s → s ∈ Ch (X.erase t)) : PathIndependent Ch := by
  intro A B
  have hXY : Ch A ∪ B ⊆ A ∪ B := Finset.union_subset_union (hsub A) le_rfl
  have hChY : Ch (A ∪ B) ⊆ Ch A ∪ B := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _
        (gen_sub Ch hsub hs _ (A ∪ B) A rfl Finset.subset_union_left x hx hxA)
    · have := hsub _ hx
      rw [Finset.mem_union] at this
      exact Finset.mem_union_right _ (this.resolve_left hxA)
  exact (gen_irs Ch hsub hirs _ _ _ rfl hXY hChY).symm
include hsub in
lemma irs_of_pi (hpi : PathIndependent Ch) {X Y : Finset Student} (h1 : Ch X ⊆ Y) (h2 : Y ⊆ X) :
    Ch Y = Ch X := by
  have := hpi X Y
  rw [Finset.union_eq_left.mpr h2, Finset.union_eq_right.mpr h1] at this
  exact this.symm
include hsub in
lemma sub_of_pi (hpi : PathIndependent Ch) {X Y : Finset Student} (hXY : X ⊆ Y) {s : Student}
    (hs : s ∈ Ch Y) (hsX : s ∈ X) : s ∈ Ch X := by
  have := hpi X (Y \ X)
  rw [Finset.union_sdiff_of_subset hXY] at this
  rw [this] at hs
  have := hsub _ hs
  rw [Finset.mem_union] at this
  rcases this with h | h
  · exact h
  · exact absurd hsX (Finset.mem_sdiff.mp h).2
end PI
lemma dc_irs (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    {A : Finset Student} {s : Student} (hsA : s ∈ A) (hs : s ∉ distributionalChoice M π A) :
    distributionalChoice M π (A.erase s) = distributionalChoice M π A := by
  set G := distributionalChoice M π A
  have hG := dc_mem_frontier (M := M) π A
  have hGsub : G ⊆ A.erase s := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hs (h ▸ hx), dc_subset π A hx⟩
  have hG' : G ∈ frontier M (A.erase s) := frontier_of_subset hG hGsub (Finset.erase_subset _ _)
  refine (eq_dc_of_frontier_fje hub hmax π hG' ?_).symm
  intro t ht t' ht' hp
  rw [Finset.mem_sdiff] at ht'
  exact dc_fje π A t t' ht (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase ht'.1, ht'.2⟩) hp
lemma frontier_baseFamily (hub : HasUpperBound M) (hmax : HasMaximizer M) (A : Finset Student) :
    MatroidBridge.BaseFamily (frontier M A) := by
  refine ⟨frontier_nonempty A, ?_⟩
  intro X hX Y hY e he
  exact exch_left' hub hmax hX hY he
lemma dc_sub (hub : HasUpperBound M) (hmax : HasMaximizer M) (hcoh : HasCoherence M)
    (π : LinearOrder Student) {A : Finset Student} {s ŝ : Student}
    (hs : s ∈ distributionalChoice M π A) (hŝA : ŝ ∈ A) (hne : ŝ ≠ s) :
    s ∈ distributionalChoice M π (A.erase ŝ) := by
  set A0 := distributionalChoice M π A with hA0
  set B0 := distributionalChoice M π (A.erase ŝ) with hB0
  have hA0F := dc_mem_frontier (M := M) π A
  have hB0F := dc_mem_frontier (M := M) π (A.erase ŝ)
  by_cases hŝ : ŝ ∉ A0
  · rw [hB0, dc_irs hub hmax π hŝA hŝ]; exact hs
  push Not at hŝ
  by_cases hsmall : (A.erase ŝ).card ≤ M.q
  · have := frontier_eq_of_card_le hB0F hsmall
    rw [hB0, this]
    exact Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩
  push Not at hsmall
  have hAq : M.q < A.card := lt_of_lt_of_le hsmall (Finset.card_le_card (Finset.erase_subset _ _))
  have hA0q := nw_card_eq_q hA0F.1 hAq
  have hB0q := nw_card_eq_q hB0F.1 hsmall
  by_contra hsB
  have hB0A : B0 ⊆ A := (dc_subset π _).trans (Finset.erase_subset _ _)
  have hŝB : ŝ ∉ B0 := fun h => (Finset.mem_erase.mp (dc_subset π _ h)).1 rfl
  have hB0nw : B0 ∈ nonwastefulSets M A := ⟨hB0A, by rw [hB0q, min_eq_left hAq.le]⟩
  by_cases hBF : B0 ∈ frontier M A
  · 
    obtain ⟨f, hf, h1, h2⟩ := MatroidBridge.symm_exchange (frontier_baseFamily hub hmax A)
      hA0F hBF (Finset.mem_sdiff.mpr ⟨hs, hsB⟩)
    rw [Finset.mem_sdiff] at hf
    have hlt1 : plt π s f := dc_plt_of_swap π hs
      (Finset.mem_sdiff.mpr ⟨hB0A hf.1, hf.2⟩) (indep_of_frontier h1)
    have h2' : insert s (B0.erase f) ∈ frontier M (A.erase ŝ) := by
      refine frontier_of_subset h2 ?_ (Finset.erase_subset _ _)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩
      · exact dc_subset π _ (Finset.mem_of_mem_erase hx)
    have hlt2 : plt π f s := dc_plt_of_swap π hf.1
      (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩, hsB⟩)
      (indep_of_frontier h2')
    exact plt_asymm π hlt1 hlt2
  · 
    have hstrict : StrictPref M A0 B0 := strictPref_of_not_frontier hub hA0F hB0nw hBF
    have hU : A0 ∪ B0 ⊆ A := Finset.union_subset (dc_subset π A) hB0A
    have hUq : M.q ≤ (A0 ∪ B0).card := hA0q ▸ Finset.card_le_card Finset.subset_union_left
    have hi : ∀ C, C ∈ nonwastefulSets M (A0 ∪ B0) → ŝ ∉ C → StrictPref M A0 C := by
      intro C hC hŝC
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hUq]
      have hC' : C ∈ nonwastefulSets M (A.erase ŝ) := by
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hŝC (h ▸ hx), hU (hC.1 hx)⟩, ?_⟩
        rw [hCq, min_eq_left hsmall.le]
      exact strictPref_of_strict_pref M hstrict (frontier_pref_nw hub hB0F hC')
    have hii : ∀ C, C ∈ nonwastefulSets M (A0 ∪ B0) → ŝ ∈ C → M.pref A0 C := by
      intro C hC _
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hUq]
      exact frontier_pref_nw hub hA0F ⟨hC.1.trans hU, by rw [hCq, min_eq_left hAq.le]⟩
    have hiii : ∀ C, C ∈ nonwastefulSets M ((A0 ∪ B0).erase ŝ) → M.pref B0 C := by
      intro C hC
      have hq' : M.q ≤ ((A0 ∪ B0).erase ŝ).card := by
        rw [← hB0q]
        exact Finset.card_le_card (fun x hx => Finset.mem_erase.mpr
          ⟨fun h => hŝB (h ▸ hx), Finset.mem_union_right _ hx⟩)
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hq']
      refine frontier_pref_nw hub hB0F ⟨fun x hx => ?_, by rw [hCq, min_eq_left hsmall.le]⟩
      have := hC.1 hx
      rw [Finset.mem_erase] at this ⊢
      exact ⟨this.1, hU this.2⟩
    have hneAB : A0 ≠ B0 := fun h => hsB (h ▸ hs)
    obtain ⟨t, ht, t', ht', h1, h2⟩ := hcoh A0 B0 hneAB hA0q hB0q ŝ
      (Finset.mem_sdiff.mpr ⟨hŝ, hŝB⟩)
      ⟨s, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_sdiff.mpr ⟨hs, hsB⟩⟩⟩ hi hii hiii
    rw [Finset.mem_erase, Finset.mem_sdiff] at ht
    rw [Finset.mem_sdiff] at ht'
    have hlt1 : plt π t t' := dc_plt_of_swap π ht.2.1
      (Finset.mem_sdiff.mpr ⟨hB0A ht'.1, ht'.2⟩)
      (indep_of_frontier (mem_frontier_of_pref hA0F
        (swap_nw hA0F.1 ht.2.1 ht'.2 (hB0A ht'.1)) h1.1))
    have htA' : t ∈ A.erase ŝ := Finset.mem_erase.mpr ⟨ht.1, dc_subset π A ht.2.1⟩
    have hlt2 : plt π t' t := dc_plt_of_swap π ht'.1 (Finset.mem_sdiff.mpr ⟨htA', ht.2.2⟩)
      (indep_of_frontier (mem_frontier_of_pref hB0F (swap_nw hB0F.1 ht'.1 ht.2.2 htA') h2.1))
    exact plt_asymm π hlt1 hlt2
theorem dc_pathIndependent (hub : HasUpperBound M) (hmax : HasMaximizer M)
    (hcoh : HasCoherence M) (π : LinearOrder Student) :
    PathIndependent (distributionalChoice M π) :=
  pi_of_irs_sub _ (dc_subset π) (fun X s hsX hs => dc_irs hub hmax π hsX hs)
    (fun X s t hs ht hts => dc_sub hub hmax hcoh π hs ht hts)
end DistPrefMarket
namespace DistPrefMarket
variable {Student School : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype School] [DecidableEq School]
def StableFor (Ch : SchoolChoiceProfile Student School) (P : PreferenceProfile Student School)
    (μ : Matching Student School) : Prop :=
  IndividuallyRational P μ ∧ ∀ c, assignedTo μ c = Ch c (demandAt P μ c)
structure GoodProfile (Ch : SchoolChoiceProfile Student School) (cap : School → ℕ) : Prop where
  subset : ∀ c X, Ch c X ⊆ X
  card_le : ∀ c X, (Ch c X).card ≤ cap c
  pathIndep : ∀ c, PathIndependent (Ch c)
  sizeMono : ∀ c X Y, X ⊆ Y → (Ch c X).card ≤ (Ch c Y).card
end DistPrefMarket
namespace DistPrefMarket
namespace DAThy
open Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {Student School : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype School] [DecidableEq School]
def leO (L : LinearOrder (Option School)) (x y : Option School) : Prop := letI := L; x ≤ y
def ltO (L : LinearOrder (Option School)) (x y : Option School) : Prop := letI := L; x < y
section ord
variable (L : LinearOrder (Option School))
theorem leO_refl (x : Option School) : leO L x x := by letI := L; exact le_refl x
theorem leO_trans {x y z : Option School} (h1 : leO L x y) (h2 : leO L y z) : leO L x z := by
  letI := L; exact le_trans h1 h2
theorem leO_antisymm {x y : Option School} (h1 : leO L x y) (h2 : leO L y x) : x = y := by
  letI := L; exact le_antisymm h1 h2
theorem not_ltO_iff {x y : Option School} : ¬ ltO L x y ↔ leO L y x := by
  letI := L; exact not_lt
theorem not_leO_iff {x y : Option School} : ¬ leO L x y ↔ ltO L y x := by
  letI := L; exact not_le
theorem leO_of_ltO {x y : Option School} (h : ltO L x y) : leO L x y := by
  letI := L; exact le_of_lt h
theorem ltO_irrefl (x : Option School) : ¬ ltO L x x := by letI := L; exact lt_irrefl x
theorem ltO_of_leO_of_ltO {x y z : Option School} (h1 : leO L x y) (h2 : ltO L y z) :
    ltO L x z := by letI := L; exact lt_of_le_of_lt h1 h2
theorem ltO_of_ltO_of_leO {x y z : Option School} (h1 : ltO L x y) (h2 : leO L y z) :
    ltO L x z := by letI := L; exact lt_of_lt_of_le h1 h2
theorem ltO_of_leO_of_ne {x y : Option School} (h1 : leO L x y) (h2 : x ≠ y) : ltO L x y := by
  letI := L; exact lt_of_le_of_ne h1 h2
theorem ne_of_ltO {x y : Option School} (h : ltO L x y) : x ≠ y := by
  letI := L; exact ne_of_lt h
theorem leO_total (x y : Option School) : leO L x y ∨ leO L y x := by
  letI := L; exact le_total x y
theorem exists_min {S : Finset School} (hS : S.Nonempty) :
    ∃ d ∈ S, ∀ e ∈ S, leO L (some d) (some e) := by
  letI := L
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image S (fun d => (some d : Option School)) hS
  exact ⟨d, hd, hmin⟩
noncomputable def rankO (x : Option School) : ℕ :=
  (Finset.univ.filter (fun y => ltO L y x)).card
theorem rankO_lt_of_ltO {x y : Option School} (h : ltO L x y) : rankO L x < rankO L y := by
  unfold rankO
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ltO_of_ltO_of_leO L hz (leO_of_ltO L h)
  · simpa using h
  · simpa using ltO_irrefl L x
theorem rankO_le_iff {x y : Option School} : rankO L x ≤ rankO L y ↔ leO L x y := by
  constructor
  · intro h
    by_contra h'
    rw [not_leO_iff] at h'
    have := rankO_lt_of_ltO L h'
    omega
  · intro h
    rcases eq_or_ne x y with rfl | hne
    · exact le_rfl
    · exact le_of_lt (rankO_lt_of_ltO L (ltO_of_leO_of_ne L h hne))
theorem rankO_lt_card (x : Option School) : rankO L x < Fintype.card (Option School) := by
  unfold rankO
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨x, Finset.mem_univ _, ?_⟩
  simpa using ltO_irrefl L x
theorem rankO_inj : Function.Injective (rankO L) := by
  intro x y h
  apply leO_antisymm L
  · exact (rankO_le_iff L).1 h.le
  · exact (rankO_le_iff L).1 h.ge
end ord
noncomputable def onlyKey (c : School) (x : Option School) : ℕ :=
  if x = some c then 0 else if x = none then 1
  else 2 + (Fintype.equivFin (Option School) x : ℕ)
theorem onlyKey_inj (c : School) : Function.Injective (onlyKey c) := by
  intro x y h
  unfold onlyKey at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> try (subst_vars; rfl)
  all_goals (first | omega | skip)
  · have : (Fintype.equivFin (Option School) x : ℕ) = Fintype.equivFin (Option School) y := by
      omega
    exact (Fintype.equivFin (Option School)).injective (Fin.ext this)
noncomputable def onlyOrd (c : School) : LinearOrder (Option School) :=
  LinearOrder.lift' (onlyKey c) (onlyKey_inj c)
theorem leO_onlyOrd (c : School) (x y : Option School) :
    leO (onlyOrd c) x y ↔ onlyKey c x ≤ onlyKey c y := Iff.rfl
theorem onlyOrd_c_le_none (c : School) : ltO (onlyOrd c) (some c) none := by
  show onlyKey c (some c) < onlyKey c none
  simp [onlyKey]
theorem onlyOrd_le_none (c : School) {x : Option School} (h : leO (onlyOrd c) x none) :
    x = some c ∨ x = none := by
  rw [leO_onlyOrd] at h
  unfold onlyKey at h
  split_ifs at h with h1 h2 <;> (try simp_all) <;> omega
theorem onlyOrd_le_c (c : School) {x : Option School} (h : leO (onlyOrd c) x (some c)) :
    x = some c := by
  rw [leO_onlyOrd] at h
  unfold onlyKey at h
  split_ifs at h with h1 h2 <;> simp_all
noncomputable def truncKey (L : LinearOrder (Option School)) (c : School) (x : Option School) : ℕ :=
  if leO L x (some c) then rankO L x else if x = none then Fintype.card (Option School)
  else Fintype.card (Option School) + 1 + rankO L x
theorem truncKey_inj (L : LinearOrder (Option School)) (c : School) :
    Function.Injective (truncKey L c) := by
  intro x y h
  have hx := rankO_lt_card L x
  have hy := rankO_lt_card L y
  unfold truncKey at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;>
    first
    | exact rankO_inj L h
    | (subst_vars; rfl)
    | omega
    | exact rankO_inj L (by omega)
noncomputable def truncOrd (L : LinearOrder (Option School)) (c : School) :
    LinearOrder (Option School) :=
  LinearOrder.lift' (truncKey L c) (truncKey_inj L c)
theorem leO_truncOrd (L : LinearOrder (Option School)) (c : School) (x y : Option School) :
    leO (truncOrd L c) x y ↔ truncKey L c x ≤ truncKey L c y := Iff.rfl
theorem truncOrd_le_none (L : LinearOrder (Option School)) (c : School)
    (hc : ltO L (some c) none) (d : School) :
    leO (truncOrd L c) (some d) none ↔ leO L (some d) (some c) := by
  rw [leO_truncOrd]
  have hn : ¬ leO L none (some c) := by rw [not_leO_iff]; exact hc
  have hr := rankO_lt_card L (some d)
  unfold truncKey
  by_cases h : leO L (some d) (some c)
  · rw [if_pos h, if_neg hn, if_pos rfl]; exact iff_of_true hr.le h
  · rw [if_neg h, if_neg hn, if_pos rfl, if_neg (Option.some_ne_none d)]
    exact iff_of_false (by omega) h
theorem truncOrd_le_of_le (L : LinearOrder (Option School)) (c : School)
    (hc : ltO L (some c) none) {x : Option School} (hx : leO L x (some c)) (y : Option School) :
    leO (truncOrd L c) y x ↔ leO L y x := by
  rw [leO_truncOrd]
  have hn : ¬ leO L none (some c) := by rw [not_leO_iff]; exact hc
  have hrx := rankO_lt_card L x
  unfold truncKey
  simp only [hx, if_true]
  by_cases hy : leO L y (some c)
  · simp only [hy, if_true]; exact rankO_le_iff L
  · simp only [hy, if_false]
    have hyx : ¬ leO L y x := fun h => hy (leO_trans L h hx)
    simp only [hyx, iff_false]
    split_ifs <;> omega
theorem pi_irs {Ch : ChoiceRule Student} (hPI : PathIndependent Ch) {X Y : Finset Student}
    (h1 : Ch X ⊆ Y) (h2 : Y ⊆ X) : Ch Y = Ch X := by
  have := hPI X Y
  rw [Finset.union_eq_left.2 h2, Finset.union_eq_right.2 h1] at this
  exact this.symm
theorem pi_sub {Ch : ChoiceRule Student} (hPI : PathIndependent Ch)
    (hsub : ∀ Z, Ch Z ⊆ Z) {X Y : Finset Student} (hXY : X ⊆ Y) {s : Student}
    (hsX : s ∈ X) (hsY : s ∈ Ch Y) : s ∈ Ch X := by
  have h := hPI X (Y \ X)
  rw [Finset.union_sdiff_of_subset hXY] at h
  rw [h] at hsY
  have := hsub _ hsY
  rcases Finset.mem_union.1 this with h1 | h1
  · exact h1
  · exact absurd hsX (Finset.mem_sdiff.1 h1).2
section da
variable {Ch : SchoolChoiceProfile Student School} {P : PreferenceProfile Student School}
  {cap : School → ℕ}
def acc (P : PreferenceProfile Student School) (s : Student) (c : School) : Prop :=
  ltO (P s) (some c) none
theorem mem_assignedTo {μ : Matching Student School} {c : School} {s : Student} :
    s ∈ assignedTo μ c ↔ μ s = some c := by
  simp [assignedTo]
theorem mem_demandAt {μ : Matching Student School} {c : School} {s : Student} :
    s ∈ demandAt P μ c ↔ leO (P s) (some c) (μ s) := by
  unfold demandAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl
theorem mem_proposalsTo {st : DAState Student School} {c : School} {s : Student} :
    s ∈ proposalsTo P st c ↔ IsNextProposal P st s c := by
  unfold proposalsTo
  simp
theorem next_held (st : DAState Student School) (c : School) :
    (nextDAState Ch P st).held c = Ch c (proposalPool P st c) := rfl
theorem mem_next_rej {st : DAState Student School} {s : Student} {c : School} :
    c ∈ (nextDAState Ch P st).rejected s ↔
      c ∈ st.rejected s ∨ (s ∈ proposalPool P st c ∧ s ∉ Ch c (proposalPool P st c)) := by
  unfold nextDAState
  simp
theorem mem_pool {st : DAState Student School} {s : Student} {c : School} :
    s ∈ proposalPool P st c ↔ s ∈ st.held c ∨ IsNextProposal P st s c := by
  unfold proposalPool
  rw [Finset.mem_union, mem_proposalsTo]
def rejSet (st : DAState Student School) (c : School) : Finset Student :=
  Finset.univ.filter (fun s => c ∈ st.rejected s)
theorem mem_rejSet {st : DAState Student School} {c : School} {s : Student} :
    s ∈ rejSet st c ↔ c ∈ st.rejected s := by simp [rejSet]
structure Inv (Ch : SchoolChoiceProfile Student School) (P : PreferenceProfile Student School)
    (st : DAState Student School) : Prop where
  uniq : ∀ s c d, s ∈ st.held c → s ∈ st.held d → c = d
  held_acc : ∀ s c, s ∈ st.held c → acc P s c
  held_nrej : ∀ s c, s ∈ st.held c → c ∉ st.rejected s
  held_pre : ∀ s c d, s ∈ st.held c → ltO (P s) (some d) (some c) → d ∈ st.rejected s
  rej_acc : ∀ s c, c ∈ st.rejected s → acc P s c
  rej_pre : ∀ s c d, c ∈ st.rejected s → ltO (P s) (some d) (some c) → d ∈ st.rejected s
  held_eq : ∀ c, st.held c = Ch c (st.held c ∪ rejSet st c)
theorem prop_facts {st : DAState Student School} {s : Student} {c : School}
    (h : IsNextProposal P st s c) :
    ¬ isHeld st s ∧ c ∉ st.rejected s ∧ acc P s c ∧
      ∀ d, ltO (P s) (some d) (some c) → d ∈ st.rejected s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun d hd => ?_⟩
  by_contra hdr
  have hacc : ltO (P s) (some d) none := ltO_of_ltO_of_leO _ hd (leO_of_ltO _ h3)
  have := h4 d hdr hacc
  exact (not_ltO_iff _).2 this hd
theorem prop_unique {st : DAState Student School} {s : Student} {c d : School}
    (hc : IsNextProposal P st s c) (hd : IsNextProposal P st s d) : c = d := by
  have h1 := hc.2.2.2 d hd.2.1 hd.2.2.1
  have h2 := hd.2.2.2 c hc.2.1 hc.2.2.1
  exact Option.some_injective _ (leO_antisymm _ h1 h2)
theorem inv_init (hG : GoodProfile Ch cap) : Inv Ch P (initialDAState (Student := Student)) where
  uniq := by intro s c d h; simp [initialDAState] at h
  held_acc := by intro s c h; simp [initialDAState] at h
  held_nrej := by intro s c h; simp [initialDAState] at h
  held_pre := by intro s c d h; simp [initialDAState] at h
  rej_acc := by intro s c h; simp [initialDAState] at h
  rej_pre := by intro s c d h; simp [initialDAState] at h
  held_eq := by
    intro c
    have h := hG.subset c (initialDAState.held c ∪ rejSet initialDAState c)
    have h0 : (initialDAState (Student := Student) (School := School)).held c ∪
        rejSet initialDAState c = ∅ := by
      ext s; simp [initialDAState, rejSet]
    rw [h0] at h ⊢
    rw [Finset.subset_empty.1 h]
    rfl
theorem next_cum (hG : GoodProfile Ch cap) {st : DAState Student School} (c : School) :
    (nextDAState Ch P st).held c ∪ rejSet (nextDAState Ch P st) c =
      (st.held c ∪ rejSet st c) ∪ proposalsTo P st c := by
  ext s
  rw [next_held, Finset.mem_union, mem_rejSet, mem_next_rej, Finset.mem_union,
    Finset.mem_union, mem_rejSet]
  have hsub := hG.subset c (proposalPool P st c)
  constructor
  · rintro (h | h | ⟨h, -⟩)
    · have := hsub h
      unfold proposalPool at this
      rcases Finset.mem_union.1 this with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · exact Or.inl (Or.inr h)
    · unfold proposalPool at h
      rcases Finset.mem_union.1 h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
  · rintro ((h | h) | h)
    · by_cases hc : s ∈ Ch c (proposalPool P st c)
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨by unfold proposalPool; exact Finset.mem_union_left _ h, hc⟩)
    · exact Or.inr (Or.inl h)
    · by_cases hc : s ∈ Ch c (proposalPool P st c)
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨by unfold proposalPool; exact Finset.mem_union_right _ h, hc⟩)
theorem inv_next (hG : GoodProfile Ch cap) {st : DAState Student School} (hI : Inv Ch P st) :
    Inv Ch P (nextDAState Ch P st) where
  uniq := by
    intro s c d hc hd
    rw [next_held] at hc hd
    have hc' := mem_pool.1 (hG.subset c _ hc)
    have hd' := mem_pool.1 (hG.subset d _ hd)
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
    · exact hI.uniq s c d hc' hd'
    · exact absurd ⟨c, hc'⟩ hd'.1
    · exact absurd ⟨d, hd'⟩ hc'.1
    · exact prop_unique hc' hd'
  held_acc := by
    intro s c hc
    rw [next_held] at hc
    rcases mem_pool.1 (hG.subset c _ hc) with h | h
    · exact hI.held_acc s c h
    · exact (prop_facts h).2.2.1
  held_nrej := by
    intro s c hc hr
    rw [next_held] at hc
    rcases mem_next_rej.1 hr with hr | ⟨-, hr⟩
    · rcases mem_pool.1 (hG.subset c _ hc) with h | h
      · exact hI.held_nrej s c h hr
      · exact (prop_facts h).2.1 hr
    · exact hr hc
  held_pre := by
    intro s c d hc hd
    rw [next_held] at hc
    apply mem_next_rej.2
    left
    rcases mem_pool.1 (hG.subset c _ hc) with h | h
    · exact hI.held_pre s c d h hd
    · exact (prop_facts h).2.2.2 d hd
  rej_acc := by
    intro s c hr
    rcases mem_next_rej.1 hr with hr | ⟨hp, -⟩
    · exact hI.rej_acc s c hr
    · rcases mem_pool.1 hp with h | h
      · exact hI.held_acc s c h
      · exact (prop_facts h).2.2.1
  rej_pre := by
    intro s c d hr hd
    apply mem_next_rej.2
    left
    rcases mem_next_rej.1 hr with hr | ⟨hp, -⟩
    · exact hI.rej_pre s c d hr hd
    · rcases mem_pool.1 hp with h | h
      · exact hI.held_pre s c d h hd
      · exact (prop_facts h).2.2.2 d hd
  held_eq := by
    intro c
    have h1 := hG.pathIndep c (st.held c ∪ rejSet st c) (proposalsTo P st c)
    rw [← hI.held_eq c] at h1
    rw [next_cum hG c, h1, next_held]
    rfl
end da
section run
variable {Ch : SchoolChoiceProfile Student School} {P : PreferenceProfile Student School}
  {cap : School → ℕ}
theorem DAState.ext' {st1 st2 : DAState Student School} (h1 : st1.held = st2.held)
    (h2 : st1.rejected = st2.rejected) : st1 = st2 := by
  cases st1; cases st2; simp_all
theorem reach_iter {st : DAState Student School} (h : DAReachable Ch P st) :
    ∃ n, st = (nextDAState Ch P)^[n] initialDAState := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, by rw [hbc, Function.iterate_succ_apply']⟩
theorem iter_reach (n : ℕ) : DAReachable Ch P ((nextDAState Ch P)^[n] initialDAState) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail (by rw [Function.iterate_succ_apply'])
theorem inv_iter (hG : GoodProfile Ch cap) (n : ℕ) :
    Inv Ch P ((nextDAState Ch P)^[n] initialDAState) := by
  induction n with
  | zero => exact inv_init hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact inv_next hG ih
def mR (st : DAState Student School) : ℕ := ∑ s, (st.rejected s).card
def mH (st : DAState Student School) : ℕ := ∑ c, (st.held c).card
theorem rej_mono {st : DAState Student School} (s : Student) :
    st.rejected s ⊆ (nextDAState Ch P st).rejected s := fun _ h => mem_next_rej.2 (Or.inl h)
theorem mR_mono {st : DAState Student School} : mR st ≤ mR (nextDAState Ch P st) :=
  Finset.sum_le_sum fun s _ => Finset.card_le_card (rej_mono s)
theorem mR_le (st : DAState Student School) :
    mR st ≤ Fintype.card Student * Fintype.card School := by
  unfold mR
  calc ∑ s, (st.rejected s).card ≤ ∑ _s : Student, Fintype.card School :=
        Finset.sum_le_sum fun s _ => Finset.card_le_univ _
    _ = _ := by simp
theorem mH_le (st : DAState Student School) :
    mH st ≤ Fintype.card Student * Fintype.card School := by
  unfold mH
  calc ∑ c, (st.held c).card ≤ ∑ _c : School, Fintype.card Student :=
        Finset.sum_le_sum fun s _ => Finset.card_le_univ _
    _ = _ := by simp [mul_comm]
theorem pool_nrej {st : DAState Student School} (hI : Inv Ch P st) {s : Student} {c : School}
    (h : s ∈ proposalPool P st c) : c ∉ st.rejected s := by
  rcases mem_pool.1 h with h | h
  · exact hI.held_nrej s c h
  · exact (prop_facts h).2.1
theorem progress (hG : GoodProfile Ch cap) {st : DAState Student School} (hI : Inv Ch P st)
    (hne : nextDAState Ch P st ≠ st) :
    mR st < mR (nextDAState Ch P st) ∨
      (mR st = mR (nextDAState Ch P st) ∧ mH st < mH (nextDAState Ch P st)) := by
  rcases lt_or_eq_of_le (mR_mono (Ch := Ch) (P := P) (st := st)) with h | h
  · exact Or.inl h
  right
  refine ⟨h, ?_⟩
  have hrej : ∀ s, (nextDAState Ch P st).rejected s = st.rejected s := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun s _ => Finset.card_le_card (rej_mono (Ch := Ch) (P := P) (st := st) s))).1 h
    intro s
    exact (Finset.eq_of_subset_of_card_le (rej_mono s) (this s (Finset.mem_univ _)).ge).symm
  have hpool : ∀ c, Ch c (proposalPool P st c) = proposalPool P st c := by
    intro c
    apply Finset.Subset.antisymm (hG.subset c _)
    intro s hs
    by_contra hns
    have : c ∈ (nextDAState Ch P st).rejected s := mem_next_rej.2 (Or.inr ⟨hs, hns⟩)
    rw [hrej] at this
    exact pool_nrej hI hs this
  have hheld : ∀ c, st.held c ⊆ (nextDAState Ch P st).held c := by
    intro c
    rw [next_held, hpool]
    unfold proposalPool
    exact Finset.subset_union_left
  have hex : ∃ c, (nextDAState Ch P st).held c ≠ st.held c := by
    by_contra hcon
    push Not at hcon
    exact hne (DAState.ext' (funext hcon) (funext hrej))
  obtain ⟨c, hc⟩ := hex
  unfold mH
  apply Finset.sum_lt_sum (fun c _ => Finset.card_le_card (hheld c))
  exact ⟨c, Finset.mem_univ _, Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨hheld c, fun h => hc h.symm⟩)⟩
theorem exists_fixed (hG : GoodProfile Ch cap) :
    ∃ n, nextDAState Ch P ((nextDAState Ch P)^[n] initialDAState) =
      (nextDAState Ch P)^[n] initialDAState := by
  by_contra hcon
  push Not at hcon
  set B := Fintype.card Student * Fintype.card School with hB
  have key : ∀ n, n ≤ mR ((nextDAState Ch P)^[n] initialDAState) * (B + 1) +
      mH ((nextDAState Ch P)^[n] initialDAState) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hH := mH_le ((nextDAState Ch P)^[n] initialDAState)
      rw [← hB] at hH
      rcases progress hG (inv_iter hG n) (hcon n) with h | ⟨h1, h2⟩
      · have := Nat.mul_le_mul_right (B + 1) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · rw [← h1]; omega
  have h1 := key (B * (B + 1) + B + 1)
  have h2 := mR_le ((nextDAState Ch P)^[B * (B + 1) + B + 1] initialDAState)
  have h3 := mH_le ((nextDAState Ch P)^[B * (B + 1) + B + 1] initialDAState)
  rw [← hB] at h2 h3
  have : mR ((nextDAState Ch P)^[B * (B + 1) + B + 1] initialDAState) * (B + 1) ≤ B * (B + 1) :=
    Nat.mul_le_mul_right _ h2
  omega
theorem term_noprop {st : DAState Student School} (hfix : nextDAState Ch P st = st)
    (hI : Inv Ch P st) {s : Student} (hs : ¬ isHeld st s) (c : School) :
    ¬ IsNextProposal P st s c := by
  intro hp
  have hpool : s ∈ proposalPool P st c := mem_pool.2 (Or.inr hp)
  by_cases hc : s ∈ Ch c (proposalPool P st c)
  · have : s ∈ (nextDAState Ch P st).held c := by rw [next_held]; exact hc
    rw [hfix] at this
    exact hs ⟨c, this⟩
  · have : c ∈ (nextDAState Ch P st).rejected s := mem_next_rej.2 (Or.inr ⟨hpool, hc⟩)
    rw [hfix] at this
    exact (prop_facts hp).2.1 this
theorem term_rej {st : DAState Student School} (hfix : nextDAState Ch P st = st)
    (hI : Inv Ch P st) {s : Student} (hs : ¬ isHeld st s) {c : School} (hc : acc P s c) :
    c ∈ st.rejected s := by
  by_contra hcr
  set S := Finset.univ.filter (fun d => acc P s d ∧ d ∉ st.rejected s) with hS
  have hne : S.Nonempty := ⟨c, by simp [hS, hc, hcr]⟩
  obtain ⟨d, hd, hmin⟩ := exists_min (P s) hne
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  apply term_noprop hfix hI hs d
  refine ⟨hs, hd.2, hd.1, fun e he1 he2 => hmin e ?_⟩
  simp [hS]
  exact ⟨he2, he1⟩
noncomputable def matchOf (st : DAState Student School) : Matching Student School :=
  fun s => if h : ∃ c, s ∈ st.held c then some (Classical.choose h) else none
theorem realizes {st : DAState Student School} (hI : Inv Ch P st) :
    StateRealizesMatching st (matchOf st) := by
  constructor
  · intro s c
    unfold matchOf
    split_ifs with h
    · constructor
      · intro hc
        have := Classical.choose_spec h
        rw [Option.some_inj] at hc
        rw [← hc]; exact this
      · intro hc
        rw [Option.some_inj]
        exact hI.uniq s _ _ (Classical.choose_spec h) hc
    · simp only [reduceCtorEq, false_iff]
      intro hc; exact h ⟨c, hc⟩
  · intro s
    unfold matchOf
    split_ifs with h <;> simp [h]
theorem outcome_props (hG : GoodProfile Ch cap) {μ : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) :
    ∃ n, Inv Ch P ((nextDAState Ch P)^[n] initialDAState) ∧
      nextDAState Ch P ((nextDAState Ch P)^[n] initialDAState) =
        (nextDAState Ch P)^[n] initialDAState ∧
      StateRealizesMatching ((nextDAState Ch P)^[n] initialDAState) μ := by
  obtain ⟨st, hr, hfix, hreal⟩ := hμ
  obtain ⟨n, rfl⟩ := reach_iter hr
  exact ⟨n, inv_iter hG n, hfix, hreal⟩
end run
section main
variable {Ch : SchoolChoiceProfile Student School} {P : PreferenceProfile Student School}
  {cap : School → ℕ}
theorem term_stable (hG : GoodProfile Ch cap) {st : DAState Student School} (hI : Inv Ch P st)
    (hfix : nextDAState Ch P st = st) {μ : Matching Student School}
    (hreal : StateRealizesMatching st μ) : StableFor Ch P μ := by
  refine ⟨?_, ?_⟩
  · intro s
    show leO (P s) (μ s) none
    cases hμs : μ s with
    | none => exact leO_refl _ _
    | some c => exact leO_of_ltO _ (hI.held_acc s c ((hreal.1 s c).1 hμs))
  · intro c
    have hA : assignedTo μ c = st.held c := by
      ext s; rw [mem_assignedTo]; exact hreal.1 s c
    have hD1 : st.held c ⊆ demandAt P μ c := by
      intro s hs; rw [mem_demandAt, (hreal.1 s c).2 hs]; exact leO_refl _ _
    have hD2 : demandAt P μ c ⊆ st.held c ∪ rejSet st c := by
      intro s hs
      rw [mem_demandAt] at hs
      rw [Finset.mem_union, mem_rejSet]
      cases hμs : μ s with
      | none =>
        rw [hμs] at hs
        right
        have hnh : ¬ isHeld st s := (hreal.2 s).1 hμs
        exact term_rej hfix hI hnh (ltO_of_leO_of_ne _ hs (Option.some_ne_none c))
      | some d =>
        rw [hμs] at hs
        have hd := (hreal.1 s d).1 hμs
        by_cases hcd : c = d
        · subst hcd; left; exact hd
        · right; exact hI.held_pre s d c hd (ltO_of_leO_of_ne _ hs (by simpa using hcd))
    have h1 : Ch c (st.held c ∪ rejSet st c) ⊆ demandAt P μ c := by
      rw [← hI.held_eq c]; exact hD1
    rw [hA, pi_irs (hG.pathIndep c) h1 hD2, ← hI.held_eq c]
theorem stableOf (hG : GoodProfile Ch cap) {μ : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) : StableFor Ch P μ := by
  obtain ⟨n, hI, hfix, hreal⟩ := outcome_props hG hμ
  exact term_stable hG hI hfix hreal
def JInv (ν : Matching Student School) (st : DAState Student School) : Prop :=
  ∀ s c, ν s = some c → c ∉ st.rejected s
theorem touched {st : DAState Student School} (hI : Inv Ch P st) {r : Student} {c : School}
    (h : r ∈ (st.held c ∪ rejSet st c) ∪ proposalsTo P st c) :
    acc P r c ∧ ∀ d, ltO (P r) (some d) (some c) → d ∈ st.rejected r := by
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact ⟨hI.held_acc r c h, fun d => hI.held_pre r c d h⟩
    · rw [mem_rejSet] at h
      exact ⟨hI.rej_acc r c h, fun d => hI.rej_pre r c d h⟩
  · have := prop_facts (mem_proposalsTo.1 h)
    exact ⟨this.2.2.1, this.2.2.2⟩
theorem ch_cum (hG : GoodProfile Ch cap) {st : DAState Student School} (hI : Inv Ch P st)
    (c : School) :
    Ch c ((st.held c ∪ rejSet st c) ∪ proposalsTo P st c) = Ch c (proposalPool P st c) := by
  have h1 := hG.pathIndep c (st.held c ∪ rejSet st c) (proposalsTo P st c)
  rw [← hI.held_eq c] at h1
  rw [h1]
  rfl
theorem jinv_next (hG : GoodProfile Ch cap) {ν : Matching Student School}
    (hν : StableFor Ch P ν) {st : DAState Student School} (hI : Inv Ch P st)
    (hJ : JInv ν st) : JInv ν (nextDAState Ch P st) := by
  intro s c hνs hrej
  rcases mem_next_rej.1 hrej with h | ⟨hpool, hnch⟩
  · exact hJ s c hνs h
  have hRD : (st.held c ∪ rejSet st c) ∪ proposalsTo P st c ⊆ demandAt P ν c := by
    intro r hr
    obtain ⟨hacc, hpre⟩ := touched hI hr
    rw [mem_demandAt]
    by_contra hn
    rw [not_leO_iff] at hn
    cases hνr : ν r with
    | none =>
      rw [hνr] at hn
      exact ltO_irrefl _ _ (ltO_of_ltO_of_leO _ hn (leO_of_ltO _ hacc))
    | some d =>
      rw [hνr] at hn
      exact hJ r d hνr (hpre d hn)
  have hAD : assignedTo ν c ⊆ demandAt P ν c := by
    intro r hr; rw [mem_assignedTo] at hr; rw [mem_demandAt, hr]; exact leO_refl _ _
  have hst := hν.2 c
  have hY : Ch c (((st.held c ∪ rejSet st c) ∪ proposalsTo P st c) ∪ assignedTo ν c) =
      Ch c (demandAt P ν c) :=
    pi_irs (hG.pathIndep c) (by rw [← hst]; exact Finset.subset_union_right)
      (Finset.union_subset hRD hAD)
  have hsY : s ∈ Ch c (((st.held c ∪ rejSet st c) ∪ proposalsTo P st c) ∪ assignedTo ν c) := by
    rw [hY, ← hst, mem_assignedTo]; exact hνs
  have hsR : s ∈ (st.held c ∪ rejSet st c) ∪ proposalsTo P st c := by
    rcases mem_pool.1 hpool with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (mem_proposalsTo.2 h)
  have := pi_sub (hG.pathIndep c) (hG.subset c) Finset.subset_union_left hsR hsY
  rw [ch_cum hG hI c] at this
  exact hnch this
theorem jinv_iter (hG : GoodProfile Ch cap) {ν : Matching Student School}
    (hν : StableFor Ch P ν) (n : ℕ) : JInv ν ((nextDAState Ch P)^[n] initialDAState) := by
  induction n with
  | zero => intro s c _ h; simp [initialDAState] at h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact jinv_next hG hν (inv_iter hG n) ih
theorem optOf (hG : GoodProfile Ch cap) {μ ν : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) (hν : StableFor Ch P ν) (s : Student) :
    leO (P s) (μ s) (ν s) := by
  obtain ⟨n, hI, hfix, hreal⟩ := outcome_props hG hμ
  have hJ := jinv_iter hG hν n
  have hμst := term_stable hG hI hfix hreal
  cases hνs : ν s with
  | none => exact hμst.1 s
  | some c =>
    have hνIR : leO (P s) (some c) none := by have := hν.1 s; rw [hνs] at this; exact this
    have hacc : acc P s c := ltO_of_leO_of_ne _ hνIR (Option.some_ne_none c)
    by_contra hn
    rw [not_leO_iff] at hn
    apply hJ s c hνs
    cases hμs : μ s with
    | none =>
      exact term_rej hfix hI ((hreal.2 s).1 hμs) hacc
    | some d =>
      rw [hμs] at hn
      exact hI.held_pre s d c ((hreal.1 s d).1 hμs) hn
theorem card_none_add (μ : Matching Student School) :
    (Finset.univ.filter (fun s => μ s = none)).card + ∑ c, (assignedTo μ c).card =
      Fintype.card Student := by
  have h := Finset.card_eq_sum_card_fiberwise (f := μ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  rw [h, Fintype.sum_option]
  rfl
theorem matched_of_stable (hG : GoodProfile Ch cap) {μ ν : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) (hν : StableFor Ch P ν) {s : Student} (hμs : μ s = none) :
    ν s = none := by
  by_contra hνs
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hνs
  have h1 := optOf hG hμ hν s
  rw [hμs, hc] at h1
  have h2 : leO (P s) (some c) none := by have := hν.1 s; rw [hc] at this; exact this
  exact Option.some_ne_none c (leO_antisymm _ h2 h1)
theorem rural (hG : GoodProfile Ch cap) {μ ν : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) (hν : StableFor Ch P ν) (s : Student) :
    μ s = none ↔ ν s = none := by
  refine ⟨matched_of_stable hG hμ hν, fun hνs => ?_⟩
  have hsubset : Finset.univ.filter (fun t => μ t = none) ⊆
      Finset.univ.filter (fun t => ν t = none) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact matched_of_stable hG hμ hν ht
  have hμst := stableOf hG hμ
  have hcount : ∑ c, (assignedTo μ c).card ≤ ∑ c, (assignedTo ν c).card := by
    apply Finset.sum_le_sum
    intro c _
    rw [hμst.2 c, hν.2 c]
    apply hG.sizeMono
    intro t ht
    rw [mem_demandAt] at ht ⊢
    exact leO_trans _ ht (optOf hG hμ hν t)
  have e1 := card_none_add μ
  have e2 := card_none_add ν
  have heq := Finset.eq_of_subset_of_card_le hsubset (by omega)
  have : s ∈ Finset.univ.filter (fun t => ν t = none) := by simp [hνs]
  rw [← heq] at this
  simpa using this
theorem stable_transfer (hG : GoodProfile Ch cap) {Q Q' : PreferenceProfile Student School}
    {ν : Matching Student School} (hst : StableFor Ch Q ν)
    (hIR : ∀ t, leO (Q' t) (ν t) none)
    (hD : ∀ c t, leO (Q' t) (some c) (ν t) → leO (Q t) (some c) (ν t)) :
    StableFor Ch Q' ν := by
  refine ⟨hIR, fun c => ?_⟩
  have h1 : demandAt Q' ν c ⊆ demandAt Q ν c := by
    intro t ht; rw [mem_demandAt] at ht ⊢; exact hD c t ht
  have h2 : Ch c (demandAt Q ν c) ⊆ demandAt Q' ν c := by
    rw [← hst.2 c]
    intro t ht; rw [mem_assignedTo] at ht; rw [mem_demandAt, ht]; exact leO_refl _ _
  rw [pi_irs (hG.pathIndep c) h2 h1, ← hst.2 c]
theorem upd_self (P : PreferenceProfile Student School) (s : Student)
    (L : LinearOrder (Option School)) : Function.update P s L s = L := Function.update_self _ _ _
theorem upd_ne (P : PreferenceProfile Student School) {s t : Student}
    (L : LinearOrder (Option School)) (h : t ≠ s) : Function.update P s L t = P t :=
  Function.update_of_ne h _ _
end main
end DAThy
open DAThy
variable {Student School : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype School] [DecidableEq School]
theorem da_exists {Ch : SchoolChoiceProfile Student School} {cap : School → ℕ}
    (h : GoodProfile Ch cap) (P : PreferenceProfile Student School) :
    ∃ μ, IsDAOutcome Ch P μ := by
  obtain ⟨n, hfix⟩ := exists_fixed (P := P) h
  exact ⟨matchOf _, _, iter_reach n, hfix, realizes (inv_iter h n)⟩
theorem da_stable {Ch : SchoolChoiceProfile Student School} {cap : School → ℕ}
    (h : GoodProfile Ch cap) {P : PreferenceProfile Student School} {μ : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) : StableFor Ch P μ := stableOf h hμ
theorem da_student_optimal {Ch : SchoolChoiceProfile Student School} {cap : School → ℕ}
    (h : GoodProfile Ch cap) {P : PreferenceProfile Student School}
    {μ ν : Matching Student School} (hμ : IsDAOutcome Ch P μ) (hν : StableFor Ch P ν) :
    ∀ s, studentWeaklyPrefers P s (μ s) (ν s) := optOf h hμ hν
theorem da_unique {Ch : SchoolChoiceProfile Student School}
    {P : PreferenceProfile Student School} {μ μ' : Matching Student School}
    (hμ : IsDAOutcome Ch P μ) (hμ' : IsDAOutcome Ch P μ') : μ = μ' := by
  obtain ⟨st1, hr1, hf1, hre1⟩ := hμ
  obtain ⟨st2, hr2, hf2, hre2⟩ := hμ'
  obtain ⟨n, rfl⟩ := reach_iter hr1
  obtain ⟨m, rfl⟩ := reach_iter hr2
  have key : ∀ a b, nextDAState Ch P ((nextDAState Ch P)^[a] initialDAState) =
      (nextDAState Ch P)^[a] initialDAState →
      (nextDAState Ch P)^[a + b] initialDAState = (nextDAState Ch P)^[a] initialDAState := by
    intro a b hab
    rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed hab]
  have heq : (nextDAState Ch P)^[n] (initialDAState (Student := Student) (School := School)) =
      (nextDAState Ch P)^[m] initialDAState := by
    rcases le_total n m with hnm | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact (key n k hf1).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact key m k hf2
  rw [heq] at hre1
  funext s
  cases hs : μ s with
  | none => exact ((hre2.2 s).2 ((hre1.2 s).1 hs)).symm
  | some c => exact ((hre2.1 s c).2 ((hre1.1 s c).1 hs)).symm
theorem da_strategyProof {Ch : SchoolChoiceProfile Student School} {cap : School → ℕ}
    (h : GoodProfile Ch cap) (φ : Mechanism Student School)
    (hφ : IsDeferredAcceptanceMechanism Ch φ) : StrategyProof φ := by
  intro P s L
  show leO (P s) (φ P s) (φ (Function.update P s L) s)
  have hstμ := da_stable h (hφ P)
  have hstμ' := da_stable h (hφ (Function.update P s L))
  by_contra hcon
  rw [not_leO_iff] at hcon
  have hIRμ : leO (P s) (φ P s) none := hstμ.1 s
  obtain ⟨c, hc⟩ : ∃ c, φ (Function.update P s L) s = some c := by
    cases hx : φ (Function.update P s L) s with
    | none =>
      rw [hx] at hcon
      exact absurd (ltO_of_ltO_of_leO _ hcon hIRμ) (ltO_irrefl _ _)
    | some c => exact ⟨c, rfl⟩
  rw [hc] at hcon
  have hcacc : ltO (P s) (some c) none := ltO_of_ltO_of_leO _ hcon hIRμ
  have hst'' : StableFor Ch (Function.update P s (onlyOrd c)) (φ (Function.update P s L)) := by
    apply stable_transfer h hstμ'
    · intro t
      by_cases ht : t = s
      · subst ht; rw [upd_self, hc]; exact leO_of_ltO _ (onlyOrd_c_le_none c)
      · rw [upd_ne _ _ ht]; have : leO (Function.update P s L t) (φ (Function.update P s L) t) none := hstμ'.1 t
        rw [upd_ne _ _ ht] at this; exact this
    · intro d t ht'
      by_cases ht : t = s
      · subst ht
        rw [upd_self, hc] at ht'
        rw [hc, onlyOrd_le_c c ht']
        exact leO_refl _ _
      · rw [upd_ne _ _ ht] at ht' ⊢; exact ht'
  obtain ⟨νT, hνT⟩ := da_exists h (Function.update P s (truncOrd (P s) c))
  have hstT := da_stable h hνT
  have hmatch : νT s ≠ none := by
    intro hnone
    have hst2 : StableFor Ch (Function.update P s (onlyOrd c)) νT := by
      apply stable_transfer h hstT
      · intro t
        by_cases ht : t = s
        · subst ht; rw [hnone]; exact leO_refl _ _
        · rw [upd_ne _ _ ht]
          have : leO (Function.update P s (truncOrd (P s) c) t) (νT t) none := hstT.1 t
          rw [upd_ne _ _ ht] at this; exact this
      · intro d t ht'
        by_cases ht : t = s
        · subst ht
          rw [upd_self, hnone] at ht'
          rw [upd_self, hnone]
          rcases onlyOrd_le_none c ht' with h1 | h1
          · rw [h1]; exact (truncOrd_le_none (P t) c hcacc c).2 (leO_refl _ _)
          · exact absurd h1 (Option.some_ne_none d)
        · rw [upd_ne _ _ ht] at ht' ⊢; exact ht'
    obtain ⟨μ0, hμ0⟩ := da_exists h (Function.update P s (onlyOrd c))
    have e1 := (rural h hμ0 hst'' s)
    have e2 := (rural h hμ0 hst2 s)
    have : φ (Function.update P s L) s = none := e1.1 (e2.2 hnone)
    rw [hc] at this
    exact Option.some_ne_none c this
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hmatch
  have heT : leO (P s) (some e) (some c) := by
    have : leO (Function.update P s (truncOrd (P s) c) s) (νT s) none := hstT.1 s
    rw [he, upd_self] at this
    exact (truncOrd_le_none (P s) c hcacc e).1 this
  have hstP : StableFor Ch P νT := by
    apply stable_transfer h hstT
    · intro t
      by_cases ht : t = s
      · subst ht; rw [he]; exact leO_trans _ heT (leO_of_ltO _ hcacc)
      · have : leO (Function.update P s (truncOrd (P s) c) t) (νT t) none := hstT.1 t
        rw [upd_ne _ _ ht] at this; exact this
    · intro d t ht'
      by_cases ht : t = s
      · subst ht
        rw [he] at ht' ⊢
        rw [upd_self]
        exact (truncOrd_le_of_le (P t) c hcacc heT (some d)).2 ht'
      · rw [upd_ne _ _ ht]; exact ht'
  have hopt : leO (P s) (φ P s) (νT s) := da_student_optimal h (hφ P) hstP s
  rw [he] at hopt
  exact ltO_irrefl _ _ (ltO_of_leO_of_ltO _ (leO_trans _ hopt heT) hcon)
theorem eq_da_of_stable_sp {Ch : SchoolChoiceProfile Student School} {cap : School → ℕ}
    (h : GoodProfile Ch cap) (φ : Mechanism Student School)
    (hst : ∀ P, StableFor Ch P (φ P)) (hsp : StrategyProof φ) :
    IsDeferredAcceptanceMechanism Ch φ := by
  intro P
  obtain ⟨μ, hμ⟩ := da_exists h P
  suffices hφμ : φ P = μ by rw [hφμ]; exact hμ
  by_contra hne
  obtain ⟨s, hs⟩ : ∃ s, φ P s ≠ μ s := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hopt : leO (P s) (μ s) (φ P s) := da_student_optimal h hμ (hst P) s
  have hlt : ltO (P s) (μ s) (φ P s) := ltO_of_leO_of_ne _ hopt (Ne.symm hs)
  have hIR : leO (P s) (φ P s) none := (hst P).1 s
  obtain ⟨c, hc⟩ : ∃ c, μ s = some c := by
    cases hx : μ s with
    | none =>
      rw [hx] at hlt
      exact absurd (ltO_of_ltO_of_leO _ hlt hIR) (ltO_irrefl _ _)
    | some c => exact ⟨c, rfl⟩
  have hstμ := da_stable h hμ
  have hμ'' : StableFor Ch (Function.update P s (onlyOrd c)) μ := by
    apply stable_transfer h hstμ
    · intro t
      by_cases ht : t = s
      · subst ht; rw [upd_self, hc]; exact leO_of_ltO _ (onlyOrd_c_le_none c)
      · rw [upd_ne _ _ ht]; exact hstμ.1 t
    · intro d t ht'
      by_cases ht : t = s
      · subst ht
        rw [upd_self, hc] at ht'
        rw [hc, onlyOrd_le_c c ht']
        exact leO_refl _ _
      · rw [upd_ne _ _ ht] at ht'; exact ht'
  have hφ'' := hst (Function.update P s (onlyOrd c))
  obtain ⟨μ0, hμ0⟩ := da_exists h (Function.update P s (onlyOrd c))
  have e1 := rural h hμ0 hμ'' s
  have e2 := rural h hμ0 hφ'' s
  have hφs : φ (Function.update P s (onlyOrd c)) s = some c := by
    have h1 : φ (Function.update P s (onlyOrd c)) s ≠ none := by
      intro h0
      have := e1.1 (e2.2 h0)
      rw [hc] at this
      exact Option.some_ne_none c this
    have h2 : leO (onlyOrd c) (φ (Function.update P s (onlyOrd c)) s) none := by
      have : leO (Function.update P s (onlyOrd c) s) (φ (Function.update P s (onlyOrd c)) s) none :=
        hφ''.1 s
      rw [upd_self] at this; exact this
    rcases onlyOrd_le_none c h2 with h3 | h3
    · exact h3
    · exact absurd h3 h1
  have hsp' : leO (P s) (φ P s) (φ (Function.update P s (onlyOrd c)) s) := hsp P s (onlyOrd c)
  rw [hφs, ← hc] at hsp'
  exact ltO_irrefl _ _ (ltO_of_ltO_of_leO _ hlt hsp')
end DistPrefMarket
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DistPrefMarket.T5
open DistPrefMarket
variable {Student School : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype School] [DecidableEq School]
lemma mem_assignedTo {μ : Matching Student School} {c : School} {s : Student} :
    s ∈ assignedTo μ c ↔ μ s = some c := by
  unfold assignedTo; simp
lemma mem_demandAt {P : PreferenceProfile Student School} {μ : Matching Student School}
    {c : School} {s : Student} :
    s ∈ demandAt P μ c ↔ studentWeaklyPrefers P s (some c) (μ s) := by
  unfold demandAt; simp
lemma weak_refl (P : PreferenceProfile Student School) (s : Student) (a : Option School) :
    studentWeaklyPrefers P s a a := by
  unfold studentWeaklyPrefers; let _ := P s; exact le_refl a
lemma strict_of_weak_ne {P : PreferenceProfile Student School} {s : Student}
    {a b : Option School} (h : studentWeaklyPrefers P s a b) (hne : a ≠ b) :
    studentPrefers P s a b := by
  unfold studentWeaklyPrefers at h; unfold studentPrefers; letI := P s
  exact lt_of_le_of_ne h hne
lemma weak_of_strict {P : PreferenceProfile Student School} {s : Student}
    {a b : Option School} (h : studentPrefers P s a b) : studentWeaklyPrefers P s a b := by
  unfold studentPrefers at h; unfold studentWeaklyPrefers; letI := P s
  exact le_of_lt h
lemma ne_of_strict {P : PreferenceProfile Student School} {s : Student}
    {a b : Option School} (h : studentPrefers P s a b) : a ≠ b := by
  unfold studentPrefers at h; letI := P s
  exact ne_of_lt h
lemma dcp_apply (M : Market Student School) (c : School) :
    distributionalChoiceProfile M c = distributionalChoice (M.schoolModel c) (M.priority c) := rfl
lemma goodProfile (M : Market Student School)
    (hstruct : ∀ c, HasUpperBound (M.schoolModel c) ∧
      HasMaximizer (M.schoolModel c) ∧ HasCoherence (M.schoolModel c)) :
    GoodProfile (distributionalChoiceProfile M) M.capacity where
  subset := fun c X => dc_subset _ X
  card_le := fun c X => by
    rw [dcp_apply, dc_card]; exact min_le_left _ _
  pathIndep := fun c => dc_pathIndependent (hstruct c).1 (hstruct c).2.1 (hstruct c).2.2 _
  sizeMono := fun c X Y h => by
    rw [dcp_apply, dc_card, dc_card]
    exact min_le_min_left _ (Finset.card_le_card h)
lemma key (M : Market Student School)
    (hstruct : ∀ c, HasUpperBound (M.schoolModel c) ∧
      HasMaximizer (M.schoolModel c) ∧ HasCoherence (M.schoolModel c))
    (P : PreferenceProfile Student School) (μ : Matching Student School)
    (hmat : IsMatching M μ) :
    (∀ c, assignedTo μ c = distributionalChoiceProfile M c (demandAt P μ c)) ↔
      MatchingNonWasteful M P μ ∧ MatchingDistributionallyMaximal M P μ ∧
        MatchingFreeOfJustifiedEnvy M P μ := by
  constructor
  · intro hst
    refine ⟨?_, ?_, ?_⟩
    · intro c s hs
      have hX := hst c
      rw [dcp_apply] at hX
      have hcard := dc_card (M := M.schoolModel c) (M.priority c) (demandAt P μ c)
      rw [← hX] at hcard
      have hsD : s ∈ demandAt P μ c := mem_demandAt.mpr (weak_of_strict hs)
      have hsX : s ∉ assignedTo μ c := fun h =>
        ne_of_strict hs (mem_assignedTo.mp h).symm
      have hsub : assignedTo μ c ⊆ demandAt P μ c := by
        rw [hX]; exact dc_subset _ _
      have hlt : (assignedTo μ c).card < (demandAt P μ c).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hsX (h ▸ hsD)⟩)
      show (assignedTo μ c).card = (M.schoolModel c).q
      rcases min_choice (M.schoolModel c).q (demandAt P μ c).card with h | h
      · rw [hcard, h]
      · rw [h] at hcard; omega
    · intro c A hA hcard
      have hX := hst c
      rw [dcp_apply] at hX
      have hF := dc_mem_frontier (M := M.schoolModel c) (M.priority c) (demandAt P μ c)
      rw [← hX] at hF
      exact frontier_not_dom hF ⟨hA, by rw [hcard]; exact hF.1.2⟩
    · intro c s s' hne hs hs' hpref
      have hX := hst c
      rw [dcp_apply] at hX
      have hsX : s ∈ assignedTo μ c := mem_assignedTo.mpr hs
      have hs'D : s' ∈ demandAt P μ c := mem_demandAt.mpr (weak_of_strict hs')
      have hs'X : s' ∉ assignedTo μ c := fun h =>
        ne_of_strict hs' (mem_assignedTo.mp h).symm
      rw [hX] at hsX hs'X hpref
      exact dc_fje (M := M.schoolModel c) (M.priority c) _ s s' hsX
        (Finset.mem_sdiff.mpr ⟨hs'D, hs'X⟩) hpref
  · rintro ⟨hnw, hdm, hfje⟩ c
    rw [dcp_apply]
    obtain ⟨hub, hmax, -⟩ := hstruct c
    set X := assignedTo μ c with hXdef
    set A := demandAt P μ c with hAdef
    have hXA : X ⊆ A := by
      intro s hs
      rw [hAdef, mem_demandAt, (mem_assignedTo.mp hs)]
      exact weak_refl P s _
    have hnwX : X ∈ nonwastefulSets (M.schoolModel c) A := by
      refine ⟨hXA, ?_⟩
      by_cases h : ∃ s ∈ A, s ∉ X
      · obtain ⟨s, hsA, hsX⟩ := h
        have hpre : studentPrefers P s (some c) (μ s) :=
          strict_of_weak_ne (mem_demandAt.mp hsA) (fun h => hsX (mem_assignedTo.mpr h.symm))
        have hq : X.card = M.capacity c := hnw c s hpre
        have hle : M.capacity c ≤ A.card := hq ▸ Finset.card_le_card hXA
        show X.card = min (M.capacity c) A.card
        rw [min_eq_left hle, hq]
      · push Not at h
        have hXeq : X = A := Finset.Subset.antisymm hXA h
        have hle : A.card ≤ M.capacity c := hXeq ▸ hmat c
        show X.card = min (M.capacity c) A.card
        rw [min_eq_right hle, hXeq]
    have hF : X ∈ frontier (M.schoolModel c) A := by
      refine ⟨hnwX, ?_⟩
      rintro ⟨C, hC, hCX⟩
      exact hdm c C hC.1 (by rw [hC.2, hnwX.2]) hCX
    apply eq_dc_of_frontier_fje hub hmax (M.priority c) hF
    intro s hs s' hs' hpref
    rw [Finset.mem_sdiff] at hs'
    have hne : s ≠ s' := fun h => hs'.2 (h ▸ hs)
    have hpre : studentPrefers P s' (some c) (μ s') :=
      strict_of_weak_ne (mem_demandAt.mp hs'.1) (fun h => hs'.2 (mem_assignedTo.mpr h.symm))
    exact hfje c s s' hne (mem_assignedTo.mp hs) hpre hpref
end DistPrefMarket.T5
open DistPrefMarket DistPrefMarket.T5 in
theorem solution {Student School : Type*} [Fintype Student] [DecidableEq Student]
    [Fintype School] [DecidableEq School] (M : Market Student School)
    (hstruct : ∀ c, HasUpperBound (M.schoolModel c) ∧
      HasMaximizer (M.schoolModel c) ∧ HasCoherence (M.schoolModel c))
    (φ : Mechanism Student School) (hφ : IsMechanism M φ) :
    (MechanismNonWasteful M φ ∧ MechanismDistributionallyMaximal M φ ∧
      MechanismIndividuallyRational φ ∧ StrategyProof φ ∧
      MechanismFreeOfJustifiedEnvy M φ) ↔
      IsDeferredAcceptanceMechanism (distributionalChoiceProfile M) φ := by
  have hgood := goodProfile M hstruct
  constructor
  · rintro ⟨hnw, hdm, hir, hsp, hfje⟩
    exact eq_da_of_stable_sp hgood φ
      (fun P => ⟨hir P, (key M hstruct P (φ P) (hφ P)).2 ⟨hnw P, hdm P, hfje P⟩⟩) hsp
  · intro hda
    have hst : ∀ P, StableFor (distributionalChoiceProfile M) P (φ P) :=
      fun P => da_stable hgood (hda P)
    have hk : ∀ P, _ := fun P => (key M hstruct P (φ P) (hφ P)).1 (hst P).2
    exact ⟨fun P => (hk P).1, fun P => (hk P).2.1, fun P => (hst P).1,
      da_strategyProof hgood φ hda, fun P => (hk P).2.2⟩
