-- Prove2me | solution 1 for RecGaussColoring.Main.DN.approx_is_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:40:40.095169+00:00
-- url     : https://prove2.me/submissions/7edf75cb-3a44-46bf-8268-b6a22f7703d7

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN.DN5

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable (I : Graph3)

section bfs
variable (W : Finset (Fin I.n)) (v : Fin I.n)

theorem bfs_succ (i : ℕ) : bfs I W v (i+1) = bfsStep I W (bfs I W v i) := by
  simp only [bfs]; rw [Function.iterate_succ_apply']

theorem layer_succ (i : ℕ) : layer I W v (i+1) = nbSetIn I W (layer I W v i) \ ball I W v i := by
  unfold layer ball; rw [bfs_succ]; rfl

theorem ball_succ (i : ℕ) : ball I W v (i+1) = ball I W v i ∪ layer I W v (i+1) := by
  unfold layer ball; rw [bfs_succ]; rfl

theorem layer_zero : layer I W v 0 = {v} := rfl
theorem ball_zero : ball I W v 0 = {v} := rfl

theorem layer_sub_ball (i : ℕ) : layer I W v i ⊆ ball I W v i := by
  cases i with
  | zero => rw [layer_zero, ball_zero]
  | succ i => rw [ball_succ]; exact Finset.subset_union_right

theorem ball_mono {i j : ℕ} (h : i ≤ j) : ball I W v i ⊆ ball I W v j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (by rw [ball_succ]; exact Finset.subset_union_left)

theorem ball_sub (hv : v ∈ W) (i : ℕ) : ball I W v i ⊆ W := by
  induction i with
  | zero => rw [ball_zero]; exact Finset.singleton_subset_iff.2 hv
  | succ i ih =>
    rw [ball_succ, layer_succ]
    refine Finset.union_subset ih ?_
    intro x hx; exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1

theorem layer_sub (hv : v ∈ W) (i : ℕ) : layer I W v i ⊆ W :=
  (layer_sub_ball I W v i).trans (ball_sub I W v hv i)

theorem mem_ball_iff (i : ℕ) (x : Fin I.n) : x ∈ ball I W v i ↔ ∃ j ≤ i, x ∈ layer I W v j := by
  induction i with
  | zero =>
    constructor
    · intro hx; exact ⟨0, le_rfl, by rw [layer_zero]; rwa [ball_zero] at hx⟩
    · rintro ⟨j, hj, hx⟩
      have : j = 0 := by omega
      subst this; rw [ball_zero]; rwa [layer_zero] at hx
  | succ i ih =>
    rw [ball_succ, Finset.mem_union, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, by omega, hx⟩
      · exact ⟨i+1, le_rfl, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.lt_or_ge j (i+1) with h | h
      · exact Or.inl ⟨j, by omega, hx⟩
      · right
        have : j = i+1 := by omega
        subst this; exact hx

theorem layer_disj {i j : ℕ} {x : Fin I.n} (hi : x ∈ layer I W v i) (hj : x ∈ layer I W v j) :
    i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [layer_succ] at hj
    exact (Finset.mem_sdiff.1 hj).2 (ball_mono I W v (by omega : i ≤ j') (layer_sub_ball I W v i hi))
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [layer_succ] at hi
    exact (Finset.mem_sdiff.1 hi).2 (ball_mono I W v (by omega : j ≤ i') (layer_sub_ball I W v j hj))

theorem layer_parent {i : ℕ} {x : Fin I.n} (hx : x ∈ layer I W v (i+1)) :
    ∃ y ∈ layer I W v i, I.G.Adj y x := by
  rw [layer_succ] at hx
  exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2

theorem adj_layer (hv : v ∈ W) {j : ℕ} {x y : Fin I.n} (hx : x ∈ layer I W v j) (hy : y ∈ W)
    (hxy : I.G.Adj x y) :
    y ∈ layer I W v (j-1) ∨ y ∈ layer I W v j ∨ y ∈ layer I W v (j+1) := by
  by_cases hb : y ∈ ball I W v j
  · obtain ⟨j', hj', hy'⟩ := (mem_ball_iff I W v j y).1 hb
    have hxb : x ∈ ball I W v (j'+1) := by
      by_cases hxb' : x ∈ ball I W v j'
      · exact ball_mono I W v (by omega) hxb'
      · rw [ball_succ, layer_succ]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.2
          ⟨Finset.mem_filter.2 ⟨layer_sub I W v hv j hx, y, hy', hxy.symm⟩, hxb'⟩)
    obtain ⟨j'', hj'', hx''⟩ := (mem_ball_iff I W v _ x).1 hxb
    have := layer_disj I W v hx hx''
    rcases (by omega : j' = j - 1 ∨ j' = j) with h | h
    · left; rw [← h]; exact hy'
    · right; left; rw [← h]; exact hy'
  · right; right
    rw [layer_succ]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hy, x, hx, hxy⟩, hb⟩

theorem firstIn_spec {p : Fin I.n → Prop} {y : Fin I.n} (h : firstIn I p = some y) : p y := by
  unfold firstIn at h
  simpa using List.find?_some h

theorem firstIn_exists {p : Fin I.n → Prop} (h : ∃ y, p y) : ∃ y, firstIn I p = some y := by
  unfold firstIn
  cases hf : (List.finRange I.n).find? (fun x => decide (p x)) with
  | none =>
    obtain ⟨y, hy⟩ := h
    rw [List.find?_eq_none] at hf
    exfalso
    have := hf y (List.mem_finRange y)
    simp only [decide_eq_true_eq] at this
    exact this hy
  | some z => exact ⟨z, rfl⟩

theorem parentOf_spec {i : ℕ} {x : Fin I.n} (hx : x ∈ layer I W v (i+1)) :
    parentOf I W v i x ∈ layer I W v i ∧ I.G.Adj x (parentOf I W v i x) := by
  obtain ⟨y, hy, hyx⟩ := layer_parent I W v hx
  obtain ⟨z, hz⟩ := firstIn_exists I (p := fun y => y ∈ layer I W v i ∧ I.G.Adj x y) ⟨y, hy, hyx.symm⟩
  have := firstIn_spec I hz
  simp only [parentOf, hz, Option.getD_some]
  exact this

theorem anc_mem {i : ℕ} {x : Fin I.n} (hx : x ∈ layer I W v i) :
    ∀ k ≤ i, anc I W v i x k ∈ layer I W v (i - k) := by
  intro k
  induction k with
  | zero => intro _; simpa [anc] using hx
  | succ k ih =>
    intro hk
    have h2 : anc I W v i x k ∈ layer I W v ((i - (k+1)) + 1) := by
      rw [show i - (k+1) + 1 = i - k by omega]; exact ih (by omega)
    simp only [anc]
    exact (parentOf_spec I W v h2).1

theorem anc_adj {i : ℕ} {x : Fin I.n} (hx : x ∈ layer I W v i) {k : ℕ} (hk : k < i) :
    I.G.Adj (anc I W v i x k) (anc I W v i x (k+1)) := by
  have h2 : anc I W v i x k ∈ layer I W v ((i - (k+1)) + 1) := by
    rw [show i - (k+1) + 1 = i - k by omega]; exact anc_mem I W v hx k hk.le
  simp only [anc]
  exact (parentOf_spec I W v h2).2

theorem intraEdge_none {l : ℕ} (h : intraEdge I W v l = none) :
    ∀ i ≤ l, ∀ a ∈ layer I W v i, ∀ b ∈ layer I W v i, ¬ I.G.Adj a b := by
  intro i hi a ha b hb hab
  unfold intraEdge at h
  rw [List.findSome?_eq_none_iff] at h
  have h1 := h i (List.mem_range.2 (by omega))
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 a (List.mem_finRange a)
  rw [List.findSome?_eq_none_iff] at h2
  have h3 := h2 b (List.mem_finRange b)
  simp [ha, hb, hab] at h3

theorem intraEdge_some {l : ℕ} {e : ℕ × Fin I.n × Fin I.n} (h : intraEdge I W v l = some e) :
    e.1 ≤ l ∧ e.2.1 ∈ layer I W v e.1 ∧ e.2.2 ∈ layer I W v e.1 ∧ I.G.Adj e.2.1 e.2.2 := by
  unfold intraEdge at h
  obtain ⟨i, hi, h1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a, -, h2⟩ := List.exists_of_findSome?_eq_some h1
  obtain ⟨b, -, h3⟩ := List.exists_of_findSome?_eq_some h2
  split_ifs at h3 with hc
  obtain rfl : (i, a, b) = e := Option.some.inj h3
  exact ⟨Nat.lt_succ_iff.1 (List.mem_range.1 hi), hc⟩

theorem mem_altLayers {i : ℕ} {x : Fin I.n} :
    x ∈ altLayers I W v i ↔ ∃ j ≤ i, j % 2 = i % 2 ∧ x ∈ layer I W v j := by
  simp only [altLayers, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hp⟩, hx⟩; exact ⟨j, by omega, hp, hx⟩
  · rintro ⟨j, hj, hp, hx⟩; exact ⟨j, ⟨by omega, hp⟩, hx⟩

theorem altLayers_sub (hv : v ∈ W) (i : ℕ) : altLayers I W v i ⊆ W := by
  intro x hx
  obtain ⟨j, -, -, hx⟩ := (mem_altLayers I W v).1 hx
  exact layer_sub I W v hv j hx

theorem altLayers_zero : altLayers I W v 0 = {v} := by
  ext x; rw [mem_altLayers]; constructor
  · rintro ⟨j, hj, -, hx⟩
    have : j = 0 := by omega
    subst this; rwa [layer_zero] at hx
  · intro hx; exact ⟨0, le_rfl, rfl, by rw [layer_zero]; exact hx⟩

theorem nb_alt_sub (hv : v ∈ W) (l : ℕ)
    (hno : ∀ i ≤ l, ∀ a ∈ layer I W v i, ∀ b ∈ layer I W v i, ¬ I.G.Adj a b)
    (i : ℕ) (hi : i ≤ l) : nbSetIn I W (altLayers I W v i) ⊆ altLayers I W v (i+1) := by
  intro y hy
  obtain ⟨hyV, x, hx, hxy⟩ := Finset.mem_filter.1 hy
  obtain ⟨j, hj, hpar, hxj⟩ := (mem_altLayers I W v).1 hx
  rcases adj_layer I W v hv hxj hyV hxy with h | h | h
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; exact absurd hxy (hno 0 (by omega) x hxj y h)
    · exact (mem_altLayers I W v).2 ⟨j-1, by omega, by omega, h⟩
  · exact absurd hxy (hno j (by omega) x hxj y h)
  · exact (mem_altLayers I W v).2 ⟨j+1, by omega, by omega, h⟩

theorem alt_indep (hv : v ∈ W) (l : ℕ)
    (hno : ∀ i ≤ l, ∀ a ∈ layer I W v i, ∀ b ∈ layer I W v i, ¬ I.G.Adj a b)
    (i : ℕ) (hi : i ≤ l) : Independent I (altLayers I W v i) := by
  intro x hx y hy hxy
  obtain ⟨j, hj, hpj, hxj⟩ := (mem_altLayers I W v).1 hx
  obtain ⟨j', hj', hpj', hyj⟩ := (mem_altLayers I W v).1 hy
  have hyV : y ∈ W := layer_sub I W v hv j' hyj
  rcases adj_layer I W v hv hxj hyV hxy with h | h | h
  · have := layer_disj I W v h hyj
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; exact hno 0 (by omega) x hxj y h hxy
    · omega
  · exact hno j (by omega) x hxj y h hxy
  · have := layer_disj I W v h hyj; omega

end bfs

/-! ## Odd cycles -/

theorem path_sum (k : ℕ) (x y : ℕ → ℕ) (hx : ∀ j < k, x j + x (j+1) ≤ 1)
    (hy : ∀ j < k, y j + y (j+1) ≤ 1) (hk : y k = x k) (h0 : x 0 + y 0 ≤ 1) :
    (∑ j ∈ Finset.range (k+1), x j) + ∑ j ∈ Finset.range k, y j ≤ k := by
  have e1 : ∑ j ∈ Finset.range k, (x j + x (j+1)) ≤ k := by
    calc _ ≤ ∑ j ∈ Finset.range k, 1 := Finset.sum_le_sum (fun j hj => hx j (Finset.mem_range.1 hj))
      _ = k := by simp
  have e2 : ∑ j ∈ Finset.range k, (y j + y (j+1)) ≤ k := by
    calc _ ≤ ∑ j ∈ Finset.range k, 1 := Finset.sum_le_sum (fun j hj => hy j (Finset.mem_range.1 hj))
      _ = k := by simp
  rw [Finset.sum_add_distrib] at e1 e2
  have x3 := Finset.sum_range_succ x k
  have x4 := Finset.sum_range_succ' x k
  have y3 := Finset.sum_range_succ y k
  have y4 := Finset.sum_range_succ' y k
  omega

theorem cycle_bound (V : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ V) (l i : ℕ) (a b : Fin I.n)
    (ha : a ∈ layer I V v i) (hb : b ∈ layer I V v i) (hab : I.G.Adj a b) (hil : i ≤ l)
    (R : Finset (Fin I.n)) (hR : Independent I R) :
    oddCycle I V v i a b ⊆ V ∧ (oddCycle I V v i a b).Nonempty ∧
      (2 * (l:ℝ) + 1) * ((R ∩ oddCycle I V v i a b).card : ℝ) ≤
        (l:ℝ) * ((oddCycle I V v i a b).card : ℝ) := by
  set P : ℕ → Prop := fun h => anc I V v i a (i - h) = anc I V v i b (i - h) with hPdef
  set hh := Nat.findGreatest P i with hhdef
  set k := i - hh with hkdef
  have hC : oddCycle I V v i a b =
      (Finset.range (k+1)).image (anc I V v i a) ∪ (Finset.range (k+1)).image (anc I V v i b) := rfl
  have hmemA : ∀ j ≤ i, anc I V v i a j ∈ layer I V v (i - j) := anc_mem I V v ha
  have hmemB : ∀ j ≤ i, anc I V v i b j ∈ layer I V v (i - j) := anc_mem I V v hb
  have hP0 : P 0 := by
    show anc I V v i a (i - 0) = anc I V v i b (i - 0)
    have h1 := hmemA (i - 0) (by omega)
    have h2 := hmemB (i - 0) (by omega)
    rw [show i - (i - 0) = 0 by omega, layer_zero, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hPh : P hh := Nat.findGreatest_spec (Nat.zero_le i) hP0
  have hhle : hh ≤ i := Nat.findGreatest_le i
  have hab' : a ≠ b := hab.ne
  have hhlt : hh < i := by
    rcases Nat.lt_or_ge hh i with h | h
    · exact h
    · exfalso
      have hhi : hh = i := le_antisymm hhle h
      have h' : P i := hhi ▸ hPh
      have h'' : anc I V v i a 0 = anc I V v i b 0 := by
        have := h'; simp only [hPdef, Nat.sub_self] at this; exact this
      exact hab' h''
  have hne : ∀ j < k, anc I V v i a j ≠ anc I V v i b j := by
    intro j hj heq
    have hgt : hh < i - j := by omega
    have := Nat.findGreatest_is_greatest hgt (by omega : i - j ≤ i)
    apply this
    show anc I V v i a (i - (i - j)) = anc I V v i b (i - (i - j))
    rw [show i - (i - j) = j by omega]; exact heq
  have htop : anc I V v i b k = anc I V v i a k := hPh.symm
  have hsubA : ∀ j ≤ k, anc I V v i a j ∈ V := fun j hj => layer_sub I V v hv _ (hmemA j (by omega))
  have hsubB : ∀ j ≤ k, anc I V v i b j ∈ V := fun j hj => layer_sub I V v hv _ (hmemB j (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [hC]; intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hsubA j (by rw [Finset.mem_range] at hj; omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hsubB j (by rw [Finset.mem_range] at hj; omega)
  · rw [hC]; exact ⟨anc I V v i a 0, Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, by simp, rfl⟩)⟩
  · let x : ℕ → ℕ := fun j => if anc I V v i a j ∈ R then 1 else 0
    let y : ℕ → ℕ := fun j => if anc I V v i b j ∈ R then 1 else 0
    have hupper : (R ∩ oddCycle I V v i a b).card ≤
        (∑ j ∈ Finset.range (k+1), x j) + ∑ j ∈ Finset.range k, y j := by
      have hsub : R ∩ oddCycle I V v i a b ⊆
          ((Finset.range (k+1)).filter (fun j => anc I V v i a j ∈ R)).image (anc I V v i a) ∪
          ((Finset.range k).filter (fun j => anc I V v i b j ∈ R)).image (anc I V v i b) := by
        intro z hz
        rw [Finset.mem_inter, hC] at hz
        obtain ⟨hzR, hz⟩ := hz
        rcases Finset.mem_union.1 hz with hz | hz
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hzR⟩, rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
          rw [Finset.mem_range] at hj
          rcases Nat.lt_or_ge j k with hjk | hjk
          · exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hjk, hzR⟩, rfl⟩)
          · have hjk' : j = k := by omega
            rw [hjk', htop] at hzR ⊢
            exact Finset.mem_union_left _
              (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hzR⟩, rfl⟩)
      calc (R ∩ oddCycle I V v i a b).card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ ((Finset.range (k+1)).filter (fun j => anc I V v i a j ∈ R)).card +
            ((Finset.range k).filter (fun j => anc I V v i b j ∈ R)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
        _ = _ := by rw [Finset.card_filter, Finset.card_filter]
    have hRadj : ∀ u w, I.G.Adj u w → (if u ∈ R then 1 else 0) + (if w ∈ R then 1 else 0) ≤ (1:ℕ) := by
      intro u w huw
      by_cases hu : u ∈ R <;> by_cases hw : w ∈ R
      · exact absurd huw (hR u hu w hw)
      all_goals simp [hu, hw]
    have hsum := path_sum k x y
      (fun j hj => hRadj _ _ (anc_adj I V v ha (by omega)))
      (fun j hj => hRadj _ _ (anc_adj I V v hb (by omega)))
      (by show (if anc I V v i b k ∈ R then 1 else 0) = (if anc I V v i a k ∈ R then 1 else 0)
          rw [htop])
      (hRadj _ _ hab)
    have hinjA : Set.InjOn (anc I V v i a) (Finset.range (k+1) : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
      have h1 := hmemA j1 (by omega)
      have h2 := hmemA j2 (by omega)
      rw [heq] at h1
      have := layer_disj I V v h1 h2; omega
    have hinjB : Set.InjOn (anc I V v i b) (Finset.range k : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
      have h1 := hmemB j1 (by omega)
      have h2 := hmemB j2 (by omega)
      rw [heq] at h1
      have := layer_disj I V v h1 h2; omega
    have hdisj : ((Finset.range (k+1)).image (anc I V v i a) ∩
        (Finset.range k).image (anc I V v i b)).card = 0 := by
      rw [Finset.card_eq_zero]
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hz
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.1 h2
      rw [Finset.mem_range] at hj1 hj2
      have m1 := hmemA j1 (by omega)
      have m2 := hmemB j2 (by omega)
      rw [heq] at m2
      have := layer_disj I V v m1 m2
      have hj : j1 = j2 := by omega
      subst hj
      exact hne j1 hj2 heq.symm
    have hcardC : 2 * k + 1 ≤ (oddCycle I V v i a b).card := by
      have h1 := Finset.card_union_add_card_inter ((Finset.range (k+1)).image (anc I V v i a))
        ((Finset.range k).image (anc I V v i b))
      rw [hdisj, Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB,
        Finset.card_range, Finset.card_range] at h1
      have h2 : (Finset.range (k+1)).image (anc I V v i a) ∪ (Finset.range k).image (anc I V v i b) ⊆
          oddCycle I V v i a b := by
        rw [hC]
        exact Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)))
      have := Finset.card_le_card h2
      omega
    have hRC : ((R ∩ oddCycle I V v i a b).card : ℝ) ≤ k := by exact_mod_cast hupper.trans hsum
    have hCc : (2 * (k:ℝ) + 1) ≤ (oddCycle I V v i a b).card := by exact_mod_cast hcardC
    have hkl : (k:ℝ) ≤ l := by exact_mod_cast (by omega : k ≤ l)
    have hl0 : (0:ℝ) ≤ l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRC (by positivity : (0:ℝ) ≤ 2 * l + 1),
      mul_le_mul_of_nonneg_left hCc hl0]

/-! ## Best layer -/

theorem foldl_mem (f : ℕ → ℕ → ℕ) (hf : ∀ b i, f b i = i ∨ f b i = b) (Q : ℕ → Prop) :
    ∀ (L : List ℕ) (b : ℕ), Q b → (∀ i ∈ L, Q i) → Q (L.foldl f b)
  | [], _, hb, _ => hb
  | i :: L, b, hb, hL => by
    simp only [List.foldl_cons]
    apply foldl_mem f hf Q L
    · rcases hf b i with h | h <;> rw [h]
      · exact hL i (by simp)
      · exact hb
    · intro j hj; exact hL j (List.mem_cons_of_mem _ hj)

theorem foldl_argmin (n s : ℕ → ℕ) :
    ∀ (L : List ℕ) (b : ℕ) (Q : ℕ → Prop), 0 < s b → (∀ j, Q j → n b * s j ≤ n j * s b) →
      0 < s (L.foldl (fun b i => if n i * s b < n b * s i then i else b) b) ∧
      ∀ j, (Q j ∨ j ∈ L) → n (L.foldl (fun b i => if n i * s b < n b * s i then i else b) b) * s j ≤
        n j * s (L.foldl (fun b i => if n i * s b < n b * s i then i else b) b)
  | [], b, Q, hb, hQ => ⟨hb, fun j hj => by
      rcases hj with hj | hj
      · exact hQ j hj
      · simp at hj⟩
  | i :: L, b, Q, hb, hQ => by
    simp only [List.foldl_cons]
    have hsi : n i * s b < n b * s i → 0 < s i := by
      intro h
      rcases Nat.eq_zero_or_pos (s i) with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
      · exact h0
    have key := foldl_argmin n s L (if n i * s b < n b * s i then i else b) (fun j => Q j ∨ j = i) ?_ ?_
    · refine ⟨key.1, fun j hj => key.2 j ?_⟩
      rcases hj with hj | hj
      · exact Or.inl (Or.inl hj)
      · rcases List.mem_cons.1 hj with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · split_ifs with h
      · exact hsi h
      · exact hb
    · intro j hj
      split_ifs with h
      · rcases hj with hj | rfl
        · have h1 : n i * s j * s b ≤ n j * s i * s b := by
            calc n i * s j * s b = (n i * s b) * s j := by ring
              _ ≤ (n b * s i) * s j := Nat.mul_le_mul_right _ h.le
              _ = (n b * s j) * s i := by ring
              _ ≤ (n j * s b) * s i := Nat.mul_le_mul_right _ (hQ j hj)
              _ = n j * s i * s b := by ring
          exact Nat.le_of_mul_le_mul_right h1 hb
        · exact le_rfl
      · rcases hj with hj | rfl
        · exact hQ j hj
        · exact not_lt.1 h

theorem best_layer (V : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ V) (l : ℕ)
    (hno : ∀ i ≤ l, ∀ a ∈ layer I V v i, ∀ b ∈ layer I V v i, ¬ I.G.Adj a b) :
    bestLayer I V v l ≤ l ∧ 0 < (altLayers I V v (bestLayer I V v l)).card ∧
    ((nbSetIn I V (altLayers I V v (bestLayer I V v l))).card : ℝ) ≤
      (V.card : ℝ) ^ (1 / ((l:ℝ) + 1)) * ((altLayers I V v (bestLayer I V v l)).card : ℝ) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (V.card : ℝ) ^ (1 / ((l:ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrpow : r ^ (l+1) = (V.card : ℝ) := by
    rw [hr, show (1 / ((l:ℝ)+1)) = ((l+1 : ℕ) : ℝ)⁻¹ by push_cast; ring]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
  let s : ℕ → ℕ := fun i => (altLayers I V v i).card
  let nn : ℕ → ℕ := fun i => (nbSetIn I V (altLayers I V v i)).card
  have hs0 : s 0 = 1 := by
    show (altLayers I V v 0).card = 1
    rw [altLayers_zero, Finset.card_singleton]
  have hnn_s : ∀ i ≤ l, nn i ≤ s (i+1) := fun i hi =>
    Finset.card_le_card (nb_alt_sub I V v hv l hno i hi)
  have hs_le : ∀ i, s i ≤ V.card := fun i => Finset.card_le_card (altLayers_sub I V v hv i)
  have hex : ∃ i, i ≤ l ∧ (nn i : ℝ) ≤ r * s i := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ i ≤ l + 1, r ^ i ≤ (s i : ℝ) := by
      intro i
      induction i with
      | zero => intro _; rw [hs0]; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hcon i (by omega)
        have h3 : (nn i : ℝ) ≤ s (i+1) := by exact_mod_cast hnn_s i (by omega)
        calc r ^ (i+1) = r * r ^ i := by ring
          _ ≤ r * s i := mul_le_mul_of_nonneg_left h1 hr0
          _ ≤ nn i := h2.le
          _ ≤ s (i+1) := h3
    have h1 := hgrow l (by omega)
    have h2 := hcon l le_rfl
    have h3 : (nn l : ℝ) ≤ s (l+1) := by exact_mod_cast hnn_s l le_rfl
    have h4 : (s (l+1) : ℝ) ≤ V.card := by exact_mod_cast hs_le (l+1)
    have h5 : r ^ (l+1) ≤ r * s l := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left h1 hr0
    linarith [hrpow]
  have hi := Nat.find_spec hex
  have hspos : 0 < s (Nat.find hex) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, hs0]; norm_num
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      have hjl : j ≤ l := by have := hi.1; omega
      have hlt := Nat.find_min hex (show j < Nat.find hex by omega)
      push Not at hlt
      have h2 := hlt hjl
      have h3 : (nn j : ℝ) ≤ s (j+1) := by exact_mod_cast hnn_s j hjl
      have h4 : (0:ℝ) ≤ r * s j := by positivity
      rw [hj]; exact_mod_cast (show (0:ℝ) < s (j+1) by linarith)
  have hbl : bestLayer I V v l =
      (List.range (l+1)).foldl (fun b i => if nn i * s b < nn b * s i then i else b) 0 := rfl
  have harg := foldl_argmin nn s (List.range (l+1)) 0 (fun _ => False) (by rw [hs0]; norm_num)
    (fun j hj => hj.elim)
  rw [← hbl] at harg
  have hle := harg.2 (Nat.find hex) (Or.inr (List.mem_range.2 (by have := hi.1; omega)))
  have hbll : bestLayer I V v l ≤ l := by
    rw [hbl]
    refine foldl_mem _ (fun b i => ?_) (· ≤ l) (List.range (l+1)) 0 (Nat.zero_le _)
      (fun i hi => by rw [List.mem_range] at hi; omega)
    by_cases h : nn i * s b < nn b * s i <;> simp [h]
  refine ⟨hbll, harg.1, ?_⟩
  have h1 : (nn (bestLayer I V v l) : ℝ) * s (Nat.find hex) ≤ nn (Nat.find hex) * s (bestLayer I V v l) := by
    exact_mod_cast hle
  have h2 : (nn (Nat.find hex) : ℝ) * s (bestLayer I V v l) ≤ (r * s (Nat.find hex)) * s (bestLayer I V v l) :=
    mul_le_mul_of_nonneg_right hi.2 (by positivity)
  have h3 : (nn (bestLayer I V v l) : ℝ) * s (Nat.find hex) ≤ (r * s (bestLayer I V v l)) * s (Nat.find hex) := by
    have : (r * s (Nat.find hex)) * s (bestLayer I V v l) = (r * s (bestLayer I V v l)) * s (Nat.find hex) := by ring
    linarith
  exact le_of_mul_le_mul_right h3 (by exact_mod_cast hspos)

/-! ## Potential argument -/

def phi (l : ℕ) (R V : Finset (Fin I.n)) : ℝ :=
  (2 * (l:ℝ) + 1) * ((R ∩ V).card : ℝ) - (l:ℝ) * (V.card : ℝ)

theorem phi_split (l : ℕ) (R V X : Finset (Fin I.n)) (hX : X ⊆ V) :
    phi I l R V = phi I l R (V \ X) + ((2 * (l:ℝ) + 1) * ((R ∩ X).card : ℝ) - (l:ℝ) * (X.card : ℝ)) := by
  have h1 := Finset.card_sdiff_add_card_inter V X
  have h2 := Finset.card_sdiff_add_card_inter (R ∩ V) X
  rw [Finset.inter_eq_right.2 hX] at h1
  have e1 : (R ∩ V) \ X = R ∩ (V \ X) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e2 : (R ∩ V) ∩ X = R ∩ X := by
    ext z; simp only [Finset.mem_inter]
    constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, hX h.2⟩, h.2⟩
  rw [e1, e2] at h2
  simp only [phi]
  have h1' : ((V \ X).card : ℝ) + X.card = V.card := by exact_mod_cast h1
  have h2' : ((R ∩ (V \ X)).card : ℝ) + (R ∩ X).card = (R ∩ V).card := by exact_mod_cast h2
  rw [← h1', ← h2']; ring

theorem card_union_disj {s t : Finset (Fin I.n)} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := by
  rw [← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty,
    add_zero]

def Inv (l : ℕ) (T R : Finset (Fin I.n)) (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n)) :
    Prop :=
  p.1 ⊆ T ∧ p.2.1 ⊆ T ∧ Disjoint p.2.1 p.1 ∧ Independent I p.2.1 ∧
  (∀ a ∈ p.2.1, ∀ x ∈ p.1, ¬ I.G.Adj a x) ∧
  phi I l R T ≤ ((l:ℝ) + 1) * (p.2.1.card : ℝ) * (1 + (T.card : ℝ) ^ (1 / ((l:ℝ) + 1))) + phi I l R p.1

theorem isStep_empty (l : ℕ) (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n))
    (h : ¬ p.1.Nonempty) : isStep I l p = p := by
  unfold isStep; rw [dif_neg h]

theorem step (l : ℕ) (T R : Finset (Fin I.n)) (hR : Independent I R)
    (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n)) (hp : Inv I l T R p) :
    Inv I l T R (isStep I l p) ∧ (p.1.Nonempty → (isStep I l p).1.card < p.1.card) := by
  obtain ⟨V, A, D⟩ := p
  obtain ⟨hVT, hAT, hdisj, hAind, hAV, hphi⟩ := hp
  dsimp only at hVT hAT hdisj hAind hAV hphi
  by_cases hne : V.Nonempty
  swap
  · rw [isStep_empty I l _ hne]
    exact ⟨⟨hVT, hAT, hdisj, hAind, hAV, hphi⟩, fun h => absurd h hne⟩
  have hvV : V.min' hne ∈ V := Finset.min'_mem _ _
  have hl : (0:ℝ) ≤ l := by positivity
  unfold isStep
  rw [dif_pos hne]
  split
  · rename_i e he
    obtain ⟨hil, ha, hb, hab⟩ := intraEdge_some I V (V.min' hne) he
    obtain ⟨hCV, hCne, hCb⟩ := cycle_bound I V (V.min' hne) hvV l e.1 e.2.1 e.2.2 ha hb hab hil R hR
    set C := oddCycle I V (V.min' hne) e.1 e.2.1 e.2.2 with hCdef
    have hsplit := phi_split I l R V C hCV
    have h1 := Finset.card_sdiff_add_card_inter V C
    rw [Finset.inter_eq_right.2 hCV] at h1
    have hCpos := hCne.card_pos
    refine ⟨⟨Finset.sdiff_subset.trans hVT, hAT,
      Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj, hAind,
      fun a ha x hx => hAV a ha x (Finset.sdiff_subset hx), ?_⟩, fun _ => by dsimp only; omega⟩
    dsimp only
    linarith
  · rename_i he
    have hno := intraEdge_none I V (V.min' hne) he
    obtain ⟨hbl, hspos, hbound⟩ := best_layer I V (V.min' hne) hvV l hno
    have hSind := alt_indep I V (V.min' hne) hvV l hno _ hbl
    have hSV := altLayers_sub I V (V.min' hne) hvV (bestLayer I V (V.min' hne) l)
    set S := altLayers I V (V.min' hne) (bestLayer I V (V.min' hne) l) with hS
    set N := nbSetIn I V S with hN
    have hNV : N ⊆ V := Finset.filter_subset _ _
    have hXV : S ∪ N ⊆ V := Finset.union_subset hSV hNV
    have hsplit := phi_split I l R V (S ∪ N) hXV
    have h1 := Finset.card_sdiff_add_card_inter V (S ∪ N)
    rw [Finset.inter_eq_right.2 hXV] at h1
    have hSX : S.card ≤ (S ∪ N).card := Finset.card_le_card Finset.subset_union_left
    have hRX : ((R ∩ (S ∪ N)).card : ℝ) ≤ (S ∪ N).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hXc : ((S ∪ N).card : ℝ) ≤ S.card + N.card := by exact_mod_cast Finset.card_union_le S N
    have hrV : (V.card : ℝ) ^ (1 / ((l:ℝ) + 1)) ≤ (T.card : ℝ) ^ (1 / ((l:ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Finset.card_le_card hVT) (by positivity)
    have hNc : (N.card : ℝ) ≤ (T.card : ℝ) ^ (1 / ((l:ℝ) + 1)) * S.card :=
      hbound.trans (mul_le_mul_of_nonneg_right hrV (by positivity))
    have hdAS : Disjoint A S := Finset.disjoint_of_subset_right hSV hdisj
    have hAS : ((A ∪ S).card : ℝ) = A.card + S.card := by exact_mod_cast card_union_disj I hdAS
    set ρ := (T.card : ℝ) ^ (1 / ((l:ℝ) + 1)) with hρ
    have hDX : (2 * (l:ℝ) + 1) * ((R ∩ (S ∪ N)).card : ℝ) - (l:ℝ) * ((S ∪ N).card : ℝ) ≤
        ((l:ℝ)+1) * S.card * (1 + ρ) := by
      have h1 : (2 * (l:ℝ) + 1) * ((R ∩ (S ∪ N)).card : ℝ) ≤ (2 * (l:ℝ) + 1) * (S ∪ N).card :=
        mul_le_mul_of_nonneg_left hRX (by positivity)
      have h2 : ((l:ℝ)+1) * (S ∪ N).card ≤ ((l:ℝ)+1) * (S.card + N.card) :=
        mul_le_mul_of_nonneg_left hXc (by positivity)
      have h3 : ((l:ℝ)+1) * N.card ≤ ((l:ℝ)+1) * (ρ * S.card) :=
        mul_le_mul_of_nonneg_left hNc (by positivity)
      nlinarith
    refine ⟨⟨Finset.sdiff_subset.trans hVT, Finset.union_subset hAT (hSV.trans hVT), ?_, ?_, ?_, ?_⟩,
      fun _ => by dsimp only; omega⟩
    · dsimp only
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj, ?_⟩
      rw [Finset.disjoint_left]
      intro s hs hs'
      exact (Finset.mem_sdiff.1 hs').2 (Finset.mem_union_left _ hs)
    · dsimp only
      intro x hx y hy hxy
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · exact hAind x hx y hy hxy
      · exact hAV x hx y (hSV hy) hxy
      · exact hAV y hy x (hSV hx) hxy.symm
      · exact hSind x hx y hy hxy
    · dsimp only
      intro a ha x hx hax
      obtain ⟨hxV, hxX⟩ := Finset.mem_sdiff.1 hx
      rcases Finset.mem_union.1 ha with ha | ha
      · exact hAV a ha x hxV hax
      · exact hxX (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxV, a, ha, hax⟩))
    · dsimp only
      rw [hAS]
      nlinarith

theorem iter_inv (l : ℕ) (T R : Finset (Fin I.n)) (hR : Independent I R) (hRT : R ⊆ T) :
    ∀ t, Inv I l T R ((isStep I l)^[t] (T, ∅, ∅)) ∧
      (((isStep I l)^[t] (T, ∅, ∅)).1.card + t ≤ T.card ∨ ((isStep I l)^[t] (T, ∅, ∅)).1 = ∅)
  | 0 => by
    refine ⟨⟨Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      fun x hx => by simp at hx, fun a ha => by simp at ha, ?_⟩, Or.inl (by simp)⟩
    simp
  | t+1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hcard⟩ := iter_inv l T R hR hRT t
    obtain ⟨hinv', hdec⟩ := step I l T R hR _ hinv
    refine ⟨hinv', ?_⟩
    by_cases hne : ((isStep I l)^[t] (T, ∅, ∅)).1.Nonempty
    · rcases hcard with h | h
      · left; have := hdec hne; omega
      · exact absurd h hne.ne_empty
    · right
      rw [isStep_empty I l _ hne]
      exact Finset.not_nonempty_iff_eq_empty.1 hne

end RecGaussColoring.Main.DN.DN5

open RecGaussColoring.Main RecGaussColoring.Main.DN in
theorem solution (I : Graph3) (l : ℕ) (T : Finset (Fin I.n)) :
    approxIS I l T ⊆ T ∧ Independent I (approxIS I l T) ∧
    ∀ R ⊆ T, Independent I R →
      (2 * (l : ℝ) + 1) * (R.card : ℝ) - (l : ℝ) * (T.card : ℝ) ≤
        ((l : ℝ) + 1) * ((approxIS I l T).card : ℝ) * (1 + (T.card : ℝ) ^ (1 / ((l : ℝ) + 1))) := by
  have hR0 : Independent I ∅ := by intro x hx; simp at hx
  obtain ⟨h0, -⟩ := DN5.iter_inv I l T ∅ hR0 (Finset.empty_subset _) (T.card + 1)
  refine ⟨h0.2.1, h0.2.2.2.1, ?_⟩
  intro R hRT hR
  obtain ⟨hinv, hcard⟩ := DN5.iter_inv I l T R hR hRT (T.card + 1)
  have hempty : ((isStep I l)^[T.card + 1] (T, ∅, ∅)).1 = ∅ := by
    rcases hcard with h | h
    · omega
    · exact h
  have := hinv.2.2.2.2.2
  rw [hempty] at this
  simp only [DN5.phi, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero,
    add_zero, Finset.inter_eq_left.2 hRT] at this
  exact this
