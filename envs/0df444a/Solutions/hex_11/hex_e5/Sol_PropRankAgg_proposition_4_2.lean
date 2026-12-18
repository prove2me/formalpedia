-- Prove2me | solution 1 for PropRankAgg.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:10:46.523886+00:00
-- url     : https://prove2.me/submissions/9d73d78f-0fab-4f62-a9a1-88047f1a67c5

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable
import Definitions.hex_a5.hex_d0.Def_PropRankAgg_PairPriceable
import Definitions.hex_46.hex_7d.Def_PropRankAgg_UPJR
import Definitions.hex_61.hex_d6.Def_PropRankAgg_SPJR

-- ===== Solutions/PRA/Common.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

lemma mem_laterCands {o : Ranking m} {k : ℕ} {y : Fin m} :
    y ∈ laterCands o k ↔ k ≤ (o y : ℕ) := by
  simp [laterCands]

lemma card_laterCands (o : Ranking m) (k : ℕ) : (laterCands o k).card = m - k := by
  have h1 : (laterCands o k).map o.toEmbedding = univ.filter (fun i : Fin m => k ≤ (i : ℕ)) := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, laterCands, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro h; exact ⟨o.symm i, by simpa using h, by simp⟩
  have h2 : (univ.filter (fun i : Fin m => k ≤ (i : ℕ))).map Fin.valEmbedding = Ico k m := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨j, h2⟩, h1, rfl⟩
  rw [← card_map o.toEmbedding, h1, ← card_map Fin.valEmbedding, h2, Nat.card_Ico]

lemma symm_mem_laterCands (o : Ranking m) (k : ℕ) (h : k < m) :
    o.symm ⟨k, h⟩ ∈ laterCands o k := by
  simp [laterCands]

lemma symm_not_mem_laterCands_succ (o : Ranking m) (k : ℕ) (h : k < m) :
    o.symm ⟨k, h⟩ ∉ laterCands o (k + 1) := by
  simp [laterCands]

lemma laterCands_succ (o : Ranking m) (k : ℕ) (h : k < m) :
    laterCands o k = insert (o.symm ⟨k, h⟩) (laterCands o (k + 1)) := by
  ext y
  simp only [laterCands, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro hy
    rcases Nat.eq_or_lt_of_le hy with h' | h'
    · left; apply o.injective; simp only [Equiv.apply_symm_apply]; ext; simp [h']
    · right; omega
  · rintro (rfl | hy)
    · simp
    · omega

lemma laterCands_succ_eq_erase (o : Ranking m) (k : ℕ) (h : k < m) :
    laterCands o (k + 1) = (laterCands o k).erase (o.symm ⟨k, h⟩) := by
  rw [laterCands_succ o k h, erase_insert (symm_not_mem_laterCands_succ o k h)]

lemma laterCands_zero (o : Ranking m) : laterCands o 0 = univ := by
  ext y; simp [laterCands]

/-! ### `candUtil` -/

lemma candUtil_eq_filter (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) :
    candUtil p x X = (X.filter (fun y => p x < p y)).card := by
  unfold candUtil
  congr 1
  ext y
  rw [mem_filter, mem_filter, mem_erase]
  simp only [Ranking.Prefers]
  constructor
  · rintro ⟨⟨_, hy⟩, h⟩; exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩; exact ⟨⟨fun e => by subst e; exact lt_irrefl _ h, hy⟩, h⟩

lemma candUtil_le (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) (hx : x ∈ X) :
    candUtil p x X ≤ X.card - 1 := by
  unfold candUtil
  calc ((X.erase x).filter _).card ≤ (X.erase x).card := card_filter_le _ _
    _ = X.card - 1 := card_erase_of_mem hx

lemma candUtil_lt_of_prefers (p : Ranking m) (X : Finset (Fin m)) {x y : Fin m}
    (hy : y ∈ X) (hxy : p x < p y) : candUtil p y X < candUtil p x X := by
  rw [candUtil_eq_filter, candUtil_eq_filter]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨y, ?_, ?_⟩
    · simp [hy, hxy]
    · simp
  · intro z hz
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hxy hz.2⟩

lemma candUtil_injOn (p : Ranking m) (X : Finset (Fin m)) :
    Set.InjOn (fun x => candUtil p x X) X := by
  intro x hx y hy hxy
  simp only at hxy
  by_contra hne
  have : p x ≠ p y := fun h => hne (p.injective h)
  rcases lt_or_gt_of_ne this with h | h
  · have := candUtil_lt_of_prefers p X (mem_coe.1 hy) h; omega
  · have := candUtil_lt_of_prefers p X (mem_coe.1 hx) h; omega

lemma image_candUtil (p : Ranking m) (X : Finset (Fin m)) :
    X.image (fun x => candUtil p x X) = range X.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    simp only [mem_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    have := candUtil_le p x X hx
    have : 0 < X.card := card_pos.2 ⟨x, hx⟩
    simp only [mem_range]; omega
  · rw [card_image_of_injOn (candUtil_injOn p X), card_range]

lemma exists_candUtil_eq (p : Ranking m) (X : Finset (Fin m)) (j : ℕ) (hj : j < X.card) :
    ∃ x ∈ X, candUtil p x X = j := by
  have : j ∈ X.image (fun x => candUtil p x X) := by rw [image_candUtil]; simpa using hj
  simpa using this

lemma sum_candUtil (p : Ranking m) (X : Finset (Fin m)) :
    ∑ x ∈ X, candUtil p x X = ∑ j ∈ range X.card, j := by
  rw [← image_candUtil p X, sum_image (candUtil_injOn p X)]

lemma two_mul_sum_range (n : ℕ) : 2 * ∑ j ∈ range n, j = n * (n - 1) := by
  rw [mul_comm]; exact Finset.sum_range_id_mul_two n

lemma sum_candUtil_real (p : Ranking m) (X : Finset (Fin m)) :
    ∑ x ∈ X, (candUtil p x X : ℝ) = (X.card : ℝ) * ((X.card : ℝ) - 1) / 2 := by
  have h := two_mul_sum_range X.card
  rw [← sum_candUtil p X] at h
  have h' : ((2 * ∑ x ∈ X, candUtil p x X : ℕ) : ℝ) = ((X.card * (X.card - 1) : ℕ) : ℝ) := by
    rw [h]
  push_cast at h'
  rcases Nat.eq_zero_or_pos X.card with h0 | h0
  · rw [card_eq_zero.1 h0]; simp
  · rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith

/-- Distinct naturals bounded below by `c`: `|s|(|s|-1)/2 + c|s| ≤ ∑`. -/
lemma sum_distinct_ge {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f s) (c : ℕ) (hc : ∀ y ∈ s, c ≤ f y) :
    s.card * s.card + 2 * c * s.card ≤ 2 * ∑ y ∈ s, f y + s.card := by
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs; simp
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
    set s' := s.erase a with hs'
    have hss : s' ⊂ s := erase_ssubset ha
    have hinj' : Set.InjOn f s' := hf.mono (by simp [hs'])
    have hc' : ∀ y ∈ s', f a + 1 ≤ f y := by
      intro y hy
      have hy' : y ∈ s := mem_of_mem_erase hy
      have hne : y ≠ a := ne_of_mem_erase hy
      have h1 := hmin y hy'
      have : f y ≠ f a := fun e => hne (hf (mem_coe.2 hy') (mem_coe.2 ha) e)
      omega
    have IH := ih s' hss hinj' (f a + 1) hc'
    have hcard : s.card = s'.card + 1 := (card_erase_add_one ha).symm
    have hsum : ∑ y ∈ s, f y = f a + ∑ y ∈ s', f y := (add_sum_erase s f ha).symm
    rw [hcard, hsum]
    have hca := hc a ha
    nlinarith

lemma sum_distinct_ge_real {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f s) (c : ℕ) (hc : ∀ y ∈ s, c ≤ f y) :
    (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 + c * s.card ≤ ∑ y ∈ s, (f y : ℝ) := by
  have h := sum_distinct_ge s f hf c hc
  have h' : ((s.card * s.card + 2 * c * s.card : ℕ) : ℝ) ≤ ((2 * ∑ y ∈ s, f y + s.card : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast at h'
  linarith

/-- The sum of `candUtil` over a subset `Z ⊆ X` is at least `|Z|(|Z|-1)/2`. -/
lemma sum_candUtil_subset_ge (p : Ranking m) (X Z : Finset (Fin m)) (hZ : Z ⊆ X) :
    (Z.card : ℝ) * ((Z.card : ℝ) - 1) / 2 ≤ ∑ y ∈ Z, (candUtil p y X : ℝ) := by
  have := sum_distinct_ge_real Z (fun y => candUtil p y X)
    ((candUtil_injOn p X).mono (by exact_mod_cast hZ)) 0 (fun _ _ => Nat.zero_le _)
  simpa using this

/-- If every `y ∈ Z ⊆ X` is ranked above `x` by `p`, then
`∑_{y ∈ Z} u(p,y,X) - |Z| u(p,x,X) ≥ |Z|(|Z|+1)/2`. -/
lemma sum_candUtil_above_ge (p : Ranking m) (X Z : Finset (Fin m)) (hZ : Z ⊆ X) (x : Fin m)
    (hx : x ∈ X) (habove : ∀ y ∈ Z, p y < p x) :
    (Z.card : ℝ) * ((Z.card : ℝ) + 1) / 2 ≤
      ∑ y ∈ Z, (candUtil p y X : ℝ) - Z.card * (candUtil p x X : ℝ) := by
  have hc : ∀ y ∈ Z, candUtil p x X + 1 ≤ candUtil p y X := by
    intro y hy
    have := candUtil_lt_of_prefers p X hx (habove y hy)
    omega
  have := sum_distinct_ge_real Z (fun y => candUtil p y X)
    ((candUtil_injOn p X).mono (by exact_mod_cast hZ)) (candUtil p x X + 1) hc
  push_cast at this
  nlinarith

lemma candUtil_nonneg_real (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) :
    (0 : ℝ) ≤ candUtil p x X := Nat.cast_nonneg _

/-- If every `y ∈ Z` (with `Z ⊆ X \ {x}`) is ranked above `x`, then `u(p,x,X) ≤ |X| - 1 - |Z|`. -/
lemma candUtil_le_of_above (p : Ranking m) (X Z : Finset (Fin m)) (x : Fin m) (hx : x ∈ X)
    (hZ : Z ⊆ X.erase x) (habove : ∀ y ∈ Z, p y < p x) :
    candUtil p x X + Z.card ≤ X.card - 1 := by
  unfold candUtil
  have hdisj : Disjoint ((X.erase x).filter (fun y => p.Prefers x y)) Z := by
    rw [disjoint_left]
    intro y hy hyZ
    rw [mem_filter] at hy
    simp only [Ranking.Prefers] at hy
    have := habove y hyZ
    exact absurd (lt_trans hy.2 this) (lt_irrefl _)
  have := card_union_of_disjoint hdisj
  have hsub : (X.erase x).filter (fun y => p.Prefers x y) ∪ Z ⊆ X.erase x :=
    union_subset (filter_subset _ _) hZ
  have := card_le_card hsub
  rw [card_erase_of_mem hx] at this
  omega

/-! ### Borda scores -/

lemma borda_nonneg (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m)) :
    0 ≤ borda b x X :=
  sum_nonneg fun p _ => mul_nonneg (hb p) (Nat.cast_nonneg _)

lemma sum_borda (b : Ranking m → ℝ) (X : Finset (Fin m)) :
    ∑ x ∈ X, borda b x X = (∑ p, b p) * ((X.card : ℝ) * ((X.card : ℝ) - 1) / 2) := by
  unfold borda
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_candUtil_real]

/-- A Borda winner has at least the average Borda score. -/
lemma borda_max_ge (b : Ranking m → ℝ) (X : Finset (Fin m)) (x : Fin m)
    (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (hX : X.Nonempty) :
    (∑ p, b p) * ((X.card : ℝ) - 1) / 2 ≤ borda b x X := by
  have h1 := sum_borda b X
  have h2 : ∑ y ∈ X, borda b y X ≤ ∑ y ∈ X, borda b x X := sum_le_sum hmax
  rw [sum_const, nsmul_eq_mul] at h2
  have hc : (0 : ℝ) < X.card := by exact_mod_cast card_pos.2 hX
  rw [h1] at h2
  have : (∑ p, b p) * ((X.card : ℝ) - 1) / 2 * X.card ≤ borda b x X * X.card := by
    nlinarith
  exact le_of_mul_le_mul_right this hc

/-- The Borda score of `x` is at least `b(p) · u(p, x, X)` for every single ranking. -/
lemma borda_ge_single (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (p : Ranking m) : b p * (candUtil p x X : ℝ) ≤ borda b x X := by
  unfold borda
  exact single_le_sum (f := fun q => b q * (candUtil q x X : ℝ))
    (fun q _ => mul_nonneg (hb q) (Nat.cast_nonneg _)) (mem_univ p)

/-! ### Utility decomposition -/

lemma util_eq_sum (p o : Ranking m) :
    util p o = ∑ x, candUtil p x (laterCands o (o x)) := by
  unfold util
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  unfold candUtil
  apply congrArg Finset.card
  ext y
  rw [mem_filter, mem_filter, mem_erase, mem_laterCands]
  simp only [mem_univ, true_and, Ranking.Prefers]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun e => by subst e; exact lt_irrefl _ h2, ?_⟩, h1⟩
    exact le_of_lt (by exact_mod_cast h2)
  · rintro ⟨⟨hne, hle⟩, h1⟩
    refine ⟨h1, ?_⟩
    have : o x ≠ o y := fun e => hne (o.injective e).symm
    have hle' : o x ≤ o y := by exact_mod_cast hle
    exact lt_of_le_of_ne hle' this

end PropRankAgg.PRA

-- ===== Solutions/PRA/Props.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

/-- Proposition 4.2: rank-priceability implies uPJR. -/
theorem prop42 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : RankPriceable R o) : UPJR R o := by
  obtain ⟨π, h1, h2, _h3, h4⟩ := ho
  intro p
  by_contra hcon
  push Not at hcon
  set C : ℝ := (m.choose 2 : ℝ) with hC
  -- util p o ≤ ⌊R p C⌋ - 1 ≤ R p C - 1
  have hu : (util p o : ℝ) ≤ R p * C - 1 := by
    have h1' : (util p o : ℤ) + 1 ≤ ⌊R p * C⌋ := by omega
    have h2' := Int.floor_le (R p * C)
    have : ((util p o : ℤ) : ℝ) + 1 ≤ (⌊R p * C⌋ : ℝ) := by exact_mod_cast h1'
    push_cast at this
    linarith
  have hp : ∑ x, π p x ≤ (util p o : ℝ) := by
    rw [util_eq_sum]; push_cast
    exact sum_le_sum fun x _ => (h1 p x).2
  have hrest : ∑ q ∈ univ.erase p, ∑ x, π q x ≤ C * ∑ q ∈ univ.erase p, R q := by
    rw [mul_sum]; exact sum_le_sum fun q _ => h2 q
  have htot : ∑ q, ∑ x, π q x = ∑ x, π p x + ∑ q ∈ univ.erase p, ∑ x, π q x :=
    (add_sum_erase _ _ (mem_univ p)).symm
  have hRs : ∑ q, R q = R p + ∑ q ∈ univ.erase p, R q := (add_sum_erase _ _ (mem_univ p)).symm
  rw [hR.2] at hRs
  have : ∑ q, ∑ x, π q x ≤ C - 1 := by
    rw [htot]
    have : C * ∑ q ∈ univ.erase p, R q = C - R p * C := by
      rw [show ∑ q ∈ univ.erase p, R q = 1 - R p by linarith]; ring
    linarith
  linarith

lemma candUtil_pair (p : Ranking m) {x y : Fin m} (hxy : x ≠ y) :
    candUtil p x {x, y} = if p x < p y then 1 else 0 := by
  unfold candUtil
  have : ({x, y} : Finset (Fin m)).erase x = {y} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl; exact ⟨fun h => hxy h.symm, Or.inr rfl⟩
  rw [this, filter_singleton]
  by_cases h : p x < p y
  · rw [if_pos (show p.Prefers x y from h), if_pos h]; rfl
  · rw [if_neg (show ¬ p.Prefers x y from h), if_neg h]; rfl

/-- Proposition 5.3: pair-priceability implies sPJR. -/
theorem prop53 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : PairPriceable R o) : SPJR R o := by
  obtain ⟨π, h0, h1, h2, h3, h4⟩ := ho
  intro S hS
  set C : ℝ := (m.choose 2 : ℝ) with hC
  set Pp := univ.filter (fun p : Ranking m => 0 < S p) with hPp
  set T := pairSet o ∩ Pp.biUnion pairSet with hT
  -- payments of rankings in Pp only go to pairs in T
  have hzero : ∀ p ∈ Pp, ∀ xy ∈ pairSet o, xy ∉ T → π p xy = 0 := by
    intro p hp xy hxy hxyT
    have hne : xy.1 ≠ xy.2 := by
      intro e
      have h' := (mem_filter.1 hxy).2
      unfold Ranking.Prefers at h'
      rw [e] at h'; exact lt_irrefl _ h'
    have hnot : ¬ p xy.1 < p xy.2 := by
      intro hlt
      apply hxyT
      rw [hT, mem_inter, mem_biUnion]
      exact ⟨hxy, p, hp, mem_filter.2 ⟨mem_univ _, hlt⟩⟩
    have := h1 p xy hxy
    have hcu : (candUtil p xy.1 {xy.1, xy.2} : ℝ) = 0 := by
      rw [candUtil_pair p hne, if_neg hnot]; simp
    rw [hcu] at this
    exact le_antisymm this (h0 p xy hxy).1
  have hTsub : T ⊆ pairSet o := inter_subset_left
  have hin : ∑ p ∈ Pp, ∑ xy ∈ pairSet o, π p xy ≤ (T.card : ℝ) := by
    calc ∑ p ∈ Pp, ∑ xy ∈ pairSet o, π p xy = ∑ p ∈ Pp, ∑ xy ∈ T, π p xy := by
          refine sum_congr rfl fun p hp => ?_
          symm
          apply sum_subset hTsub
          intro xy hxy hxyT
          exact hzero p hp xy hxy hxyT
      _ = ∑ xy ∈ T, ∑ p ∈ Pp, π p xy := sum_comm
      _ ≤ ∑ xy ∈ T, ∑ p, π p xy := by
          refine sum_le_sum fun xy hxy => ?_
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro p _ _; exact (h0 p xy (hTsub hxy)).1
      _ ≤ ∑ xy ∈ T, (1 : ℝ) := sum_le_sum fun xy hxy => h3 xy (hTsub hxy)
      _ = T.card := by simp
  have hout : ∑ p ∈ univ \ Pp, ∑ xy ∈ pairSet o, π p xy ≤ C * ∑ p ∈ univ \ Pp, R p := by
    rw [mul_sum]; exact sum_le_sum fun p _ => h2 p
  have hsplit : ∑ p, ∑ xy ∈ pairSet o, π p xy =
      ∑ p ∈ Pp, ∑ xy ∈ pairSet o, π p xy + ∑ p ∈ univ \ Pp, ∑ xy ∈ pairSet o, π p xy := by
    rw [add_comm, sum_sdiff (subset_univ Pp)]
  have hRsplit : ∑ p, R p = ∑ p ∈ Pp, R p + ∑ p ∈ univ \ Pp, R p := by
    rw [add_comm, sum_sdiff (subset_univ Pp)]
  have hSle : size S ≤ ∑ p ∈ Pp, R p := by
    unfold size
    calc ∑ p, S p = ∑ p ∈ Pp, S p := by
          symm; apply sum_subset (subset_univ _)
          intro p _ hp
          simp only [hPp, mem_filter, mem_univ, true_and, not_lt] at hp
          exact le_antisymm hp (hS p).1
      _ ≤ ∑ p ∈ Pp, R p := sum_le_sum fun p _ => (hS p).2
  have hC0 : 0 ≤ C := by positivity
  rw [hR.2] at hRsplit
  have key : size S * C - 1 < (T.card : ℝ) := by
    have : C * ∑ p ∈ univ \ Pp, R p ≤ C - size S * C := by
      have : ∑ p ∈ univ \ Pp, R p ≤ 1 - size S := by linarith
      nlinarith
    linarith
  have hfl := Int.floor_le (size S * C)
  have : (⌊size S * C⌋ : ℝ) < (T.card : ℝ) + 1 := by linarith
  have : ⌊size S * C⌋ < (T.card : ℤ) + 1 := by exact_mod_cast this
  show ⌊size S * C⌋ ≤ (T.card : ℤ)
  omega

end PropRankAgg.PRA

-- ===== Solutions/Sol_p42_main.lean =====

open ManipPotential PropRankAgg

theorem solution {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : RankPriceable R o) : UPJR R o := PRA.prop42 R hR o ho
