-- Prove2me | solution 1 for PropRankAgg.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:19:48.246904+00:00
-- url     : https://prove2.me/submissions/73c8344a-fa45-4a4d-b3d0-caeb0ee2d4a7

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable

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

-- ===== Solutions/PRA/RMES.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

lemma rmes_aux_b0 (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (p : Ranking m) :
    rmesBudget R o ρ 0 p = R p * (m.choose 2 : ℝ) := rfl

lemma rmes_aux_succ (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (k : ℕ) (h : k + 3 ≤ m)
    (p : Ranking m) :
    rmesBudget R o ρ (k + 1) p = rmesBudget R o ρ k p -
      min (min (ρ k * (R p * (m.choose 2 : ℝ)) *
          (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ)) (rmesBudget R o ρ k p))
        (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ) := by
  show (if h : k + 3 ≤ m then _ else _) = _
  rw [dif_pos h]

lemma rmes_aux_succ_not (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (k : ℕ) (h : ¬ k + 3 ≤ m)
    (p : Ranking m) : rmesBudget R o ρ (k + 1) p = rmesBudget R o ρ k p := by
  show (if h : k + 3 ≤ m then _ else _) = _
  rw [dif_neg h]

lemma rmes_aux_nonneg (R : Ranking m → ℝ) (hR0 : ∀ p, 0 ≤ R p) (o : Ranking m) (ρ : ℕ → ℝ)
    (k : ℕ) (hρ : ∀ j < k, j + 3 ≤ m → 0 ≤ ρ j) :
    ∀ p, 0 ≤ rmesBudget R o ρ k p ∧ rmesBudget R o ρ k p ≤ rmesBudget R o ρ 0 p := by
  induction k with
  | zero =>
    intro p
    refine ⟨?_, le_rfl⟩
    rw [rmes_aux_b0]; exact mul_nonneg (hR0 p) (Nat.cast_nonneg _)
  | succ k ih =>
    intro p
    have ih' := ih (fun j hj => hρ j (by omega)) p
    by_cases h : k + 3 ≤ m
    · rw [rmes_aux_succ R o ρ k h p]
      have hρk := hρ k (by omega) h
      have hu : (0 : ℝ) ≤ (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ) :=
        Nat.cast_nonneg _
      have hC : (0 : ℝ) ≤ R p * (m.choose 2 : ℝ) := mul_nonneg (hR0 p) (Nat.cast_nonneg _)
      have h1 : 0 ≤ min (min (ρ k * (R p * (m.choose 2 : ℝ)) *
          (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ)) (rmesBudget R o ρ k p))
          (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ) :=
        le_min (le_min (mul_nonneg (mul_nonneg hρk hC) hu) ih'.1) hu
      have h2 : min (min (ρ k * (R p * (m.choose 2 : ℝ)) *
          (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ)) (rmesBudget R o ρ k p))
          (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ) ≤ rmesBudget R o ρ k p :=
        (min_le_left _ _).trans (min_le_right _ _)
      constructor <;> linarith [ih'.2]
    · rw [rmes_aux_succ_not R o ρ k h p]; exact ih'

lemma rmes_aux_pay_eq (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (k : ℕ) (h : k + 3 ≤ m) :
    ∑ p, (rmesBudget R o ρ k p - rmesBudget R o ρ (k + 1) p) =
      rmesPay (rmesBudget R o ρ 0) (rmesBudget R o ρ k) (o.symm ⟨k, by omega⟩) (laterCands o k)
        (ρ k) := by
  unfold rmesPay
  refine sum_congr rfl fun p _ => ?_
  rw [rmes_aux_succ R o ρ k h p, rmes_aux_b0]
  ring

lemma rmes_aux_total (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ) (n : ℕ)
    (hrun : IsRMESPartialRun R o ρ n) :
    ∀ k ≤ n, k + 2 ≤ m ∨ k = 0 →
      ∑ p, rmesBudget R o ρ k p = ((m : ℝ) - k) * ((m : ℝ) - k - 1) / 2 := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [rmes_aux_b0, ← sum_mul, hR.2, one_mul, Nat.cast_choose_two]
    simp
  | succ k ih =>
    intro hkn hk
    have hk3 : k + 3 ≤ m := by omega
    have ih' := ih (by omega) (by omega)
    have hpay := rmes_aux_pay_eq R o ρ k hk3
    have hprice := (hrun k (by omega) (by omega) hk3).1.2.1
    rw [hprice, sum_sub_distrib, ih'] at hpay
    push_cast
    linarith


lemma rmes_aux_price (b1 b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (hb1 : ∀ p, b p ≤ b1 p)
    (x : Fin m) (X : Finset (Fin m)) (c : ℝ) (hc : 0 ≤ c)
    (hsum : c ≤ ∑ p, min (b p) (candUtil p x X : ℝ)) : ∃ ρ, IsRMESPrice b1 b x X c ρ := by
  set f : ℝ → ℝ := fun r => rmesPay b1 b x X r with hf_def
  have hf : Continuous f := by
    simp only [hf_def, rmesPay]
    fun_prop
  have hf0 : f 0 = 0 := by
    simp only [hf_def, rmesPay, zero_mul]
    refine sum_eq_zero fun p _ => ?_
    rw [min_eq_left (hb p)]
    exact min_eq_left (Nat.cast_nonneg _)
  have hf1 : c ≤ f 1 := by
    refine hsum.trans (le_of_eq ?_)
    simp only [hf_def, rmesPay, one_mul]
    refine sum_congr rfl fun p _ => ?_
    rcases Nat.eq_zero_or_pos (candUtil p x X) with hu | hu
    · rw [hu]; simp [min_eq_left (hb p), min_eq_right (hb p)]
    · have hu' : (1 : ℝ) ≤ (candUtil p x X : ℝ) := by exact_mod_cast hu
      have hb1' : b p ≤ b1 p * (candUtil p x X : ℝ) := by
        have : 0 ≤ b1 p := (hb p).trans (hb1 p)
        nlinarith [hb1 p]
      rw [min_eq_right hb1']
  obtain ⟨r, hr, hfr⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, f r = c := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    exact this ⟨by rw [hf0]; exact hc, hf1⟩
  have hS : IsCompact (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {c}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨r0, hr0, hleast⟩ := hS.exists_isLeast ⟨r, hr, hfr⟩
  refine ⟨r0, hr0.1.1, hr0.2, fun r' hr' hfr' => ?_⟩
  by_cases h1 : r' ≤ 1
  · exact hleast ⟨⟨hr', h1⟩, hfr'⟩
  · linarith [hr0.1.2]

lemma rmes_aux_min_one (s : Finset (Ranking m)) (b u : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p)
    (hu : ∀ p ∈ s, 1 ≤ u p) : min 1 (∑ p ∈ s, b p) ≤ ∑ p ∈ s, min (b p) (u p) := by
  by_cases h : ∃ p ∈ s, 1 ≤ b p
  · obtain ⟨p, hp, hbp⟩ := h
    have h1 : 1 ≤ min (b p) (u p) := le_min hbp (hu p hp)
    have h2 : min (b p) (u p) ≤ ∑ q ∈ s, min (b q) (u q) :=
      single_le_sum (f := fun q => min (b q) (u q))
        (fun q hq => le_min (hb q) (zero_le_one.trans (hu q hq))) hp
    exact (min_le_left _ _).trans (h1.trans h2)
  · push Not at h
    have : ∑ p ∈ s, min (b p) (u p) = ∑ p ∈ s, b p :=
      sum_congr rfl fun p hp => min_eq_left ((h p hp).le.trans (hu p hp))
    rw [this]; exact min_le_right _ _

lemma rmes_aux_split (F : Ranking m → ℝ) (hF : ∀ p, 0 ≤ F p) (p0 : Ranking m)
    (Q : Finset (Ranking m)) (hQ : Q ⊆ univ.erase p0) : F p0 + ∑ p ∈ Q, F p ≤ ∑ p, F p := by
  rw [← add_sum_erase univ F (mem_univ p0)]
  have := sum_le_sum_of_subset_of_nonneg hQ (fun p _ _ => hF p)
  linarith

lemma rmes_aux_afford (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (X : Finset (Fin m)) (n : ℕ)
    (hn : 2 ≤ n) (hX : X.card = n + 1) (hB : ∑ p, b p = (n : ℝ) * (n + 1) / 2) :
    ∃ x ∈ X, (n : ℝ) ≤ ∑ p, min (b p) (candUtil p x X : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : ∀ (x : Fin m) p, 0 ≤ min (b p) (candUtil p x X : ℝ) :=
    fun x p => le_min (hb p) (Nat.cast_nonneg _)
  by_cases hA : ∃ p, (n : ℝ) - 1 ≤ b p
  · obtain ⟨p0, hp0⟩ := hA
    obtain ⟨t, htX, ht⟩ := exists_candUtil_eq p0 X n (by omega)
    obtain ⟨s, hsX, hs⟩ := exists_candUtil_eq p0 X (n - 1) (by omega)
    have hts : t ≠ s := by intro e; subst e; omega
    have hsR : (candUtil p0 s X : ℝ) = n - 1 := by rw [hs]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    by_cases hbig : (n : ℝ) ≤ b p0
    · refine ⟨t, htX, ?_⟩
      have := single_le_sum (f := fun p => min (b p) (candUtil p t X : ℝ)) (fun p _ => hnn t p)
        (mem_univ p0)
      rw [ht, min_eq_right hbig] at this
      exact this
    · push Not at hbig
      set E := univ.erase p0
      set Q := E.filter (fun p => 1 ≤ candUtil p t X)
      set W := E.filter (fun p => ¬ 1 ≤ candUtil p t X)
      have hQW : ∑ p ∈ Q, b p + ∑ p ∈ W, b p = ∑ p ∈ E, b p := sum_filter_add_sum_filter_not _ _ _
      have hE : b p0 + ∑ p ∈ E, b p = ∑ p, b p := add_sum_erase univ b (mem_univ p0)
      by_cases hQ : (n : ℝ) - b p0 ≤ ∑ p ∈ Q, b p
      · refine ⟨t, htX, ?_⟩
        have h1 := rmes_aux_split (fun p => min (b p) (candUtil p t X : ℝ)) (hnn t) p0 Q
          (filter_subset _ _)
        have h2 := rmes_aux_min_one Q b (fun p => (candUtil p t X : ℝ)) hb
          (fun p hp => by have := (mem_filter.1 hp).2; exact_mod_cast this)
        rw [ht, min_eq_left hbig.le] at h1
        have h3 : (n : ℝ) - b p0 ≤ min 1 (∑ p ∈ Q, b p) := le_min (by linarith) hQ
        linarith
      · push Not at hQ
        refine ⟨s, hsX, ?_⟩
        have hW1 : ∀ p ∈ W, (1 : ℝ) ≤ (candUtil p s X : ℝ) := by
          intro p hp
          have h0 : candUtil p t X = 0 := by have := (mem_filter.1 hp).2; omega
          rw [candUtil_eq_filter, card_eq_zero, filter_eq_empty_iff] at h0
          have hst : p s < p t := by
            have h1 := h0 hsX
            have h2 : p s ≠ p t := fun e => hts (p.injective e).symm
            exact lt_of_le_of_ne (not_lt.1 h1) h2
          have := candUtil_lt_of_prefers p X htX hst
          have : 1 ≤ candUtil p s X := by omega
          exact_mod_cast this
        have h1 := rmes_aux_split (fun p => min (b p) (candUtil p s X : ℝ)) (hnn s) p0 W
          (filter_subset _ _)
        have h2 := rmes_aux_min_one W b (fun p => (candUtil p s X : ℝ)) hb hW1
        rw [hsR, min_eq_right hp0] at h1
        have hWb : 1 ≤ ∑ p ∈ W, b p := by nlinarith
        rw [min_eq_left hWb] at h2
        linarith
  · push Not at hA
    have hper : ∀ p, 2 * b p ≤ ∑ x ∈ X, min (b p) (candUtil p x X : ℝ) := by
      intro p
      obtain ⟨t, htX, ht⟩ := exists_candUtil_eq p X n (by omega)
      obtain ⟨s, hsX, hs⟩ := exists_candUtil_eq p X (n - 1) (by omega)
      have hts : t ≠ s := by intro e; subst e; omega
      have hsub : ({t, s} : Finset (Fin m)) ⊆ X := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hnn z p)
      rw [sum_pair hts, ht, hs] at this
      have e1 : min (b p) (n : ℝ) = b p := min_eq_left (by linarith [hA p])
      have e2 : min (b p) ((n - 1 : ℕ) : ℝ) = b p := by
        apply min_eq_left; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; linarith [hA p]
      rw [e1, e2] at this; linarith
    by_contra hcon
    push Not at hcon
    have hlt : ∑ x ∈ X, ∑ p, min (b p) (candUtil p x X : ℝ) < ∑ x ∈ X, (n : ℝ) :=
      sum_lt_sum_of_nonempty (card_pos.1 (by omega)) hcon
    rw [sum_comm, sum_const, hX, nsmul_eq_mul] at hlt
    have := sum_le_sum fun p (_ : p ∈ univ) => hper p
    rw [← mul_sum, hB] at this
    push_cast at hlt
    nlinarith


theorem rmes_claim1 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (k : ℕ) (hk : k + 3 ≤ m) (hrun : IsRMESPartialRun R o ρ k) :
    ∃ x ∈ laterCands o k, ∃ ρx : ℝ,
      IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) x (laterCands o k)
        ((m : ℝ) - ((k : ℝ) + 1)) ρx := by
  have hR0 : ∀ p, 0 ≤ R p := fun p => (hR.1 p).1
  have hρ : ∀ j < k, j + 3 ≤ m → 0 ≤ ρ j := fun j hj hj3 => (hrun j (by omega) hj hj3).1.1
  have hbb := rmes_aux_nonneg R hR0 o ρ k hρ
  have htot := rmes_aux_total R hR o ρ k hrun k le_rfl (Or.inl (by omega))
  set n := m - 1 - k with hn
  have hnR : (n : ℝ) = (m : ℝ) - k - 1 := by
    rw [hn, show m - 1 - k = m - (k + 1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have hX : (laterCands o k).card = n + 1 := by rw [card_laterCands]; omega
  obtain ⟨x, hx, hxs⟩ := rmes_aux_afford (rmesBudget R o ρ k) (fun p => (hbb p).1)
    (laterCands o k) n (by omega) hX (by rw [htot, hnR]; ring)
  refine ⟨x, hx, rmes_aux_price _ _ (fun p => (hbb p).1) (fun p => (hbb p).2) x _ _
    (by rw [show (m : ℝ) - ((k : ℝ) + 1) = n by rw [hnR]; ring]; exact Nat.cast_nonneg _) ?_⟩
  rw [show (m : ℝ) - ((k : ℝ) + 1) = n by rw [hnR]; ring]; exact hxs

lemma rmes_aux_le_pos_iff (o : Ranking m) (k : ℕ) (y : Fin m) :
    k ≤ (o y : ℕ) ↔ ∀ i (hi : i < m), i < k → o.symm ⟨i, hi⟩ ≠ y := by
  constructor
  · intro h i hi hik he
    have : o y = ⟨i, hi⟩ := by rw [← he]; simp
    rw [this] at h; simp at h; omega
  · intro h
    by_contra hlt
    exact h (o y) (o y).2 (by omega) (by simp)

lemma rmes_aux_laterCands_congr (o o' : Ranking m) (n : ℕ)
    (hag : ∀ i (hi : i < m), i < n → o.symm ⟨i, hi⟩ = o'.symm ⟨i, hi⟩) (k : ℕ) (hk : k ≤ n) :
    laterCands o k = laterCands o' k := by
  ext y
  rw [mem_laterCands, mem_laterCands, rmes_aux_le_pos_iff, rmes_aux_le_pos_iff]
  constructor
  · intro h i hi hik; rw [← hag i hi (by omega)]; exact h i hi hik
  · intro h i hi hik; rw [hag i hi (by omega)]; exact h i hi hik

lemma rmes_aux_budget_congr (R : Ranking m → ℝ) (o o' : Ranking m) (ρ ρ' : ℕ → ℝ) (n : ℕ)
    (hag : ∀ i (hi : i < m), i < n → o.symm ⟨i, hi⟩ = o'.symm ⟨i, hi⟩)
    (hρ : ∀ j < n, ρ j = ρ' j) :
    ∀ k ≤ n, rmesBudget R o ρ k = rmesBudget R o' ρ' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    funext p
    by_cases h : k + 3 ≤ m
    · rw [rmes_aux_succ R o ρ k h p, rmes_aux_succ R o' ρ' k h p, ih (by omega),
        hag k (by omega) (by omega), rmes_aux_laterCands_congr o o' n hag k (by omega),
        hρ k (by omega)]
    · rw [rmes_aux_succ_not R o ρ k h p, rmes_aux_succ_not R o' ρ' k h p, ih (by omega)]

lemma rmes_aux_run_congr (R : Ranking m → ℝ) (o o' : Ranking m) (ρ ρ' : ℕ → ℝ) (n : ℕ)
    (hag : ∀ i (hi : i < m), i < n → o.symm ⟨i, hi⟩ = o'.symm ⟨i, hi⟩)
    (hρ : ∀ j < n, ρ j = ρ' j) (hrun : IsRMESPartialRun R o ρ n) :
    IsRMESPartialRun R o' ρ' n := by
  intro k hk hkn hk3
  have hb := rmes_aux_budget_congr R o o' ρ ρ' n hag hρ k hkn.le
  have hb0 := rmes_aux_budget_congr R o o' ρ ρ' n hag hρ 0 (Nat.zero_le _)
  have hX := rmes_aux_laterCands_congr o o' n hag k hkn.le
  rw [← hb, ← hb0, ← hX, ← hag k hk hkn, ← hρ k hkn]
  exact hrun k hk hkn hk3

lemma rmes_aux_price_unique {b1 b : Ranking m → ℝ} {x : Fin m} {X : Finset (Fin m)} {c r1 r2 : ℝ}
    (h1 : IsRMESPrice b1 b x X c r1) (h2 : IsRMESPrice b1 b x X c r2) : r1 = r2 :=
  le_antisymm (h1.2.2 r2 h2.1 h2.2.1) (h2.2.2 r1 h1.1 h1.2.1)

lemma rmes_aux_extend (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (n : ℕ) (hn : n + 3 ≤ m) (hrun : IsRMESPartialRun R o ρ n) :
    ∃ (o' : Ranking m) (ρ' : ℕ → ℝ), IsRMESPartialRun R o' ρ' (n + 1) := by
  classical
  set b0 := rmesBudget R o ρ 0
  set bn := rmesBudget R o ρ n
  set X := laterCands o n
  set c : ℝ := (m : ℝ) - ((n : ℝ) + 1)
  set A := X.filter (fun y => ∃ r, IsRMESPrice b0 bn y X c r)
  have hA : A.Nonempty := by
    obtain ⟨x, hx, r, hr⟩ := rmes_claim1 R hR o ρ n hn hrun
    exact ⟨x, mem_filter.2 ⟨hx, r, hr⟩⟩
  let pr : Fin m → ℝ := fun y =>
    if h : ∃ r, IsRMESPrice b0 bn y X c r then Classical.choose h else 0
  have hpr : ∀ y ∈ A, IsRMESPrice b0 bn y X c (pr y) := by
    intro y hy
    have h := (mem_filter.1 hy).2
    simp only [pr, dif_pos h]; exact Classical.choose_spec h
  obtain ⟨xs, hxsA, hmin⟩ := A.exists_min_image pr hA
  have hxsX : xs ∈ X := (mem_filter.1 hxsA).1
  have hxpos : n ≤ (o xs : ℕ) := mem_laterCands.1 hxsX
  let s := Equiv.swap (o xs) (⟨n, by omega⟩ : Fin m)
  let o' : Ranking m := o.trans s
  let ρ' := Function.update ρ n (pr xs)
  have hag : ∀ i (hi : i < m), i < n → o.symm ⟨i, hi⟩ = o'.symm ⟨i, hi⟩ := by
    intro i hi hin
    simp only [o', Equiv.symm_trans_apply, s, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro e; have := congrArg Fin.val e; simp at this; omega
    · intro e; have := congrArg Fin.val e; simp at this; omega
  have hρ : ∀ j < n, ρ j = ρ' j := fun j hj => (Function.update_of_ne (by omega) _ _).symm
  have hrun' := rmes_aux_run_congr R o o' ρ ρ' n hag hρ hrun
  refine ⟨o', ρ', fun k hk hkn hk3 => ?_⟩
  rcases Nat.lt_or_ge k n with hlt | hge
  · exact hrun' k hk hlt hk3
  · obtain rfl : k = n := by omega
    have hb := rmes_aux_budget_congr R o o' ρ ρ' k hag hρ k le_rfl
    have hb0 := rmes_aux_budget_congr R o o' ρ ρ' k hag hρ 0 (Nat.zero_le _)
    have hX := rmes_aux_laterCands_congr o o' k hag k le_rfl
    have hx' : o'.symm ⟨k, hk⟩ = xs := by
      simp only [o', Equiv.symm_trans_apply, s, Equiv.symm_swap, Equiv.swap_apply_right,
        Equiv.symm_apply_apply]
    have hρk : ρ' k = pr xs := Function.update_self _ _ _
    rw [← hb, ← hb0, ← hX, hx', hρk]
    refine ⟨hpr xs hxsA, fun y hy ry hry => ?_⟩
    have hyA : y ∈ A := mem_filter.2 ⟨hy, ry, hry⟩
    rw [← rmes_aux_price_unique (hpr y hyA) hry]
    exact hmin y hyA

lemma rmes_aux_partial_exists (R : Ranking m → ℝ) (hR : IsProfile R) :
    ∀ n, n + 2 ≤ m ∨ n = 0 → ∃ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESPartialRun R o ρ n := by
  intro n
  induction n with
  | zero => intro _; exact ⟨1, 0, fun k _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro h
    obtain ⟨o, ρ, hr⟩ := ih (by omega)
    exact rmes_aux_extend R hR o ρ n (by omega) hr

theorem rmes_exists (R : Ranking m → ℝ) (hR : IsProfile R) :
    ∃ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESRun R o ρ := by
  classical
  obtain ⟨o, ρ, hrun⟩ := rmes_aux_partial_exists R hR (m - 2) (by omega)
  by_cases hm : 2 ≤ m
  · have hj1 : m - 2 + 1 < m := by omega
    set x := o.symm ⟨m - 2, by omega⟩ with hx
    set y := o.symm ⟨m - 2 + 1, hj1⟩ with hy
    set B := rmesBudget R o ρ (m - 2)
    by_cases hmaj : ∑ p ∈ univ.filter (fun p : Ranking m => p.Prefers y x), B p ≤
        ∑ p ∈ univ.filter (fun p : Ranking m => p.Prefers x y), B p
    · refine ⟨o, ρ, hrun, fun x' y' hx' hy' => ?_⟩
      have ex : x' = x := by
        rw [hx]; apply o.injective; rw [Equiv.apply_symm_apply]; ext; simp only; omega
      have ey : y' = y := by
        rw [hy]; apply o.injective; rw [Equiv.apply_symm_apply]; ext; simp only; omega
      rw [ex, ey]; exact hmaj
    · push Not at hmaj
      let s := Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 2 + 1, hj1⟩
      let o' : Ranking m := o.trans s
      have hag : ∀ i (hi : i < m), i < m - 2 → o.symm ⟨i, hi⟩ = o'.symm ⟨i, hi⟩ := by
        intro i hi hin
        simp only [o', Equiv.symm_trans_apply, s, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · intro e; have := congrArg Fin.val e; simp at this; omega
        · intro e; have := congrArg Fin.val e; simp at this; omega
      have hrun' := rmes_aux_run_congr R o o' ρ ρ (m - 2) hag (fun _ _ => rfl) hrun
      have hb := rmes_aux_budget_congr R o o' ρ ρ (m - 2) hag (fun _ _ => rfl) (m - 2) le_rfl
      refine ⟨o', ρ, hrun', fun x' y' hx' hy' => ?_⟩
      have h1 : s (o x') = ⟨m - 2, by omega⟩ := by
        apply Fin.ext; have := hx'; simp only [o', Equiv.trans_apply] at this; simp only; omega
      have h1' : s (o y') = ⟨m - 2 + 1, hj1⟩ := by
        apply Fin.ext; have := hy'; simp only [o', Equiv.trans_apply] at this; simp only; omega
      have h2 : o x' = ⟨m - 2 + 1, hj1⟩ := by
        have : o x' = s (s (o x')) := by simp [s]
        rw [this, h1]; exact Equiv.swap_apply_left _ _
      have h2' : o y' = ⟨m - 2, by omega⟩ := by
        have : o y' = s (s (o y')) := by simp [s]
        rw [this, h1']; exact Equiv.swap_apply_right _ _
      have ex : x' = y := by rw [hy, ← h2]; simp
      have ey : y' = x := by rw [hx, ← h2']; simp
      rw [ex, ey, ← hb]
      exact hmaj.le
  · exact ⟨o, ρ, hrun, fun x' y' hx' hy' => by omega⟩


lemma rmes_aux_reindex (o : Ranking m) (F : Fin m → ℝ) :
    ∑ x, F x = ∑ k ∈ range m, (if h : k < m then F (o.symm ⟨k, h⟩) else 0) := by
  rw [(Equiv.sum_comp o.symm F).symm, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

lemma rmes_aux_pay_at (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (x : Fin m)
    (h : (o x : ℕ) + 3 ≤ m) (p : Ranking m) :
    rmesBudget R o ρ (o x) p - rmesBudget R o ρ ((o x : ℕ) + 1) p =
      min (min (ρ (o x) * (R p * (m.choose 2 : ℝ)) *
          (candUtil p x (laterCands o (o x)) : ℝ)) (rmesBudget R o ρ (o x) p))
        (candUtil p x (laterCands o (o x)) : ℝ) := by
  rw [rmes_aux_succ R o ρ (o x) h p]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  ring

theorem rmes_claim2 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (hrun : IsRMESRun R o ρ) : RankPriceable R o := by
  classical
  have hR0 : ∀ p, 0 ≤ R p := fun p => (hR.1 p).1
  obtain ⟨hpart, hmaj⟩ := hrun
  have hρ : ∀ j, j + 3 ≤ m → 0 ≤ ρ j := fun j hj => (hpart j (by omega) (by omega) hj).1.1
  have hbb : ∀ k p, 0 ≤ rmesBudget R o ρ k p ∧ rmesBudget R o ρ k p ≤ rmesBudget R o ρ 0 p :=
    fun k => rmes_aux_nonneg R hR0 o ρ k (fun j _ hj => hρ j hj)
  set b := rmesBudget R o ρ with hbdef
  let π : Ranking m → Fin m → ℝ := fun p x =>
    if (o x : ℕ) + 3 ≤ m then b (o x) p - b ((o x : ℕ) + 1) p
    else if h : (o x : ℕ) + 2 = m then
      (if p.Prefers x (o.symm ⟨(o x : ℕ) + 1, by omega⟩) then b (o x) p else 0)
    else 0
  -- total budget at the penultimate step
  have htotj : 2 ≤ m → ∑ p, b (m - 2) p = 1 := by
    intro hm
    rw [hbdef, rmes_aux_total R hR o ρ (m - 2) hpart (m - 2) le_rfl (Or.inl (by omega)),
      Nat.cast_sub hm]
    push_cast; ring
  have hbj1 : ∀ p, 2 ≤ m → b (m - 2) p ≤ 1 := by
    intro p hm
    rw [← htotj hm]
    exact single_le_sum (f := fun q => b (m - 2) q) (fun q _ => (hbb _ q).1) (mem_univ p)
  have hC : (m.choose 2 : ℝ) = ∑ p, b 0 p := by
    simp only [hbdef, rmes_aux_b0, ← sum_mul, hR.2, one_mul]
  -- the per-ranking sum of payments
  have hsumx : ∀ (hm : 2 ≤ m) p, ∑ x, π p x = b 0 p - b (m - 2) p +
      (if p.Prefers (o.symm ⟨m - 2, by omega⟩) (o.symm ⟨m - 2 + 1, by omega⟩)
        then b (m - 2) p else 0) := by
    intro hm p
    obtain ⟨j, hj⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [rmes_aux_reindex o, show range m = range (j + 2) by rw [hj], sum_range_succ,
      sum_range_succ]
    have e1 : ∑ k ∈ range j, (if h : k < m then π p (o.symm ⟨k, h⟩) else 0) =
        ∑ k ∈ range j, (b k p - b (k + 1) p) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < j := mem_range.1 hk
      rw [dif_pos (by omega)]
      simp only [π, Equiv.apply_symm_apply]
      rw [if_pos (by omega)]
    have e2 : (if h : j + 1 < m then π p (o.symm ⟨j + 1, h⟩) else 0) = 0 := by
      rw [dif_pos (by omega)]
      simp only [π, Equiv.apply_symm_apply]
      rw [if_neg (by omega), dif_neg (by omega)]
    have e3 : (if h : j < m then π p (o.symm ⟨j, h⟩) else 0) =
        (if p.Prefers (o.symm ⟨m - 2, by omega⟩) (o.symm ⟨m - 2 + 1, by omega⟩)
          then b (m - 2) p else 0) := by
      rw [dif_pos (by omega)]
      simp only [π, Equiv.apply_symm_apply]
      rw [if_neg (by omega), dif_pos (by omega)]
      have hj2 : j = m - 2 := by omega
      subst hj2
      rfl
    rw [e1, e2, e3, sum_range_sub']
    have hbj : b j p = b (m - 2) p := by rw [show m - 2 = j by omega]
    rw [hbj]; ring
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · -- condition (1)
    intro p x
    by_cases h3 : (o x : ℕ) + 3 ≤ m
    · have := rmes_aux_pay_at R o ρ x h3 p
      simp only [π, if_pos h3]
      rw [this]
      have hu : (0 : ℝ) ≤ (candUtil p x (laterCands o (o x)) : ℝ) := Nat.cast_nonneg _
      refine ⟨le_min (le_min ?_ (hbb _ p).1) hu, min_le_right _ _⟩
      exact mul_nonneg (mul_nonneg (hρ _ h3) (mul_nonneg (hR0 p) (Nat.cast_nonneg _))) hu
    · simp only [π, if_neg h3]
      by_cases h2 : (o x : ℕ) + 2 = m
      · rw [dif_pos h2]
        split_ifs with hpr
        · have hm : 2 ≤ m := by omega
          have hox : (o x : ℕ) = m - 2 := by omega
          refine ⟨(hbb _ p).1, ?_⟩
          have hb1 : b (o x) p ≤ 1 := by rw [hox]; exact hbj1 p hm
          refine hb1.trans ?_
          have : 1 ≤ candUtil p x (laterCands o (o x)) := by
            unfold candUtil
            apply card_pos.2
            refine ⟨o.symm ⟨(o x : ℕ) + 1, by omega⟩, ?_⟩
            rw [mem_filter, mem_erase, mem_laterCands]
            refine ⟨⟨?_, by simp⟩, hpr⟩
            intro e
            have := congrArg (fun z => (o z : ℕ)) e
            simp at this
          exact_mod_cast this
        · exact ⟨le_rfl, Nat.cast_nonneg _⟩
      · rw [dif_neg h2]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · -- condition (2)
    intro p
    by_cases hm : 2 ≤ m
    · rw [hsumx hm p]
      have hb0 : b 0 p = R p * (m.choose 2 : ℝ) := rmes_aux_b0 R o ρ p
      split_ifs <;> linarith [(hbb (m - 2) p).1]
    · have : ∀ x, π p x = 0 := by
        intro x
        have := (o x).2
        simp only [π, if_neg (show ¬ ((o x : ℕ) + 3 ≤ m) by omega),
          dif_neg (show ¬ ((o x : ℕ) + 2 = m) by omega)]
      rw [sum_congr rfl fun x _ => this x, sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hR0 p)
  · -- condition (3)
    intro x
    by_cases h3 : (o x : ℕ) + 3 ≤ m
    · simp only [π, if_pos h3]
      rw [rmes_aux_pay_eq R o ρ (o x) h3]
      have hrx := (hpart (o x) (o x).2 (by omega) h3).1.2.1
      simp only [Fin.eta, Equiv.symm_apply_apply] at hrx ⊢
      rw [hrx]
    · by_cases h2 : (o x : ℕ) + 2 = m
      · have hm : 2 ≤ m := by omega
        have hox : (o x : ℕ) = m - 2 := by omega
        have hle : ∀ p, π p x ≤ b (o x) p := by
          intro p
          simp only [π, if_neg h3, dif_pos h2]
          split_ifs
          · exact le_rfl
          · exact (hbb _ p).1
        calc ∑ p, π p x ≤ ∑ p, b (o x) p := sum_le_sum fun p _ => hle p
          _ = 1 := by rw [hox]; exact htotj hm
          _ = (m : ℝ) - ((o x : ℕ) + 1 : ℝ) := by
              rw [hox, Nat.cast_sub hm]; push_cast; ring
      · simp only [π, if_neg h3, dif_neg h2, sum_const_zero]
        have : (o x : ℕ) + 1 = m := by have := (o x).2; omega
        rw [show ((o x : ℕ) + 1 : ℝ) = (m : ℝ) by exact_mod_cast this]; simp
  · -- condition (4)
    by_cases hm : 2 ≤ m
    · rw [sum_congr rfl fun p _ => hsumx hm p]
      rw [sum_add_distrib, sum_sub_distrib, ← hC, htotj hm]
      set xj := o.symm ⟨m - 2, by omega⟩
      set yj := o.symm ⟨m - 2 + 1, by omega⟩
      have hmj := hmaj xj yj (by simp [xj]; omega) (by simp [yj]; omega)
      have hne : xj ≠ yj := by
        intro e; have := congrArg (fun z => (o z : ℕ)) e; simp [xj, yj] at this
      have hsplit : ∑ p ∈ univ.filter (fun p : Ranking m => p.Prefers xj yj), b (m - 2) p +
          ∑ p ∈ univ.filter (fun p : Ranking m => ¬ p.Prefers xj yj), b (m - 2) p = 1 := by
        rw [sum_filter_add_sum_filter_not, htotj hm]
      have hfe : univ.filter (fun p : Ranking m => p.Prefers yj xj) =
          univ.filter (fun p : Ranking m => ¬ p.Prefers xj yj) := by
        apply filter_congr
        intro p _
        unfold Ranking.Prefers
        have : p xj ≠ p yj := fun e => hne (p.injective e)
        constructor
        · intro h h'; exact lt_asymm h h'
        · intro h; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm this)
      rw [hfe] at hmj
      rw [← sum_filter]
      linarith
    · have hC0 : m.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have : ∀ p x, π p x = 0 := by
        intro p x
        have := (o x).2
        simp only [π, if_neg (show ¬ ((o x : ℕ) + 3 ≤ m) by omega),
          dif_neg (show ¬ ((o x : ℕ) + 2 = m) by omega)]
      simp only [this, sum_const_zero, hC0]
      norm_num

end PropRankAgg.PRA

-- ===== Solutions/Sol_theorem_A_2_main.lean =====

open ManipPotential PropRankAgg

theorem solution {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) :
    (∀ (o : Ranking m) (ρ : ℕ → ℝ) (k : ℕ), k + 3 ≤ m → IsRMESPartialRun R o ρ k →
      ∃ x ∈ laterCands o k, ∃ ρx : ℝ,
        IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) x (laterCands o k)
          ((m : ℝ) - ((k : ℝ) + 1)) ρx) ∧
    (∃ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESRun R o ρ) ∧
    ∀ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESRun R o ρ → RankPriceable R o :=
  ⟨fun o ρ k hk hrun => PropRankAgg.PRA.rmes_claim1 R hR o ρ k hk hrun,
    PropRankAgg.PRA.rmes_exists R hR,
    fun o ρ hrun => PropRankAgg.PRA.rmes_claim2 R hR o ρ hrun⟩
