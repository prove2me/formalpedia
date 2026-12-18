-- Prove2me | solution 1 for PropRankAgg.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:19:47.583682+00:00
-- url     : https://prove2.me/submissions/109de0c6-e829-42d3-a5c3-9e7855d29ff7

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES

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

-- ===== Solutions/PRA/RMESA3.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

/-- `u(≻, x_l, X_l)` as a real number (`0` past the last round). -/
noncomputable def a3_aux_u (o p : Ranking m) (l : ℕ) : ℝ :=
  if h : l < m then (candUtil p (o.symm ⟨l, h⟩) (laterCands o l) : ℝ) else 0

lemma a3_aux_u_nonneg (o p : Ranking m) (l : ℕ) : 0 ≤ a3_aux_u o p l := by
  unfold a3_aux_u; split_ifs <;> positivity

lemma a3_aux_u_le (o p : Ranking m) (l : ℕ) (hm : 1 ≤ m) : a3_aux_u o p l ≤ (m : ℝ) - 1 := by
  unfold a3_aux_u
  split_ifs with h
  · have h1 := candUtil_le p (o.symm ⟨l, h⟩) (laterCands o l) (symm_mem_laterCands o l h)
    rw [card_laterCands] at h1
    have h3 : candUtil p (o.symm ⟨l, h⟩) (laterCands o l) ≤ m - 1 := by omega
    have h2 : ((candUtil p (o.symm ⟨l, h⟩) (laterCands o l) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_sub hm] at h2
    simpa using h2
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

lemma a3_aux_succ (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (j : ℕ) (hj : j + 3 ≤ m)
    (p : Ranking m) :
    rmesBudget R o ρ (j + 1) p = rmesBudget R o ρ j p -
      min (min (ρ j * rmesBudget R o ρ 0 p * a3_aux_u o p j) (rmesBudget R o ρ j p))
        (a3_aux_u o p j) := by
  have hjm : j < m := by omega
  conv_lhs => rw [rmesBudget]; beta_reduce
  rw [dif_pos hj]
  simp only [a3_aux_u, dif_pos hjm]
  rfl

lemma a3_aux_pay_le {b1 b : Ranking m → ℝ} (x : Fin m) (X : Finset (Fin m)) (ρ : ℝ) :
    rmesPay b1 b x X ρ ≤ ρ * borda b1 x X := by
  unfold rmesPay borda
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  calc min (min (ρ * b1 p * (candUtil p x X : ℝ)) (b p)) (candUtil p x X : ℝ)
      ≤ min (ρ * b1 p * (candUtil p x X : ℝ)) (b p) := min_le_left _ _
    _ ≤ ρ * b1 p * (candUtil p x X : ℝ) := min_le_left _ _
    _ = ρ * (b1 p * (candUtil p x X : ℝ)) := by ring

lemma a3_aux_price_unique {b1 b : Ranking m → ℝ} {x : Fin m} {X : Finset (Fin m)} {c ρ1 ρ2 : ℝ}
    (h1 : IsRMESPrice b1 b x X c ρ1) (h2 : IsRMESPrice b1 b x X c ρ2) : ρ1 = ρ2 :=
  le_antisymm (h1.2.2 ρ2 h2.1 h2.2.1) (h2.2.2 ρ1 h1.1 h1.2.1)

/-- Budget lower bound: if all earlier prices are at most `2/C`, then
`b_j(≻) ≥ b_1(≻) (1 - (2/C) ∑_{l<j} u(≻, x_l, X_l))`. -/
lemma a3_aux_budget (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ) :
    ∀ j, j + 3 ≤ m → (∀ l < j, ρ l ≤ 2 / (m.choose 2 : ℝ)) → ∀ p,
      rmesBudget R o ρ 0 p - 2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p *
        ∑ l ∈ range j, a3_aux_u o p l ≤ rmesBudget R o ρ j p := by
  intro j
  induction j with
  | zero => intro _ _ p; simp
  | succ j ih =>
    intro hj hρ p
    have IH := ih (by omega) (fun l hl => hρ l (by omega)) p
    rw [a3_aux_succ R o ρ j (by omega) p, sum_range_succ]
    have hb0 : 0 ≤ rmesBudget R o ρ 0 p :=
      mul_nonneg (hR.1 p).1 (Nat.cast_nonneg _)
    have hu := a3_aux_u_nonneg o p j
    have h1 : min (min (ρ j * rmesBudget R o ρ 0 p * a3_aux_u o p j) (rmesBudget R o ρ j p))
        (a3_aux_u o p j) ≤ ρ j * rmesBudget R o ρ 0 p * a3_aux_u o p j :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : ρ j * rmesBudget R o ρ 0 p * a3_aux_u o p j ≤
        2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p * a3_aux_u o p j := by
      have := hρ j (Nat.lt_succ_self j)
      have h0 : 0 ≤ rmesBudget R o ρ 0 p * a3_aux_u o p j := mul_nonneg hb0 hu
      have e1 : ρ j * rmesBudget R o ρ 0 p * a3_aux_u o p j =
          ρ j * (rmesBudget R o ρ 0 p * a3_aux_u o p j) := by ring
      have e2 : 2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p * a3_aux_u o p j =
          2 / (m.choose 2 : ℝ) * (rmesBudget R o ρ 0 p * a3_aux_u o p j) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right this h0
    have e3 : 2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p *
        (∑ l ∈ range j, a3_aux_u o p l + a3_aux_u o p j) =
        2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p * ∑ l ∈ range j, a3_aux_u o p l +
          2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p * a3_aux_u o p j := by ring
    rw [e3]
    linarith

/-- In a round `j` with `4(j+1) ≤ m` and the budget lower bound, every initial-budget Borda
maximizer `x` has RMES price `(m-j-1)/U(b₁,x,X_j)`, which is at most `2/C`. -/
lemma a3_aux_price (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ) (j : ℕ)
    (hj4 : 4 * (j + 1) ≤ m)
    (hb : ∀ p, rmesBudget R o ρ 0 p - 2 / (m.choose 2 : ℝ) * rmesBudget R o ρ 0 p *
        ∑ l ∈ range j, a3_aux_u o p l ≤ rmesBudget R o ρ j p)
    (x : Fin m) (hx : x ∈ laterCands o j)
    (hmax : ∀ y ∈ laterCands o j, borda (rmesBudget R o ρ 0) y (laterCands o j) ≤
      borda (rmesBudget R o ρ 0) x (laterCands o j)) :
    0 < borda (rmesBudget R o ρ 0) x (laterCands o j) ∧
    ((m : ℝ) - ((j : ℝ) + 1)) / borda (rmesBudget R o ρ 0) x (laterCands o j) ≤
      2 / (m.choose 2 : ℝ) ∧
    IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ j) x (laterCands o j)
      ((m : ℝ) - ((j : ℝ) + 1))
      (((m : ℝ) - ((j : ℝ) + 1)) / borda (rmesBudget R o ρ 0) x (laterCands o j)) := by
  set b0 := rmesBudget R o ρ 0 with hb0def
  set X := laterCands o j with hXdef
  set U := borda b0 x X with hUdef
  set C : ℝ := (m.choose 2 : ℝ) with hCdef
  set n : ℝ := (m : ℝ) - ((j : ℝ) + 1) with hndef
  have hm4 : (4 : ℝ) * ((j : ℝ) + 1) ≤ m := by exact_mod_cast hj4
  have hC : C = (m : ℝ) * ((m : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ m
  have hCpos : 0 < C := by rw [hC]; nlinarith
  have hb0nn : ∀ p, 0 ≤ b0 p := fun p => mul_nonneg (hR.1 p).1 (Nat.cast_nonneg _)
  have hsumb0 : ∑ p, b0 p = C := by
    simp only [hb0def, rmesBudget]; rw [← sum_mul, hR.2, one_mul]
  have hjm : j < m := by omega
  have hcard : X.card = m - j := card_laterCands o j
  have hcardR : (X.card : ℝ) - 1 = n := by
    rw [hcard, Nat.cast_sub hjm.le]; ring
  have hnpos : 0 < n := by rw [hndef]; nlinarith
  -- U ≥ C n / 2
  have hUge : C * n / 2 ≤ U := by
    have := borda_max_ge b0 X x hmax ⟨x, hx⟩
    rw [hsumb0, hcardR] at this; exact this
  have hUpos : 0 < U := by
    have : 0 < C * n / 2 := by positivity
    linarith
  have hratio : n / U ≤ 2 / C := by
    rw [div_le_div_iff₀ hUpos hCpos]; linarith
  -- each ranking's top candidate
  have htop : ∀ p, b0 p * n ≤ U := by
    intro p
    have hcpos : 0 < X.card := card_pos.2 ⟨x, hx⟩
    obtain ⟨t, ht, htv⟩ := exists_candUtil_eq p X (X.card - 1) (by omega)
    have h1 := borda_ge_single b0 hb0nn t X p
    have h2 := hmax t ht
    have hc : ((candUtil p t X : ℕ) : ℝ) = n := by
      rw [htv, Nat.cast_sub (by omega), ← hcardR]; simp
    rw [hc] at h1
    linarith
  -- each term is uncapped
  have hterm : ∀ p, min (min (n / U * b0 p * (candUtil p x X : ℝ)) (rmesBudget R o ρ j p))
      (candUtil p x X : ℝ) = n / U * b0 p * (candUtil p x X : ℝ) := by
    intro p
    have hu0 : (0 : ℝ) ≤ candUtil p x X := Nat.cast_nonneg _
    -- ≤ u
    have hle1 : n / U * b0 p * (candUtil p x X : ℝ) ≤ candUtil p x X := by
      have : n / U * b0 p ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hUpos]; linarith [htop p]
      calc n / U * b0 p * (candUtil p x X : ℝ) ≤ 1 * (candUtil p x X : ℝ) :=
            mul_le_mul_of_nonneg_right this hu0
        _ = _ := one_mul _
    -- ≤ b_j
    have hle2 : n / U * b0 p * (candUtil p x X : ℝ) ≤ rmesBudget R o ρ j p := by
      set S := ∑ l ∈ range j, a3_aux_u o p l with hS
      have hm1 : 1 ≤ m := by omega
      have hSle : S ≤ (j : ℝ) * ((m : ℝ) - 1) := by
        calc S ≤ ∑ l ∈ range j, ((m : ℝ) - 1) :=
              sum_le_sum fun l _ => a3_aux_u_le o p l hm1
          _ = (j : ℝ) * ((m : ℝ) - 1) := by simp; ring
      have hule : (candUtil p x X : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 := candUtil_le p x X hx
        have h1' : ((candUtil p x X : ℕ) : ℝ) ≤ ((X.card - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have hcpos : 1 ≤ X.card := by rw [hcard]; omega
        rw [Nat.cast_sub hcpos, Nat.cast_one, hcardR] at h1'
        rw [hndef] at h1'
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      have hsum : 2 / C * ((candUtil p x X : ℝ) + S) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hCpos, hC]
        have hm1' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          linarith
        nlinarith
      have hA : n / U * b0 p * (candUtil p x X : ℝ) ≤ 2 / C * b0 p * (candUtil p x X : ℝ) := by
        have h0 : 0 ≤ b0 p * (candUtil p x X : ℝ) := mul_nonneg (hb0nn p) hu0
        have e1 : n / U * b0 p * (candUtil p x X : ℝ) = n / U * (b0 p * (candUtil p x X : ℝ)) :=
          by ring
        have e2 : 2 / C * b0 p * (candUtil p x X : ℝ) = 2 / C * (b0 p * (candUtil p x X : ℝ)) :=
          by ring
        rw [e1, e2]; exact mul_le_mul_of_nonneg_right hratio h0
      have hB : b0 p * (2 / C * ((candUtil p x X : ℝ) + S)) ≤ b0 p := by
        calc b0 p * (2 / C * ((candUtil p x X : ℝ) + S)) ≤ b0 p * 1 :=
              mul_le_mul_of_nonneg_left hsum (hb0nn p)
          _ = b0 p := mul_one _
      have e3 : b0 p * (2 / C * ((candUtil p x X : ℝ) + S)) =
          2 / C * b0 p * (candUtil p x X : ℝ) + 2 / C * b0 p * S := by ring
      have := hb p
      linarith
    rw [min_eq_left hle2, min_eq_left hle1]
  have hpay : rmesPay b0 (rmesBudget R o ρ j) x X (n / U) = n := by
    unfold rmesPay
    rw [sum_congr rfl (fun p _ => hterm p)]
    have : ∑ p, n / U * b0 p * (candUtil p x X : ℝ) = n / U * U := by
      rw [hUdef]; unfold borda; rw [mul_sum]; refine sum_congr rfl fun p _ => ?_; ring
    rw [this, div_mul_cancel₀ _ hUpos.ne']
  refine ⟨hUpos, hratio, div_nonneg hnpos.le hUpos.le, hpay, ?_⟩
  intro ρ' hρ' hρ'pay
  have := a3_aux_pay_le (b1 := b0) (b := rmesBudget R o ρ j) x X ρ'
  rw [hρ'pay] at this
  rw [div_le_iff₀ hUpos]; linarith

lemma a3_aux_rho_le (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (hrun : IsRMESRun R o ρ) : ∀ j, 4 * (j + 1) ≤ m → ρ j ≤ 2 / (m.choose 2 : ℝ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hb := a3_aux_budget R hR o ρ j (by omega) (fun l hl => ih l hl (by omega))
    have hjm : j < m := by omega
    have hne : (laterCands o j).Nonempty := ⟨_, symm_mem_laterCands o j hjm⟩
    obtain ⟨x, hx, hmax⟩ := (laterCands o j).exists_max_image
      (fun y => borda (rmesBudget R o ρ 0) y (laterCands o j)) hne
    obtain ⟨_, hle, hprice⟩ := a3_aux_price R hR o ρ j hj hb x hx hmax
    have := (hrun.1 j hjm (by omega) (by omega)).2 x hx _ hprice
    linarith

/-- Proposition A.3. -/
theorem rmesA3 (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ρ : ℕ → ℝ) (hrun : IsRMESRun R o ρ) (k : ℕ) (hk : k < m) (hkm : k + 1 ≤ m / 4) :
    ρ k = ((m : ℝ) - ((k : ℝ) + 1)) /
        borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) ∧
      ∀ y ∈ laterCands o k,
        borda (rmesBudget R o ρ 0) y (laterCands o k) ≤
          borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) := by
  have hk4 : 4 * (k + 1) ≤ m := by omega
  have hb := a3_aux_budget R hR o ρ k (by omega)
    (fun l hl => a3_aux_rho_le R hR o ρ hrun l (by omega))
  have hne : (laterCands o k).Nonempty := ⟨_, symm_mem_laterCands o k hk⟩
  obtain ⟨x, hx, hmax⟩ := (laterCands o k).exists_max_image
    (fun y => borda (rmesBudget R o ρ 0) y (laterCands o k)) hne
  obtain ⟨hU, _, hprice⟩ := a3_aux_price R hR o ρ k hk4 hb x hx hmax
  have hrk := hrun.1 k hk (by omega) (by omega)
  have hρk := hrk.2 x hx _ hprice
  have hpk := hrk.1
  have hpay := a3_aux_pay_le (b1 := rmesBudget R o ρ 0) (b := rmesBudget R o ρ k)
    (o.symm ⟨k, hk⟩) (laterCands o k) (ρ k)
  rw [hpk.2.1] at hpay
  have hb0nn : ∀ p, 0 ≤ rmesBudget R o ρ 0 p := fun p => mul_nonneg (hR.1 p).1 (Nat.cast_nonneg _)
  have hUk0 := borda_nonneg (rmesBudget R o ρ 0) hb0nn (o.symm ⟨k, hk⟩) (laterCands o k)
  have hnpos : (0 : ℝ) < (m : ℝ) - ((k : ℝ) + 1) := by
    have : ((k + 1 : ℕ) : ℝ) < m := by exact_mod_cast (by omega : k + 1 < m)
    push_cast at this; linarith
  have h1 := le_trans hpay (mul_le_mul_of_nonneg_right hρk hUk0)
  have hmaxk : borda (rmesBudget R o ρ 0) x (laterCands o k) ≤
      borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hU] at h1
    nlinarith
  have hmax' : ∀ y ∈ laterCands o k, borda (rmesBudget R o ρ 0) y (laterCands o k) ≤
      borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) :=
    fun y hy => le_trans (hmax y hy) hmaxk
  obtain ⟨_, _, hprice'⟩ := a3_aux_price R hR o ρ k hk4 hb (o.symm ⟨k, hk⟩)
    (symm_mem_laterCands o k hk) hmax'
  exact ⟨a3_aux_price_unique hpk hprice', hmax'⟩

end PropRankAgg.PRA

-- ===== Solutions/Sol_pA3_main.lean =====

open ManipPotential PropRankAgg

theorem solution {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ρ : ℕ → ℝ) (hrun : IsRMESRun R o ρ) (k : ℕ) (hk : k < m) (hkm : k + 1 ≤ m / 4) :
    ρ k = ((m : ℝ) - ((k : ℝ) + 1)) /
        borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) ∧
      ∀ y ∈ laterCands o k,
        borda (rmesBudget R o ρ 0) y (laterCands o k) ≤
          borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) :=
  PRA.rmesA3 R hR o ρ hrun k hk hkm
