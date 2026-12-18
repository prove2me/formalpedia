-- Prove2me | solution 1 for PropRankAgg.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:19.285368+00:00
-- url     : https://prove2.me/submissions/56b98f2f-befd-44f0-a3e3-6b84049395ce

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Theorems.hex_4e.hex_f6.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility
import Definitions.hex_1c.hex_84.Def_PropRankAgg_FB
import Definitions.hex_a5.hex_d0.Def_PropRankAgg_PairPriceable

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

-- ===== Solutions/PRA/Flow.lean =====

open Finset

namespace PropRankAgg.PRA

section FlowAux

variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P] [DecidableEq Y]

/-- Arc indicator of the auxiliary bipartite network on `(P ⊕ Y) ⊕ Bool`
(`inr false` = source, `inr true` = sink). -/
def flow_aux_arcB (E : P → Y → Prop) [∀ p y, Decidable (E p y)] :
    (P ⊕ Y) ⊕ Bool → (P ⊕ Y) ⊕ Bool → Bool
  | .inr false, .inl (.inl _) => true
  | .inl (.inl p), .inl (.inr y) => decide (E p y)
  | .inl (.inr _), .inr true => true
  | _, _ => false

/-- Capacities of the auxiliary network. -/
def flow_aux_cap (s : P → ℝ) (c : Y → ℝ) (V : ℝ) : (P ⊕ Y) ⊕ Bool → (P ⊕ Y) ⊕ Bool → ℝ
  | .inr false, .inl (.inl p) => s p
  | .inl (.inl _), .inl (.inr _) => V
  | .inl (.inr y), .inr true => c y
  | _, _ => 0

/-- The auxiliary network. -/
def flow_aux_net (E : P → Y → Prop) [∀ p y, Decidable (E p y)] (s : P → ℝ) (c : Y → ℝ) (V : ℝ)
    (hs : ∀ p, 0 ≤ s p) (hc : ∀ y, 0 ≤ c y) (hV : 0 ≤ V) :
    FlowsNetworks.MaxFlow.Network ((P ⊕ Y) ⊕ Bool) where
  arcs := univ.filter (fun e => flow_aux_arcB E e.1 e.2 = true)
  loopless := by
    rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    rcases u with (u | u) | (_ | _) <;> rcases v with (v | v) | (_ | _) <;>
      simp_all [flow_aux_arcB]
  cap := flow_aux_cap s c V
  cap_nonneg := by
    rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    rcases u with (u | u) | (_ | _) <;> rcases v with (v | v) | (_ | _) <;>
      simp_all [flow_aux_arcB, flow_aux_cap]

lemma flow_aux_sum_out {N : Type} [Fintype N] [DecidableEq N] (A : Finset (N × N))
    (g : N → N → ℝ) (hg : ∀ u v, (u, v) ∉ A → g u v = 0) (v : N) :
    ∑ e ∈ A.filter (fun e => e.1 = v), g e.1 e.2 = ∑ u, g v u := by
  rw [sum_filter]
  rw [sum_subset (subset_univ A) (fun e _ he => by rw [hg e.1 e.2 he]; simp)]
  rw [← univ_product_univ, sum_product]
  rw [sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma flow_aux_sum_in {N : Type} [Fintype N] [DecidableEq N] (A : Finset (N × N))
    (g : N → N → ℝ) (hg : ∀ u v, (u, v) ∉ A → g u v = 0) (v : N) :
    ∑ e ∈ A.filter (fun e => e.2 = v), g e.1 e.2 = ∑ u, g u v := by
  rw [sum_filter]
  rw [sum_subset (subset_univ A) (fun e _ he => by rw [hg e.1 e.2 he]; simp)]
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp

end FlowAux

/-- Bipartite max-flow lower bound (supply/capacity form of the max-flow min-cut theorem for a
bipartite network `s → P → Y → t` with uncapacitated middle arcs). -/
theorem bip_flow {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P] [DecidableEq Y]
    (E : P → Y → Prop) [∀ p y, Decidable (E p y)] (s : P → ℝ) (c : Y → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hc : ∀ y, 0 ≤ c y) (V : ℝ)
    (hV : ∀ Z : Finset Y, V ≤ ∑ y ∈ Zᶜ, c y + ∑ p ∈ univ.filter (fun p => ∃ y ∈ Z, E p y), s p) :
    ∃ a : P → Y → ℝ, (∀ p y, 0 ≤ a p y) ∧ (∀ p y, ¬ E p y → a p y = 0) ∧
      (∀ p, ∑ y, a p y ≤ s p) ∧ (∀ y, ∑ p, a p y ≤ c y) ∧ V ≤ ∑ p, ∑ y, a p y := by
  classical
  set V' := max V 0 with hV'def
  have hV'0 : 0 ≤ V' := le_max_right _ _
  have hV' : ∀ Z : Finset Y,
      V' ≤ ∑ y ∈ Zᶜ, c y + ∑ p ∈ univ.filter (fun p => ∃ y ∈ Z, E p y), s p := by
    intro Z
    refine max_le (hV Z) ?_
    exact add_nonneg (sum_nonneg fun y _ => hc y) (sum_nonneg fun p _ => hs p)
  set G := flow_aux_net E s c V' hs hc hV'0 with hG
  let src : (P ⊕ Y) ⊕ Bool := .inr false
  let snk : (P ⊕ Y) ⊕ Bool := .inr true
  let w : (P ⊕ Y) ⊕ Bool → ℝ := fun v => if v = snk then V' else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by
    simp only [w]; split_ifs <;> simp [hV'0]
  have hmemA : ∀ u v, (u, v) ∈ G.arcs ↔ flow_aux_arcB E u v = true := by
    intro u v; simp [G, flow_aux_net]
  have hcapA : ∀ u v, G.cap u v = flow_aux_cap s c V' u v := fun _ _ => rfl
  have hcut : ∀ X : Finset ((P ⊕ Y) ⊕ Bool), Disjoint X {src} →
      X.sum w ≤ FlowsNetworks.MaxFlow.arcSum G G.cap Xᶜ X := by
    intro X hX
    have hsrc : src ∉ X := by
      intro h; exact disjoint_left.1 hX h (mem_singleton_self _)
    have hnn : 0 ≤ FlowsNetworks.MaxFlow.arcSum G G.cap Xᶜ X := by
      unfold FlowsNetworks.MaxFlow.arcSum FlowsNetworks.MaxFlow.arcsBetween
      exact sum_nonneg fun e he => G.cap_nonneg e (mem_filter.1 he).1
    have hXsum : X.sum w = if snk ∈ X then V' else 0 := by
      simp only [w]
      rw [sum_ite_eq']
    rw [hXsum]
    split_ifs with hsnk
    swap
    · exact hnn
    unfold FlowsNetworks.MaxFlow.arcSum FlowsNetworks.MaxFlow.arcsBetween
    by_cases hbad : ∃ p y, E p y ∧ (Sum.inl (Sum.inl p) : (P ⊕ Y) ⊕ Bool) ∉ X ∧
        (Sum.inl (Sum.inr y) : (P ⊕ Y) ⊕ Bool) ∈ X
    · obtain ⟨p, y, hE, hp, hy⟩ := hbad
      have hmem : ((Sum.inl (Sum.inl p), Sum.inl (Sum.inr y)) : _ × _) ∈
          G.arcs.filter (fun e => e.1 ∈ Xᶜ ∧ e.2 ∈ X) := by
        rw [mem_filter, hmemA]
        simp [flow_aux_arcB, hE, hp, hy]
      have := single_le_sum (f := fun e : ((P ⊕ Y) ⊕ Bool) × ((P ⊕ Y) ⊕ Bool) => G.cap e.1 e.2)
        (fun e he => G.cap_nonneg e (mem_filter.1 he).1) hmem
      simpa [hcapA, flow_aux_cap] using this
    · push Not at hbad
      set Z : Finset Y := univ.filter (fun y => (Sum.inl (Sum.inr y) : (P ⊕ Y) ⊕ Bool) ∈ X)
      set NZ : Finset P := univ.filter (fun p => ∃ y ∈ Z, E p y)
      have hdisj : Disjoint (NZ.image (fun p => ((Sum.inr false : (P ⊕ Y) ⊕ Bool),
            (Sum.inl (Sum.inl p) : (P ⊕ Y) ⊕ Bool))))
          (Zᶜ.image (fun y => ((Sum.inl (Sum.inr y) : (P ⊕ Y) ⊕ Bool),
            (Sum.inr true : (P ⊕ Y) ⊕ Bool)))) := by
        rw [disjoint_left]
        intro e h1 h2
        simp only [mem_image] at h1 h2
        obtain ⟨p, _, rfl⟩ := h1
        obtain ⟨y, _, he⟩ := h2
        simp at he
      have hsub : NZ.image (fun p => ((Sum.inr false : (P ⊕ Y) ⊕ Bool),
            (Sum.inl (Sum.inl p) : (P ⊕ Y) ⊕ Bool))) ∪
          Zᶜ.image (fun y => ((Sum.inl (Sum.inr y) : (P ⊕ Y) ⊕ Bool),
            (Sum.inr true : (P ⊕ Y) ⊕ Bool))) ⊆
          G.arcs.filter (fun e => e.1 ∈ Xᶜ ∧ e.2 ∈ X) := by
        intro e he
        rcases mem_union.1 he with h | h
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
          simp only [NZ, Z, mem_filter, mem_univ, true_and] at hp
          obtain ⟨y, hy, hE⟩ := hp
          have hpX : (Sum.inl (Sum.inl p) : (P ⊕ Y) ⊕ Bool) ∈ X := by
            by_contra hpX; exact hbad p y hE hpX hy
          rw [mem_filter, hmemA]
          exact ⟨by simp [flow_aux_arcB], by simpa [src] using hsrc, hpX⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          simp only [Z, mem_compl, mem_filter, mem_univ, true_and] at hy
          rw [mem_filter, hmemA]
          exact ⟨by simp [flow_aux_arcB], by simpa using hy, hsnk⟩
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun e : ((P ⊕ Y) ⊕ Bool) × ((P ⊕ Y) ⊕ Bool) => G.cap e.1 e.2)
        (fun e he _ => G.cap_nonneg e (mem_filter.1 he).1)
      rw [sum_union hdisj, sum_image (fun a _ b _ h => by simpa using h),
        sum_image (fun a _ b _ h => by simpa using h)] at hle
      have hc1 : ∀ x, G.cap (Sum.inr false) (Sum.inl (Sum.inl x)) = s x := fun _ => rfl
      have hc2 : ∀ y, G.cap (Sum.inl (Sum.inr y)) (Sum.inr true) = c y := fun _ => rfl
      simp only [hc1, hc2] at hle
      have := hV' Z
      linarith
  obtain ⟨g, hsupp, hbd, hcons⟩ :=
    ChenCapacityTerminals.Exact.Cert.demand_feasibility G {src} w hw hcut
  have hz : ∀ u v, flow_aux_arcB E u v = false → g u v = 0 := by
    intro u v h
    apply hsupp
    rw [hmemA, h]; simp
  have hsupp' : ∀ u v, (u, v) ∉ G.arcs → g u v = 0 := hsupp
  have hnet : ∀ v, FlowsNetworks.MaxFlow.netFlowOut G g v = ∑ u, g v u - ∑ u, g u v := by
    intro v
    unfold FlowsNetworks.MaxFlow.netFlowOut
    rw [flow_aux_sum_out G.arcs g hsupp' v, flow_aux_sum_in G.arcs g hsupp' v]
  have hg0 : ∀ u v, 0 ≤ g u v := by
    intro u v
    by_cases h : (u, v) ∈ G.arcs
    · exact (hbd (u, v) h).1
    · rw [hsupp' u v h]
  have hgcap : ∀ u v, (u, v) ∈ G.arcs → g u v ≤ flow_aux_cap s c V' u v :=
    fun u v h => (hbd (u, v) h).2
  refine ⟨fun p y => g (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr y)), fun p y => hg0 _ _, ?_, ?_, ?_, ?_⟩
  · intro p y hE
    apply hz; simp [flow_aux_arcB, hE]
  · -- rows
    intro p
    have h := hcons (Sum.inl (Sum.inl p)) (by simp [src])
    rw [hnet] at h
    simp only [w, snk, reduceCtorEq, if_false] at h
    simp only [Fintype.sum_sum_type, Fintype.sum_bool] at h
    have e1 : ∀ p', g (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl p')) = 0 :=
      fun p' => hz _ _ (by simp [flow_aux_arcB])
    have e2 : g (Sum.inl (Sum.inl p)) (Sum.inr true) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e3 : g (Sum.inl (Sum.inl p)) (Sum.inr false) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e4 : ∀ p', g (Sum.inl (Sum.inl p')) (Sum.inl (Sum.inl p)) = 0 :=
      fun p' => hz _ _ (by simp [flow_aux_arcB])
    have e5 : ∀ y, g (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inl p)) = 0 :=
      fun y => hz _ _ (by simp [flow_aux_arcB])
    have e6 : g (Sum.inr true) (Sum.inl (Sum.inl p)) = 0 := hz _ _ (by simp [flow_aux_arcB])
    simp only [e1, e2, e3, e4, e5, e6, sum_const_zero, zero_add, add_zero] at h
    have hcap := hgcap (Sum.inr false) (Sum.inl (Sum.inl p)) (by rw [hmemA]; simp [flow_aux_arcB])
    simp only [flow_aux_cap] at hcap
    linarith
  · -- columns
    intro y
    have h := hcons (Sum.inl (Sum.inr y)) (by simp [src])
    rw [hnet] at h
    simp only [w, snk, reduceCtorEq, if_false] at h
    simp only [Fintype.sum_sum_type, Fintype.sum_bool] at h
    have e1 : ∀ p', g (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inl p')) = 0 :=
      fun p' => hz _ _ (by simp [flow_aux_arcB])
    have e1' : ∀ y', g (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inr y')) = 0 :=
      fun y' => hz _ _ (by simp [flow_aux_arcB])
    have e3 : g (Sum.inl (Sum.inr y)) (Sum.inr false) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e5 : ∀ y', g (Sum.inl (Sum.inr y')) (Sum.inl (Sum.inr y)) = 0 :=
      fun y' => hz _ _ (by simp [flow_aux_arcB])
    have e6 : g (Sum.inr true) (Sum.inl (Sum.inr y)) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e7 : g (Sum.inr false) (Sum.inl (Sum.inr y)) = 0 := hz _ _ (by simp [flow_aux_arcB])
    simp only [e1, e1', e3, e5, e6, e7, sum_const_zero, zero_add, add_zero] at h
    have hcap := hgcap (Sum.inl (Sum.inr y)) (Sum.inr true) (by rw [hmemA]; simp [flow_aux_arcB])
    simp only [flow_aux_cap] at hcap
    linarith
  · -- total
    have h := hcons snk (by simp [src, snk])
    rw [hnet] at h
    simp only [w, snk, if_true] at h
    simp only [Fintype.sum_sum_type, Fintype.sum_bool] at h
    have e1 : ∀ p', g (Sum.inr true) (Sum.inl (Sum.inl p')) = 0 :=
      fun p' => hz _ _ (by simp [flow_aux_arcB])
    have e1' : ∀ y', g (Sum.inr true) (Sum.inl (Sum.inr y')) = 0 :=
      fun y' => hz _ _ (by simp [flow_aux_arcB])
    have e2 : g (Sum.inr true) (Sum.inr true) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e3 : g (Sum.inr true) (Sum.inr false) = 0 := hz _ _ (by simp [flow_aux_arcB])
    have e4 : ∀ p', g (Sum.inl (Sum.inl p')) (Sum.inr true) = 0 :=
      fun p' => hz _ _ (by simp [flow_aux_arcB])
    have e5 : g (Sum.inr false) (Sum.inr true) = 0 := hz _ _ (by simp [flow_aux_arcB])
    simp only [e1, e1', e2, e3, e4, e5, sum_const_zero, zero_add, add_zero] at h
    -- h : -(0 - ∑ y, g (r y) snk) = V'  (up to normalization)
    have hcol : ∀ y, ∑ p, g (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr y)) =
        g (Sum.inl (Sum.inr y)) (Sum.inr true) := by
      intro y
      have h := hcons (Sum.inl (Sum.inr y)) (by simp [src])
      rw [hnet] at h
      simp only [w, snk, reduceCtorEq, if_false] at h
      simp only [Fintype.sum_sum_type, Fintype.sum_bool] at h
      have e1 : ∀ p', g (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inl p')) = 0 :=
        fun p' => hz _ _ (by simp [flow_aux_arcB])
      have e1' : ∀ y', g (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inr y')) = 0 :=
        fun y' => hz _ _ (by simp [flow_aux_arcB])
      have e3 : g (Sum.inl (Sum.inr y)) (Sum.inr false) = 0 := hz _ _ (by simp [flow_aux_arcB])
      have e5 : ∀ y', g (Sum.inl (Sum.inr y')) (Sum.inl (Sum.inr y)) = 0 :=
        fun y' => hz _ _ (by simp [flow_aux_arcB])
      have e6 : g (Sum.inr true) (Sum.inl (Sum.inr y)) = 0 := hz _ _ (by simp [flow_aux_arcB])
      have e7 : g (Sum.inr false) (Sum.inl (Sum.inr y)) = 0 := hz _ _ (by simp [flow_aux_arcB])
      simp only [e1, e1', e3, e5, e6, e7, sum_const_zero, zero_add, add_zero] at h
      linarith
    rw [sum_comm]
    simp only [hcol]
    have : V ≤ V' := le_max_left _ _
    linarith

end PropRankAgg.PRA

-- ===== Solutions/PRA/FBBase.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

/-- An explicit decomposition of the FB vertex type. -/
def fbb_aux_equiv (m : ℕ) : FBVertex m ≃ (Unit ⊕ (Ranking m ⊕ Fin m)) ⊕ Unit where
  toFun
    | .source => .inl (.inl ())
    | .rank p => .inl (.inr (.inl p))
    | .cand y => .inl (.inr (.inr y))
    | .sink => .inr ()
  invFun
    | .inl (.inl _) => .source
    | .inl (.inr (.inl p)) => .rank p
    | .inl (.inr (.inr y)) => .cand y
    | .inr _ => .sink
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with ((_ | (_ | _)) | _) <;> rfl

theorem fbv_sum (F : FBVertex m → ℝ) :
    ∑ v, F v = F .source + ∑ p, F (.rank p) + ∑ y, F (.cand y) + F .sink := by
  rw [← Equiv.sum_comp (fbb_aux_equiv m).symm F]
  simp only [Fintype.sum_sum_type, Fintype.univ_unit, sum_singleton, add_assoc]
  rfl

/-- Basic structure of any flow in the FB network `G_{x}` (budgets `b`, remaining set `X`). -/
theorem fb_flow_props (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m))
    (f : FBVertex m → FBVertex m → ℝ) (hf : (fbNetwork b x X).IsFlow f) :
    (∀ p, 0 ≤ f .source (.rank p) ∧ f .source (.rank p) ≤ b p) ∧
    (∀ p, f .source (.rank p) = ∑ y, f (.rank p) (.cand y)) ∧
    (∀ p y, 0 ≤ f (.rank p) (.cand y)) ∧
    (∀ p y, ¬ (y ∈ X ∧ y ≠ x ∧ p.Prefers x y) → f (.rank p) (.cand y) = 0) ∧
    (∀ y, ∑ p, f (.rank p) (.cand y) = f (.cand y) .sink) ∧
    (∀ y, 0 ≤ f (.cand y) .sink ∧ f (.cand y) .sink ≤ 1) ∧
    (∀ y, ¬ (y ∈ X ∧ y ≠ x) → f (.cand y) .sink = 0) ∧
    (fbNetwork b x X).value f = ∑ p, f .source (.rank p) := by
  obtain ⟨hnn, hoff, hcap, hcons⟩ := hf
  have z : ∀ u v, ¬ (fbNetwork b x X).edge u v → f u v = 0 := hoff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨hnn _ _, ?_⟩
    have := hcap .source (.rank p) (by simp [fbNetwork])
    simp only [fbNetwork] at this
    exact_mod_cast this
  · intro p
    have h := hcons (.rank p) (by simp [fbNetwork]) (by simp [fbNetwork])
    rw [fbv_sum (fun u => f u (.rank p)), fbv_sum (fun w => f (.rank p) w)] at h
    have e1 : ∑ q, f (.rank q) (.rank p) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e2 : ∑ y, f (.cand y) (.rank p) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e3 : ∑ q, f (.rank p) (.rank q) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e4 : f .sink (.rank p) = 0 := z _ _ (by simp [fbNetwork])
    have e5 : f (.rank p) .source = 0 := z _ _ (by simp [fbNetwork])
    have e6 : f (.rank p) .sink = 0 := z _ _ (by simp [fbNetwork])
    rw [e1, e2, e3, e4, e5, e6] at h
    linarith
  · intro p y; exact hnn _ _
  · intro p y hy
    exact z _ _ (by simpa [fbNetwork] using hy)
  · intro y
    have h := hcons (.cand y) (by simp [fbNetwork]) (by simp [fbNetwork])
    rw [fbv_sum (fun u => f u (.cand y)), fbv_sum (fun w => f (.cand y) w)] at h
    have e1 : ∑ q, f (.cand q) (.cand y) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e2 : ∑ q, f (.cand y) (.cand q) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e3 : ∑ q, f (.cand y) (.rank q) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e4 : f .sink (.cand y) = 0 := z _ _ (by simp [fbNetwork])
    have e5 : f (.cand y) .source = 0 := z _ _ (by simp [fbNetwork])
    have e6 : f .source (.cand y) = 0 := z _ _ (by simp [fbNetwork])
    rw [e1, e2, e3, e4, e5, e6] at h
    linarith
  · intro y
    refine ⟨hnn _ _, ?_⟩
    by_cases hy : y ∈ X ∧ y ≠ x
    · have := hcap (.cand y) .sink (by simpa [fbNetwork] using hy)
      simp only [fbNetwork] at this
      exact_mod_cast this
    · rw [z _ _ (by simpa [fbNetwork] using hy)]; norm_num
  · intro y hy
    exact z _ _ (by simpa [fbNetwork] using hy)
  · unfold FlowNetwork.value
    simp only [fbNetwork]
    rw [fbv_sum (fun v => f .source v), fbv_sum (fun v => f v .source)]
    have e1 : ∑ q, f (.rank q) .source = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e2 : ∑ q, f (.cand q) .source = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e3 : ∑ q, f .source (.cand q) = 0 :=
      sum_eq_zero fun q _ => z _ _ (by simp [fbNetwork])
    have e4 : f .source .source = 0 := z _ _ (by simp [fbNetwork])
    have e5 : f .source .sink = 0 := z _ _ (by simp [fbNetwork])
    have e6 : f .sink .source = 0 := z _ _ (by simp [fbNetwork])
    rw [e1, e2, e3, e4, e5, e6]
    ring

/-- The flow induced by an assignment. -/
def fbb_aux_g (a : Ranking m → Fin m → ℝ) : FBVertex m → FBVertex m → ℝ
  | .source, .rank p => ∑ y, a p y
  | .rank p, .cand y => a p y
  | .cand y, .sink => ∑ p, a p y
  | _, _ => 0

/-- Every assignment of payments from rankings to the candidates below `x` (supported on the
edges, rows bounded by the budgets, columns by `1`) is realized by a flow of `G_x`. -/
theorem fb_flow_of_assignment (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m))
    (a : Ranking m → Fin m → ℝ) (ha : ∀ p y, 0 ≤ a p y)
    (haE : ∀ p y, ¬ (y ∈ X ∧ y ≠ x ∧ p.Prefers x y) → a p y = 0)
    (hrow : ∀ p, ∑ y, a p y ≤ b p) (hcol : ∀ y, ∑ p, a p y ≤ 1) :
    ∃ g, (fbNetwork b x X).IsFlow g ∧ (fbNetwork b x X).value g = ∑ p, ∑ y, a p y ∧
      ∀ p, g .source (.rank p) = ∑ y, a p y := by
  refine ⟨fbb_aux_g a, ⟨?_, ?_, ?_, ?_⟩, ?_, fun p => rfl⟩
  · intro u v
    cases u <;> cases v <;> simp only [fbb_aux_g, le_refl] <;>
      first | exact sum_nonneg fun _ _ => ha _ _ | exact ha _ _
  · intro u v huv
    cases u <;> cases v <;> simp only [fbb_aux_g] <;> simp [fbNetwork] at huv
    · exact haE _ _ (by simpa using huv)
    · exact sum_eq_zero fun p _ => haE _ _ (fun h => h.2.1 (huv h.1))
  · intro u v huv
    cases u <;> cases v <;> simp [fbNetwork] at huv ⊢
    · simp only [fbb_aux_g]; exact_mod_cast hrow _
    · simp only [fbb_aux_g]; exact_mod_cast hcol _
  · intro v hs ht
    cases v with
    | source => exact absurd rfl hs
    | sink => exact absurd rfl ht
    | rank p =>
      rw [fbv_sum (fun u => fbb_aux_g a u (.rank p)), fbv_sum (fun w => fbb_aux_g a (.rank p) w)]
      simp [fbb_aux_g]
    | cand y =>
      rw [fbv_sum (fun u => fbb_aux_g a u (.cand y)), fbv_sum (fun w => fbb_aux_g a (.cand y) w)]
      simp [fbb_aux_g]
  · unfold FlowNetwork.value
    simp only [fbNetwork]
    rw [fbv_sum (fun v => fbb_aux_g a .source v), fbv_sum (fun v => fbb_aux_g a v .source)]
    simp [fbb_aux_g]

end PropRankAgg.PRA

-- ===== Solutions/PRA/FB.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

lemma fb_aux_pay (R : Ranking m → ℝ) (flows : ℕ → FBVertex m → FBVertex m → ℝ) (k : ℕ)
    (p : Ranking m) :
    fbBudget R flows k p - fbBudget R flows (k + 1) p = flows k .source (.rank p) := by
  show _ - (fbBudget R flows k p - flows k .source (.rank p)) = _
  ring

lemma fb_aux_n (k : ℕ) (h : k < m) : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - (k + 1) := by
  have e : (m - 1 - k : ℕ) + k + 1 = m := by omega
  have e2 := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e2
  linarith

lemma fb_aux_cardY (o : Ranking m) (k : ℕ) (h : k < m) :
    (((laterCands o k).erase (o.symm ⟨k, h⟩)).card : ℝ) = (m : ℝ) - (k + 1) := by
  rw [card_erase_of_mem (symm_mem_laterCands o k h), card_laterCands, ← fb_aux_n k h]
  congr 1; omega

lemma fb_aux_val_le (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m))
    (f : FBVertex m → FBVertex m → ℝ) (hf : (fbNetwork b x X).IsFlow f) :
    ∑ p, f .source (.rank p) ≤ ((X.erase x).card : ℝ) := by
  obtain ⟨-, h2, -, -, h5, h6, h7, -⟩ := fb_flow_props b x X f hf
  calc ∑ p, f .source (.rank p) = ∑ p, ∑ y, f (.rank p) (.cand y) :=
        sum_congr rfl (fun p _ => h2 p)
    _ = ∑ y, ∑ p, f (.rank p) (.cand y) := sum_comm
    _ = ∑ y, f (.cand y) .sink := sum_congr rfl (fun y _ => h5 y)
    _ = ∑ y ∈ X.erase x, f (.cand y) .sink := by
        refine (sum_subset (subset_univ _) ?_).symm
        intro y _ hy
        apply h7
        rintro ⟨h1, h2⟩
        exact hy (mem_erase.2 ⟨h2, h1⟩)
    _ ≤ ∑ y ∈ X.erase x, (1 : ℝ) := sum_le_sum (fun y _ => (h6 y).2)
    _ = ((X.erase x).card : ℝ) := by simp

lemma fb_aux_ge_assign (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m))
    (f : FBVertex m → FBVertex m → ℝ) (hf : (fbNetwork b x X).IsMaxFlow f)
    (a : Ranking m → Fin m → ℝ) (ha : ∀ p y, 0 ≤ a p y)
    (haE : ∀ p y, ¬ (y ∈ X ∧ y ≠ x ∧ p.Prefers x y) → a p y = 0)
    (hrow : ∀ p, ∑ y, a p y ≤ b p) (hcol : ∀ y, ∑ p, a p y ≤ 1) :
    ∑ p, ∑ y, a p y ≤ ∑ p, f .source (.rank p) := by
  obtain ⟨g, hg, hval, -⟩ := fb_flow_of_assignment b x X a ha haE hrow hcol
  have h1 := hf.2 g hg
  have h2 := (fb_flow_props b x X f hf.1).2.2.2.2.2.2.2
  rw [hval, h2] at h1
  exact h1

/-- Hall-type lower bound on the value of a maximum flow of `G_x`. -/
lemma fb_aux_hall (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (f : FBVertex m → FBVertex m → ℝ) (hf : (fbNetwork b x X).IsMaxFlow f) (V : ℝ)
    (hV : ∀ Z ⊆ X.erase x, V ≤ (((X.erase x).card : ℝ) - Z.card) +
        ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p) :
    V ≤ ∑ p, f .source (.rank p) := by
  have hHall : ∀ Z : Finset (Fin m), V ≤ ∑ y ∈ Zᶜ, (if y ∈ X ∧ y ≠ x then (1 : ℝ) else 0) +
      ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, y ∈ X ∧ y ≠ x ∧ p.Prefers x y), b p := by
    intro Z
    have hsub : Z.filter (· ∈ X.erase x) ⊆ X.erase x := fun y hy => (mem_filter.1 hy).2
    have h := hV _ hsub
    have hc1 : ∑ y ∈ Zᶜ, (if y ∈ X ∧ y ≠ x then (1 : ℝ) else 0) =
        (((X.erase x).filter (· ∉ Z)).card : ℝ) := by
      rw [sum_boole]
      congr 2
      ext y
      simp only [mem_filter, mem_compl, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3, h2⟩, h1⟩
      · rintro ⟨⟨h3, h2⟩, h1⟩; exact ⟨h1, h2, h3⟩
    have hc2 := card_filter_add_card_filter_not (s := X.erase x) (fun y => y ∈ Z)
    have hc3 : (X.erase x).filter (fun y => y ∈ Z) = Z.filter (· ∈ X.erase x) := by
      ext y; simp only [mem_filter]; exact and_comm
    rw [hc3] at hc2
    have hN : univ.filter (fun p : Ranking m => ∃ y ∈ Z, y ∈ X ∧ y ≠ x ∧ p.Prefers x y) =
        univ.filter (fun p : Ranking m => ∃ y ∈ Z.filter (· ∈ X.erase x), p.Prefers x y) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨y, hy, h1, h2, h3⟩; exact ⟨y, ⟨hy, h2, h1⟩, h3⟩
      · rintro ⟨y, ⟨hy, h2, h1⟩, h3⟩; exact ⟨y, hy, h1, h2, h3⟩
    rw [hc1, hN]
    have hc4 : (((X.erase x).filter (· ∉ Z)).card : ℝ) + ((Z.filter (· ∈ X.erase x)).card : ℝ) =
        ((X.erase x).card : ℝ) := by
      rw [add_comm]; exact_mod_cast hc2
    linarith
  obtain ⟨a, ha, haE, hrow, hcol, hVa⟩ := bip_flow (P := Ranking m) (Y := Fin m)
    (fun p y => y ∈ X ∧ y ≠ x ∧ p.Prefers x y) b (fun y => if y ∈ X ∧ y ≠ x then 1 else 0)
    hb (fun y => by split_ifs <;> norm_num) V
    (fun Z => by have h := hHall Z; convert h using 3; ext p; simp only [mem_filter])
  refine hVa.trans (fb_aux_ge_assign b x X f hf a ha haE hrow (fun y => (hcol y).trans ?_))
  split_ifs <;> norm_num

lemma fb_aux_cu (p : Ranking m) (z : Fin m) (X : Finset (Fin m)) :
    (candUtil p z X : ℝ) = ∑ w ∈ X, if p z < p w then (1 : ℝ) else 0 := by
  rw [candUtil_eq_filter, Finset.sum_boole]

lemma fb_aux_three (p : Ranking m) (x y1 y2 : Fin m) (h1 : x ≠ y1) (h2 : x ≠ y2)
    (h12 : y1 ≠ y2) :
    (candUtil p x {x, y1, y2} : ℝ) - (candUtil p y1 {x, y1, y2} : ℝ) / 2 ≤
      if p x < p y1 then 2 else 0 := by
  have d1 : (p x : ℕ) ≠ p y1 := fun h => h1 (p.injective (Fin.ext h))
  have d2 : (p x : ℕ) ≠ p y2 := fun h => h2 (p.injective (Fin.ext h))
  have d3 : (p y1 : ℕ) ≠ p y2 := fun h => h12 (p.injective (Fin.ext h))
  rw [fb_aux_cu, fb_aux_cu, sum_insert (by simp [h1, h2]), sum_insert (by simp [h12]),
    sum_singleton, sum_insert (by simp [h1, h2]), sum_insert (by simp [h12]), sum_singleton]
  simp only [lt_irrefl, if_false]
  split_ifs <;> simp only [Fin.lt_def, not_lt] at * <;>
    first | (exfalso; omega) | norm_num

lemma fb_aux_U_le (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (hx : x ∈ X) :
    borda b x X ≤ ((X.card : ℝ) - 1) *
      ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ X.erase x, p.Prefers x y), b p := by
  unfold borda
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ
    (fun p : Ranking m => ∃ y ∈ X.erase x, p.Prefers x y)]
  have h2 : ∑ p ∈ univ.filter (fun p : Ranking m => ¬ ∃ y ∈ X.erase x, p.Prefers x y),
      b p * (candUtil p x X : ℝ) = 0 := by
    apply sum_eq_zero; intro p hp
    rw [mem_filter] at hp
    have : candUtil p x X = 0 := by
      unfold candUtil; rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hpy; exact hp.2 ⟨y, hy, hpy⟩
    simp [this]
  rw [h2, add_zero]
  apply sum_le_sum; intro p _
  have hc : (candUtil p x X : ℝ) ≤ (X.card : ℝ) - 1 := by
    have h1 : 1 ≤ X.card := card_pos.2 ⟨x, hx⟩
    have : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
    rw [← this]; exact_mod_cast candUtil_le p x X hx
  nlinarith [hb p]

/-- Hall condition for rounds with `n ≥ 3` remaining candidates below `x`. -/
lemma fb_aux_hall_big (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (hx : x ∈ X) (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (n : ℕ) (hn : 3 ≤ n)
    (hcard : X.card = n + 1) (hB : ∑ p, b p = (n : ℝ) * ((n : ℝ) + 1) / 2)
    (Z : Finset (Fin m)) (hZ : Z ⊆ X.erase x) :
    (Z.card : ℝ) ≤ ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p := by
  by_contra hlt
  rw [not_le] at hlt
  have hZX : Z ⊆ X := hZ.trans (erase_subset _ _)
  have hzn : Z.card ≤ n := by
    have := card_le_card hZ; rw [card_erase_of_mem hx, hcard] at this; omega
  have hz0 : 0 < Z.card := by
    rcases Nat.eq_zero_or_pos Z.card with h | h
    · exfalso; rw [h] at hlt
      exact absurd hlt (not_lt.2 (by simpa using sum_nonneg (fun p _ => hb p)))
    · exact h
  have e : ∑ y ∈ Z, (borda b x X - borda b y X) =
      ∑ p, b p * ((Z.card : ℝ) * candUtil p x X - ∑ y ∈ Z, (candUtil p y X : ℝ)) := by
    unfold borda
    simp_rw [← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hD0 : 0 ≤ ∑ p, b p * ((Z.card : ℝ) * candUtil p x X - ∑ y ∈ Z, (candUtil p y X : ℝ)) := by
    rw [← e]; exact sum_nonneg (fun y hy => sub_nonneg.2 (hmax y (hZX hy)))
  rw [← sum_filter_add_sum_filter_not univ (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y)] at hD0
  have hA : ∀ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y),
      b p * ((Z.card : ℝ) * candUtil p x X - ∑ y ∈ Z, (candUtil p y X : ℝ)) ≤
        b p * ((Z.card : ℝ) * n - (Z.card : ℝ) * ((Z.card : ℝ) - 1) / 2) := by
    intro p _
    apply mul_le_mul_of_nonneg_left _ (hb p)
    have h1 := sum_candUtil_subset_ge p X Z hZX
    have h2 : (candUtil p x X : ℝ) ≤ n := by
      have := candUtil_le p x X hx; rw [hcard] at this; exact_mod_cast (by omega : candUtil p x X ≤ n)
    have : (Z.card : ℝ) * candUtil p x X ≤ (Z.card : ℝ) * n :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    linarith
  have hC : ∀ p ∈ univ.filter (fun p : Ranking m => ¬ ∃ y ∈ Z, p.Prefers x y),
      b p * ((Z.card : ℝ) * candUtil p x X - ∑ y ∈ Z, (candUtil p y X : ℝ)) ≤
        b p * (-((Z.card : ℝ) * ((Z.card : ℝ) + 1) / 2)) := by
    intro p hp
    rw [mem_filter] at hp
    apply mul_le_mul_of_nonneg_left _ (hb p)
    have habove : ∀ y ∈ Z, p y < p x := by
      intro y hy
      have hyx : y ≠ x := (mem_erase.1 (hZ hy)).1
      have hn1 : ¬ p x < p y := fun h => hp.2 ⟨y, hy, h⟩
      have : p y ≠ p x := fun e => hyx (p.injective e)
      exact lt_of_le_of_ne (not_lt.1 hn1) this
    have := sum_candUtil_above_ge p X Z hZX x hx habove
    linarith
  have s1 := sum_le_sum hA
  have s2 := sum_le_sum hC
  rw [← sum_mul] at s1 s2
  have hBsplit := sum_filter_add_sum_filter_not univ
    (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y) b
  rw [hB] at hBsplit
  set β := ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p
  set β' := ∑ p ∈ univ.filter (fun p : Ranking m => ¬ ∃ y ∈ Z, p.Prefers x y), b p
  have hz1 : (1 : ℝ) ≤ Z.card := by exact_mod_cast hz0
  have hzn' : (Z.card : ℝ) ≤ n := by exact_mod_cast hzn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have k1 : β * ((Z.card : ℝ) * ((n : ℝ) + 1)) < (Z.card : ℝ) * ((Z.card : ℝ) * ((n : ℝ) + 1)) :=
    mul_lt_mul_of_pos_right hlt (by positivity)
  have k2 : 0 ≤ ((Z.card : ℝ) * ((n : ℝ) + 1)) * (((n : ℝ) - 3) * Z.card + ((n : ℝ) - Z.card)) :=
    mul_nonneg (by positivity) (by nlinarith)
  have hβ' : β' = (n : ℝ) * ((n : ℝ) + 1) / 2 - β := by linarith
  have h0 := hD0.trans (add_le_add s1 s2)
  rw [hβ'] at h0
  linarith

/-- Hall condition for the round with three remaining candidates (`n = 2`): flow value `≥ 3/2`. -/
lemma fb_aux_hall_two (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (hx : x ∈ X) (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (hcard : X.card = 3)
    (hB : ∑ p, b p = 3) (Z : Finset (Fin m)) (hZ : Z ⊆ X.erase x) :
    (3 / 2 : ℝ) ≤ (((X.erase x).card : ℝ) - Z.card) +
      ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p := by
  have hY : (X.erase x).card = 2 := by rw [card_erase_of_mem hx, hcard]
  have hU : 3 ≤ borda b x X := by
    have := borda_max_ge b X x hmax ⟨x, hx⟩
    rw [hB, hcard] at this; norm_num at this; linarith
  have hzle : Z.card ≤ 2 := hY ▸ card_le_card hZ
  have hnn : 0 ≤ ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p :=
    sum_nonneg (fun p _ => hb p)
  rw [hY]
  interval_cases hz : Z.card
  · push_cast; linarith
  · obtain ⟨y1, rfl⟩ := card_eq_one.1 hz
    have hy1 : y1 ∈ X.erase x := hZ (mem_singleton_self _)
    have hY1 : ((X.erase x).erase y1).card = 1 := by rw [card_erase_of_mem hy1, hY]
    obtain ⟨y2, hy2⟩ := card_eq_one.1 hY1
    have hy2m : y2 ∈ (X.erase x).erase y1 := by rw [hy2]; exact mem_singleton_self _
    have h12 : y2 ≠ y1 := (mem_erase.1 hy2m).1
    have h2x : y2 ≠ x := (mem_erase.1 (mem_erase.1 hy2m).2).1
    have h1x : y1 ≠ x := (mem_erase.1 hy1).1
    have hXe : X = {x, y1, y2} := by
      rw [← insert_erase hx, ← insert_erase hy1, hy2]
    have hy1X : y1 ∈ X := (mem_erase.1 hy1).2
    have hmax1 := hmax y1 hy1X
    have key : borda b x X - borda b y1 X / 2 ≤
        2 * ∑ p ∈ univ.filter (fun p : Ranking m => p.Prefers x y1), b p := by
      unfold borda
      rw [sum_div, ← sum_sub_distrib, mul_sum, sum_filter]
      apply sum_le_sum; intro p _
      have := fb_aux_three p x y1 y2 h1x.symm h2x.symm h12.symm
      rw [← hXe] at this
      have hb' := hb p
      by_cases hp : p.Prefers x y1
      · rw [if_pos (show p x < p y1 from hp)] at this; rw [if_pos hp]; nlinarith
      · rw [if_neg (show ¬ p x < p y1 from hp)] at this; rw [if_neg hp]; nlinarith
    have hN : univ.filter (fun p : Ranking m => ∃ y ∈ ({y1} : Finset (Fin m)), p.Prefers x y) =
        univ.filter (fun p : Ranking m => p.Prefers x y1) := by
      ext p; simp
    rw [hN]; push_cast; linarith
  · have hZe : Z = X.erase x := eq_of_subset_of_card_le hZ (by rw [hY, hz])
    have := fb_aux_U_le b hb x X hx
    rw [hcard, ← hZe] at this
    push_cast at this ⊢; linarith

/-- Last round with two candidates: the flow value is at least `min(1, B/2)`. -/
lemma fb_aux_n1 (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (hx : x ∈ X) (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (hcard : X.card = 2)
    (f : FBVertex m → FBVertex m → ℝ) (hf : (fbNetwork b x X).IsMaxFlow f) :
    min 1 ((∑ p, b p) / 2) ≤ ∑ p, f .source (.rank p) := by
  have hY : (X.erase x).card = 1 := by rw [card_erase_of_mem hx, hcard]
  set β := ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ X.erase x, p.Prefers x y), b p with hβ
  have hβ' : (∑ p, b p) / 2 ≤ β := by
    have h1 := borda_max_ge b X x hmax ⟨x, hx⟩
    have h2 := fb_aux_U_le b hb x X hx
    rw [hcard] at h1 h2; norm_num at h1
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul] at h2; linarith
  refine le_trans (min_le_min_left 1 hβ') (fb_aux_hall b hb x X f hf _ ?_)
  intro Z hZ
  have hnn : 0 ≤ ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y), b p :=
    sum_nonneg (fun p _ => hb p)
  have hzle : Z.card ≤ 1 := hY ▸ card_le_card hZ
  rw [hY]
  interval_cases hz : Z.card
  · push_cast; linarith [min_le_left 1 β]
  · have hZe : Z = X.erase x := eq_of_subset_of_card_le hZ (by rw [hY, hz])
    rw [hZe]; push_cast; linarith [min_le_right 1 β]

lemma fb_aux_step (R : Ranking m → ℝ) (flows : ℕ → FBVertex m → FBVertex m → ℝ) (k : ℕ) :
    ∑ p, fbBudget R flows (k + 1) p =
      ∑ p, fbBudget R flows k p - ∑ p, flows k .source (.rank p) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have := fb_aux_pay R flows k p
  linarith

theorem fb_nonneg (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    ∀ k ≤ m, ∀ p, 0 ≤ fbBudget R flows k p := by
  intro k hk p
  cases k with
  | zero =>
    show 0 ≤ R p * (m.choose 2 : ℝ)
    exact mul_nonneg (hR.1 p).1 (Nat.cast_nonneg _)
  | succ k =>
    have h : k < m := by omega
    have h1 := ((fb_flow_props _ _ _ _ (hrun k h).2.1).1 p).2
    have := fb_aux_pay R flows k p
    linarith

theorem fb_mono (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    ∀ k < m, ∀ p, fbBudget R flows (k + 1) p ≤ fbBudget R flows k p := by
  intro k h p
  have h1 := ((fb_flow_props _ _ _ _ (hrun k h).2.1).1 p).1
  have := fb_aux_pay R flows k p
  linarith

theorem fb_round_le (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    ∀ k < m, ∑ p, (fbBudget R flows k p - fbBudget R flows (k + 1) p) ≤ (m : ℝ) - (k + 1) := by
  intro k h
  rw [← fb_aux_cardY o k h]
  calc ∑ p, (fbBudget R flows k p - fbBudget R flows (k + 1) p)
      = ∑ p, flows k .source (.rank p) := sum_congr rfl (fun p _ => fb_aux_pay R flows k p)
    _ ≤ _ := fb_aux_val_le _ _ _ _ (hrun k h).2.1

/-- Exact total budget while at least three candidates remain (`k + 3 ≤ m`, `n = m-1-k ≥ 2`). -/
theorem fb_total (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    ∀ k, k + 3 ≤ m → ∑ p, fbBudget R flows k p =
      ((m - 1 - k : ℕ) : ℝ) * (((m - 1 - k : ℕ) : ℝ) + 1) / 2 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hC : ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ m
    show ∑ p, R p * (m.choose 2 : ℝ) = _
    rw [← sum_mul, hR.2, one_mul, hC, fb_aux_n 0 (by omega)]
    push_cast; ring
  | succ k ih =>
    intro hk
    have h : k < m := by omega
    have IH := ih (by omega)
    have hb := fb_nonneg R hR o flows hrun k h.le
    have hval_le := fb_aux_val_le _ _ _ _ (hrun k h).2.1
    rw [fb_aux_cardY o k h] at hval_le
    have hval_ge : (m : ℝ) - (k + 1) ≤ ∑ p, flows k .source (.rank p) := by
      apply fb_aux_hall _ hb _ _ _ (hrun k h).2
      intro Z hZ
      have := fb_aux_hall_big _ hb _ _ (symm_mem_laterCands o k h) (hrun k h).1 (m - 1 - k)
        (by omega) (by rw [card_laterCands]; omega) IH Z hZ
      rw [fb_aux_cardY o k h]
      linarith
    rw [fb_aux_step, IH, le_antisymm hval_le hval_ge, fb_aux_n k h, fb_aux_n (k + 1) (by omega)]
    push_cast; ring

theorem fb_rem (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    ∑ p, fbBudget R flows m p ≤ 3 / 4 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hC : (m.choose 2 : ℝ) = 0 := by norm_cast; exact Nat.choose_eq_zero_of_lt hm
    have hb0 : ∀ p, fbBudget R flows 0 p = 0 := fun p => by
      show R p * _ = 0; rw [hC, mul_zero]
    interval_cases m
    · simp [hb0]; norm_num
    · have := fb_mono R hR o flows hrun 0 (by norm_num)
      calc ∑ p, fbBudget R flows 1 p ≤ ∑ p, fbBudget R flows 0 p := sum_le_sum fun p _ => this p
        _ = 0 := by simp [hb0]
        _ ≤ 3 / 4 := by norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hBj : ∑ p, fbBudget R flows j p ≤ 3 / 2 := by
      cases j with
      | zero =>
        show ∑ p, R p * _ ≤ _
        rw [← sum_mul, hR.2]; norm_num [Nat.choose]
      | succ i =>
        have hi : i < i + 1 + 2 := by omega
        have Bi := fb_total R hR o flows hrun i (by omega)
        rw [show i + 1 + 2 - 1 - i = 2 by omega] at Bi
        norm_num at Bi
        have hv : (3 / 2 : ℝ) ≤ ∑ p, flows i .source (.rank p) := by
          apply fb_aux_hall _ (fb_nonneg R hR o flows hrun i hi.le) _ _ _ (hrun i hi).2
          intro Z hZ
          exact fb_aux_hall_two _ (fb_nonneg R hR o flows hrun i hi.le) _ _
            (symm_mem_laterCands o i hi) (hrun i hi).1 (by rw [card_laterCands]; omega) Bi Z hZ
        rw [fb_aux_step]; linarith
    have hj : j < j + 2 := by omega
    have hv1 := fb_aux_n1 _ (fb_nonneg R hR o flows hrun j hj.le) _ _ (symm_mem_laterCands o j hj)
      (hrun j hj).1 (by rw [card_laterCands]; omega) _ (hrun j hj).2
    have hB0 : 0 ≤ ∑ p, fbBudget R flows j p :=
      sum_nonneg fun p _ => fb_nonneg R hR o flows hrun j hj.le p
    have hBj1 : ∑ p, fbBudget R flows (j + 1) p ≤ 3 / 4 := by
      rw [fb_aux_step]
      rcases le_total 1 ((∑ p, fbBudget R flows j p) / 2) with hc | hc
      · rw [min_eq_left hc] at hv1; linarith
      · rw [min_eq_right hc] at hv1; linarith
    have hj1 : j + 1 < j + 2 := by omega
    have hlast : ∀ p, flows (j + 1) .source (.rank p) = 0 := by
      intro p
      have hle := fb_aux_val_le _ _ _ _ (hrun (j + 1) hj1).2.1
      rw [fb_aux_cardY o (j + 1) hj1] at hle
      have hnn := fun q => ((fb_flow_props _ _ _ _ (hrun (j + 1) hj1).2.1).1 q).1
      have := single_le_sum (f := fun q => flows (j + 1) .source (.rank q)) (fun q _ => hnn q)
        (mem_univ p)
      push_cast at hle
      linarith [hnn p]
    rw [fb_aux_step R flows (j + 1)]
    simp only [hlast, sum_const_zero, sub_zero]
    exact hBj1

theorem fb_pay_le_bu (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows)
    (k : ℕ) (h : k < m) (p : Ranking m) :
    fbBudget R flows k p - fbBudget R flows (k + 1) p ≤
      fbBudget R flows k p * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := fb_flow_props _ _ _ _ (hrun k h).2.1
  rw [fb_aux_pay]
  set x := o.symm ⟨k, h⟩ with hx
  set X := laterCands o k with hX
  have hle1 : ∀ y, flows k (.rank p) (.cand y) ≤ 1 := by
    intro y
    calc flows k (.rank p) (.cand y) ≤ ∑ q, flows k (.rank q) (.cand y) :=
          single_le_sum (f := fun q => flows k (.rank q) (.cand y)) (fun q _ => h3 q y) (mem_univ p)
      _ = _ := h5 y
      _ ≤ 1 := (h6 y).2
  have hu : flows k .source (.rank p) ≤ (candUtil p x X : ℝ) := by
    rw [h2 p]
    unfold candUtil
    rw [← sum_subset (subset_univ ((X.erase x).filter (fun y => p.Prefers x y)))]
    · calc ∑ y ∈ (X.erase x).filter (fun y => p.Prefers x y), flows k (.rank p) (.cand y)
          ≤ ∑ y ∈ (X.erase x).filter (fun y => p.Prefers x y), (1 : ℝ) := sum_le_sum (fun y _ => hle1 y)
        _ = _ := by simp
    · intro y _ hy
      apply h4
      rintro ⟨hyX, hyx, hp⟩
      exact hy (mem_filter.2 ⟨mem_erase.2 ⟨hyx, hyX⟩, hp⟩)
  have hb := (h1 p).2
  have hb0 := (h1 p).1
  rcases Nat.eq_zero_or_pos (candUtil p x X) with h0 | h0
  · rw [h0] at hu ⊢; simp only [Nat.cast_zero, mul_zero] at hu ⊢; exact hu
  · have : (1 : ℝ) ≤ candUtil p x X := by exact_mod_cast h0
    nlinarith

lemma fb_aux_flowx {R : Ranking m → ℝ} {o : Ranking m} {flows : ℕ → FBVertex m → FBVertex m → ℝ}
    (hrun : IsFBRun R o flows) (x : Fin m) :
    (fbNetwork (fbBudget R flows (o x)) x (laterCands o (o x))).IsMaxFlow (flows (o x)) := by
  have := (hrun (o x) (o x).isLt).2
  simpa only [Fin.eta, Equiv.symm_apply_apply] using this

lemma fb_aux_row {R : Ranking m → ℝ} {o : Ranking m} {flows : ℕ → FBVertex m → FBVertex m → ℝ}
    (hrun : IsFBRun R o flows) (p : Ranking m) :
    ∑ xy ∈ pairSet o, flows (o xy.1) (.rank p) (.cand xy.2) =
      fbBudget R flows 0 p - fbBudget R flows m p := by
  unfold pairSet
  rw [sum_filter, ← univ_product_univ, sum_product]
  have hx : ∀ x, ∑ y, (if o.Prefers x y then flows (o x) (.rank p) (.cand y) else 0) =
      flows (o x) .source (.rank p) := by
    intro x
    obtain ⟨-, h2, -, h4, -⟩ := fb_flow_props _ _ _ _ (fb_aux_flowx hrun x).1
    rw [h2 p]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · rfl
    · symm; apply h4; rintro ⟨hyX, hyx, -⟩
      apply hxy
      rw [mem_laterCands] at hyX
      have : o x ≠ o y := fun e => hyx (o.injective e).symm
      exact lt_of_le_of_ne (by exact_mod_cast hyX) this
  rw [sum_congr rfl (fun x _ => hx x)]
  have h3 : ∀ x : Fin m, flows (o x) .source (.rank p) =
      fbBudget R flows (o x) p - fbBudget R flows ((o x : ℕ) + 1) p :=
    fun x => (fb_aux_pay R flows _ p).symm
  rw [sum_congr rfl (fun x _ => h3 x)]
  rw [Equiv.sum_comp o (fun i : Fin m => fbBudget R flows (i : ℕ) p - fbBudget R flows ((i : ℕ) + 1) p)]
  rw [Fin.sum_univ_eq_sum_range (fun k => fbBudget R flows k p - fbBudget R flows (k + 1) p) m]
  exact sum_range_sub' _ m

theorem fb_pair_priceable (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    PairPriceable R o := by
  refine ⟨fun p xy => flows (o xy.1) (.rank p) (.cand xy.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro p xy _
    obtain ⟨-, -, h3, -, h5, h6, -⟩ := fb_flow_props _ _ _ _ (fb_aux_flowx hrun xy.1).1
    refine ⟨h3 p xy.2, ?_⟩
    calc flows (o xy.1) (.rank p) (.cand xy.2) ≤ ∑ q, flows (o xy.1) (.rank q) (.cand xy.2) :=
          single_le_sum (f := fun q => flows (o xy.1) (.rank q) (.cand xy.2))
            (fun q _ => h3 q xy.2) (mem_univ p)
      _ = _ := h5 xy.2
      _ ≤ 1 := (h6 xy.2).2
  · intro p xy hxy
    obtain ⟨-, -, h3, h4, h5, h6, -⟩ := fb_flow_props _ _ _ _ (fb_aux_flowx hrun xy.1).1
    have hne : xy.1 ≠ xy.2 := by
      intro e
      unfold pairSet at hxy
      rw [mem_filter] at hxy
      have h := hxy.2
      unfold Ranking.Prefers at h
      rw [e] at h
      exact lt_irrefl _ h
    by_cases hp : p.Prefers xy.1 xy.2
    · have hc : candUtil p xy.1 {xy.1, xy.2} = 1 := by
        unfold candUtil
        rw [erase_insert (by simpa using hne), filter_singleton, if_pos hp, card_singleton]
      rw [hc]
      calc flows (o xy.1) (.rank p) (.cand xy.2) ≤ ∑ q, flows (o xy.1) (.rank q) (.cand xy.2) :=
            single_le_sum (f := fun q => flows (o xy.1) (.rank q) (.cand xy.2))
              (fun q _ => h3 q xy.2) (mem_univ p)
        _ = _ := h5 xy.2
        _ ≤ 1 := (h6 xy.2).2
        _ = ((1 : ℕ) : ℝ) := by norm_num
    · show flows (o xy.1) (.rank p) (.cand xy.2) ≤ _
      rw [h4 p xy.2 (fun h => hp h.2.2)]; exact Nat.cast_nonneg _
  · intro p
    rw [fb_aux_row hrun p]
    have := fb_nonneg R hR o flows hrun m le_rfl p
    have h0 : fbBudget R flows 0 p = R p * (m.choose 2 : ℝ) := rfl
    rw [h0]; linarith
  · intro xy _
    obtain ⟨-, -, -, -, h5, h6, -⟩ := fb_flow_props _ _ _ _ (fb_aux_flowx hrun xy.1).1
    rw [h5]; exact (h6 _).2
  · rw [sum_congr rfl (fun p _ => fb_aux_row hrun p), sum_sub_distrib]
    have h0 : ∑ p, fbBudget R flows 0 p = m.choose 2 := by
      show ∑ p, R p * _ = _; rw [← sum_mul, hR.2, one_mul]
    rw [h0]
    have := fb_rem R hR o flows hrun
    linarith

end PropRankAgg.PRA

-- ===== Solutions/PRA/FBStar.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

variable {m : ℕ}

/-- Hall-type inequality of Thm 5.6, Step 1: for `Z ⊆ X \ {x}`, the rankings that put `x` above
some candidate of `Z` carry Borda weight `∑ b u(·,x)` at least `|Z| n(n+1)/4`. -/
theorem star_aux_key (b : Ranking m → ℝ) (hb : ∀ p, 0 ≤ b p) (x : Fin m) (X : Finset (Fin m))
    (hx : x ∈ X) (nn : ℕ) (hcard : X.card = nn + 1)
    (hB : ∑ p, b p = (nn : ℝ) * ((nn : ℝ) + 1) / 2)
    (hmax : ∀ y ∈ X, borda b y X ≤ borda b x X) (Z : Finset (Fin m)) (hZ : Z ⊆ X.erase x) :
    (Z.card : ℝ) * ((nn : ℝ) * ((nn : ℝ) + 1) / 4) ≤
      ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z, p.Prefers x y),
        b p * (candUtil p x X : ℝ) := by
  classical
  set P : Ranking m → Prop := fun p => ∃ y ∈ Z, p.Prefers x y with hPdef
  set B : ℝ := (nn : ℝ) * ((nn : ℝ) + 1) / 2 with hBdef
  have hzle : Z.card ≤ nn := by
    have := card_le_card hZ
    rw [card_erase_of_mem hx, hcard] at this; omega
  have hzr : (Z.card : ℝ) ≤ nn := by exact_mod_cast hzle
  have hz0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  set z : ℝ := (Z.card : ℝ) with hzdef
  set SN := ∑ p ∈ univ.filter P, b p * (candUtil p x X : ℝ) with hSN
  set SO := ∑ p ∈ univ.filter (fun p => ¬ P p), b p * (candUtil p x X : ℝ) with hSO
  set φ := ∑ p ∈ univ.filter P, b p with hφ
  set ψ := ∑ p ∈ univ.filter (fun p => ¬ P p), b p with hψ
  have hU : borda b x X = SN + SO := by
    unfold borda
    rw [hSN, hSO, sum_filter_add_sum_filter_not]
  have hφψ : φ + ψ = B := by
    rw [hφ, hψ, sum_filter_add_sum_filter_not, hB]
  have hSN0 : 0 ≤ SN := sum_nonneg fun p _ => mul_nonneg (hb p) (Nat.cast_nonneg _)
  have hψ0 : 0 ≤ ψ := sum_nonneg fun p _ => hb p
  have hφ0 : 0 ≤ φ := sum_nonneg fun p _ => hb p
  -- rankings outside `N(Z)` put every `y ∈ Z` above `x`
  have habove : ∀ p, ¬ P p → ∀ y ∈ Z, p y < p x := by
    intro p hp y hy
    have hyx : y ≠ x := (mem_erase.1 (hZ hy)).1
    have h1 : ¬ p x < p y := fun h' => hp ⟨y, hy, h'⟩
    have h2 : p y ≠ p x := fun e => hyx (p.injective e)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact h3
    · exact absurd h3 h1
  have hZX : Z ⊆ X := hZ.trans (erase_subset _ _)
  -- average bound
  have havg : B * nn / 2 ≤ borda b x X := by
    have := borda_max_ge b X x hmax ⟨x, hx⟩
    rw [hcard, hB] at this
    push_cast at this
    calc B * nn / 2 = B * ((nn : ℝ) + 1 - 1) / 2 := by ring
      _ ≤ _ := this
  -- Case-1 bound on SO
  have hSO_le : SO ≤ ψ * (nn - z) := by
    rw [hSO, hψ, sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' : ¬ P p := (mem_filter.1 hp).2
    have := candUtil_le_of_above p X Z x hx hZ (habove p hp')
    rw [hcard] at this
    have hu : (candUtil p x X : ℝ) ≤ nn - z := by
      have : candUtil p x X + Z.card ≤ nn := by omega
      have : ((candUtil p x X + Z.card : ℕ) : ℝ) ≤ nn := by exact_mod_cast this
      push_cast at this; rw [hzdef]; linarith
    exact mul_le_mul_of_nonneg_left hu (hb p)
  -- Case-2 bound
  have hsumZ : ∑ y ∈ Z, borda b y X ≤ z * borda b x X := by
    have := sum_le_sum (fun y hy => hmax y (hZX hy))
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hexp : ∑ y ∈ Z, borda b y X = ∑ p, b p * ∑ y ∈ Z, (candUtil p y X : ℝ) := by
    unfold borda
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  have hlow : φ * (z * (z - 1) / 2) + (z * SO + ψ * (z * (z + 1) / 2)) ≤
      ∑ p, b p * ∑ y ∈ Z, (candUtil p y X : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ P]
    apply add_le_add
    · rw [hφ, sum_mul]
      refine sum_le_sum fun p _ => ?_
      exact mul_le_mul_of_nonneg_left (sum_candUtil_subset_ge p X Z hZX) (hb p)
    · rw [hSO, hψ, mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have hp' : ¬ P p := (mem_filter.1 hp).2
      have := sum_candUtil_above_ge p X Z hZX x hx (habove p hp')
      rw [← hzdef] at this
      nlinarith [hb p]
  have hq : (nn : ℝ) * ((nn : ℝ) + 1) / 4 = B / 2 := by rw [hBdef]; ring
  rw [hq]
  by_cases hcase : B / 2 ≤ φ
  · -- Case 1
    have hψle : ψ ≤ B / 2 := by linarith
    have hnz : (0 : ℝ) ≤ nn - z := by linarith
    have := mul_le_mul_of_nonneg_right hψle hnz
    nlinarith
  · -- Case 2
    push Not at hcase
    have hmain : z * SN ≥ z * (B * z / 2) := by
      have h1 := hsumZ
      rw [hexp, hU] at h1
      have hφe : φ = B - ψ := by linarith
      rw [hφe] at hlow
      have hint := mul_nonneg hz0 (show (0 : ℝ) ≤ ψ - B / 2 by linarith)
      nlinarith
    rcases eq_or_lt_of_le hz0 with hz | hz
    · rw [← hz]; simp [hSN0]
    · have := le_of_mul_le_mul_left hmain hz
      linarith

/-- Any flow in `G_x` has value at most `|X \ {x}|`. -/
theorem star_aux_value_le (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m)) (hx : x ∈ X)
    (g : FBVertex m → FBVertex m → ℝ) (hg : (fbNetwork b x X).IsFlow g) :
    (fbNetwork b x X).value g ≤ ((X.card - 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨_, hrow, _, _, hcol, hsink, hsink0, hval⟩ := fb_flow_props b x X g hg
  rw [hval]
  have h1 : ∑ p, g .source (.rank p) = ∑ y, g (.cand y) .sink := by
    simp_rw [hrow]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => hcol y
  rw [h1]
  calc ∑ y, g (.cand y) .sink ≤ ∑ y, (if y ∈ X.erase x then (1 : ℝ) else 0) := by
        refine sum_le_sum fun y _ => ?_
        split_ifs with hy
        · exact (hsink y).2
        · rw [hsink0 y (by rw [mem_erase] at hy; tauto)]
    _ = ((X.card - 1 : ℕ) : ℝ) := by
        rw [sum_ite_mem, univ_inter, sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one]

theorem fb_star_weight (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBStarRun R o flows)
    (k : ℕ) (h : k < m) (hk : 3 ≤ m - 1 - k) (p : Ranking m) :
    (fbBudget R flows k p - fbBudget R flows (k + 1) p) *
        (((m - 1 - k : ℕ) : ℝ) * (((m - 1 - k : ℕ) : ℝ) + 1)) ≤
      4 * fbBudget R flows k p * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) := by
  classical
  obtain ⟨hrun1, hstar⟩ := hrun
  have hb : ∀ p, 0 ≤ fbBudget R flows k p := fb_nonneg R hR o flows hrun1 k h.le
  have hB := fb_total R hR o flows hrun1 k (by omega)
  obtain ⟨hmax, hfmax⟩ := hrun1 k h
  have hpay : fbBudget R flows k p - fbBudget R flows (k + 1) p = flows k .source (.rank p) := by
    simp only [fbBudget]; ring
  rw [hpay]
  set nn := m - 1 - k with hnn
  set b := fbBudget R flows k with hbdef
  set x := o.symm ⟨k, h⟩ with hxdef
  set X := laterCands o k with hXdef
  set f := flows k with hfdef
  have hx : x ∈ X := symm_mem_laterCands o k h
  have hcard : X.card = nn + 1 := by rw [hXdef, card_laterCands]; omega
  have hnr3 : (3 : ℝ) ≤ nn := by exact_mod_cast hk
  set nr : ℝ := (nn : ℝ) with hnr
  set q : ℝ := nr * (nr + 1) / 4 with hq
  have hqpos : 0 < q := by rw [hq]; positivity
  set lam : ℝ := 4 / (nr * (nr + 1)) with hlam
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hlamq : lam * q = 1 := by rw [hlam, hq]; field_simp
  have hu_le : ∀ p, (candUtil p x X : ℝ) ≤ nr := by
    intro p
    have := candUtil_le p x X hx
    rw [hcard] at this
    have : candUtil p x X ≤ nn := by omega
    rw [hnr]; exact_mod_cast this
  have hlamu : ∀ p, lam * (candUtil p x X : ℝ) ≤ 1 := by
    intro p
    have h1 : lam * (candUtil p x X : ℝ) ≤ lam * nr :=
      mul_le_mul_of_nonneg_left (hu_le p) hlampos.le
    have h2 : lam * nr ≤ 1 := by
      rw [hlam, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
    linarith
  -- the modified network: supplies `b u`, sink capacities `q`
  let E : Ranking m → Fin m → Prop := fun p y => y ∈ X ∧ y ≠ x ∧ p.Prefers x y
  let s : Ranking m → ℝ := fun p => b p * (candUtil p x X : ℝ)
  let c : Fin m → ℝ := fun y => if y ∈ X ∧ y ≠ x then q else 0
  have hs : ∀ p, 0 ≤ s p := fun p => mul_nonneg (hb p) (Nat.cast_nonneg _)
  have hc : ∀ y, 0 ≤ c y := fun y => by
    simp only [c]; split_ifs <;> linarith
  have hcfilter : univ.filter (fun y : Fin m => y ∈ X ∧ y ≠ x) = X.erase x := by
    ext y; simp [and_comm]
  have hHall : ∀ Z : Finset (Fin m), nr * q ≤
      ∑ y ∈ Zᶜ, c y + ∑ p ∈ univ.filter (fun p => ∃ y ∈ Z, E p y), s p := by
    intro Z
    set Z' := Z.filter (fun y => y ∈ X ∧ y ≠ x) with hZ'
    have hZ'sub : Z' ⊆ X.erase x := by
      intro y hy; rw [hZ', mem_filter] at hy; exact mem_erase.2 ⟨hy.2.2, hy.2.1⟩
    have hcall : ∑ y, c y = nr * q := by
      simp only [c]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, hcfilter, card_erase_of_mem hx, hcard,
        nsmul_eq_mul]
      simp [hnr]
    have hcZ : ∑ y ∈ Z, c y = (Z'.card : ℝ) * q := by
      simp only [c]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hcompl := sum_compl_add_sum Z c
    have hN : univ.filter (fun p => ∃ y ∈ Z, E p y) =
        univ.filter (fun p : Ranking m => ∃ y ∈ Z', p.Prefers x y) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, E, hZ']
      constructor
      · rintro ⟨y, hy, h1, h2, h3⟩; exact ⟨y, ⟨hy, h1, h2⟩, h3⟩
      · rintro ⟨y, ⟨hy, h1, h2⟩, h3⟩; exact ⟨y, hy, h1, h2, h3⟩
    have key := star_aux_key b hb x X hx nn hcard hB hmax Z' hZ'sub
    rw [hN]
    have : ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z', p.Prefers x y), s p =
        ∑ p ∈ univ.filter (fun p : Ranking m => ∃ y ∈ Z', p.Prefers x y),
          b p * (candUtil p x X : ℝ) := rfl
    rw [this]
    have hkq : (Z'.card : ℝ) * ((nn : ℝ) * ((nn : ℝ) + 1) / 4) = (Z'.card : ℝ) * q := by
      rw [hq, hnr]
    linarith
  obtain ⟨a', ha'0, ha'E, hrow', hcol', htot'⟩ :=
    @bip_flow (Ranking m) (Fin m) _ _ _ _ E (fun _ _ => Classical.dec _) s c hs hc (nr * q)
      (fun Z => by convert hHall Z using 3; ext; simp only [mem_filter])
  obtain ⟨a, hadef⟩ : ∃ a : Ranking m → Fin m → ℝ, ∀ p y, a p y = lam * a' p y :=
    ⟨fun p y => lam * a' p y, fun _ _ => rfl⟩
  have ha0 : ∀ p y, 0 ≤ a p y := fun p y => by rw [hadef]; exact mul_nonneg hlampos.le (ha'0 p y)
  have haE : ∀ p y, ¬ (y ∈ X ∧ y ≠ x ∧ p.Prefers x y) → a p y = 0 := by
    intro p y hy; rw [hadef, ha'E p y hy, mul_zero]
  have hrowa : ∀ p, ∑ y, a p y = lam * ∑ y, a' p y := fun p => by
    simp_rw [hadef]; rw [mul_sum]
  have hrow : ∀ p, ∑ y, a p y ≤ b p := by
    intro p
    rw [hrowa]
    have h1 : lam * ∑ y, a' p y ≤ lam * s p := mul_le_mul_of_nonneg_left (hrow' p) hlampos.le
    have h2 : lam * s p = b p * (lam * (candUtil p x X : ℝ)) := by
      show lam * (b p * (candUtil p x X : ℝ)) = _; ring
    have h3 := mul_le_mul_of_nonneg_left (hlamu p) (hb p)
    linarith
  have hcol : ∀ y, ∑ p, a p y ≤ 1 := by
    intro y
    simp_rw [hadef]; rw [← mul_sum]
    have hcy : c y ≤ q := by
      show (if y ∈ X ∧ y ≠ x then q else 0) ≤ q
      split_ifs <;> linarith
    have h1 : lam * ∑ p, a' p y ≤ lam * c y := mul_le_mul_of_nonneg_left (hcol' y) hlampos.le
    have h2 : lam * c y ≤ lam * q := mul_le_mul_of_nonneg_left hcy hlampos.le
    linarith
  obtain ⟨g, hg, hgval, hgs⟩ := fb_flow_of_assignment b x X a ha0 haE hrow hcol
  have hgval' : nr ≤ (fbNetwork b x X).value g := by
    rw [hgval]
    have : ∑ p, ∑ y, a p y = lam * ∑ p, ∑ y, a' p y := by rw [mul_sum]; exact sum_congr rfl fun p _ => hrowa p
    rw [this]
    calc nr = lam * (nr * q) := by rw [← mul_assoc, mul_comm lam nr, mul_assoc, hlamq, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left htot' hlampos.le
  have hgmax : (fbNetwork b x X).IsMaxFlow g := by
    refine ⟨hg, fun g' hg' => ?_⟩
    have := star_aux_value_le b x X hx g' hg'
    rw [hcard] at this
    simp only [Nat.add_sub_cancel] at this
    linarith
  have hratio : fbMaxRatio b x X f ≤ fbMaxRatio b x X g := hstar k h g hgmax
  have hgs_le : ∀ p, g .source (.rank p) ≤ lam * (b p * (candUtil p x X : ℝ)) := by
    intro p
    rw [hgs p, hrowa]
    exact mul_le_mul_of_nonneg_left (hrow' p) hlampos.le
  have hgr : fbMaxRatio b x X g ≤ lam := by
    unfold fbMaxRatio
    refine Finset.sup'_le _ _ fun p _ => ?_
    by_cases hbu : b p * (candUtil p x X : ℝ) = 0
    · rw [hbu, div_zero]; exact hlampos.le
    · have hpos : 0 < b p * (candUtil p x X : ℝ) :=
        lt_of_le_of_ne (mul_nonneg (hb p) (Nat.cast_nonneg _)) (Ne.symm hbu)
      rw [div_le_iff₀ hpos]
      exact hgs_le p
  have hfr : f .source (.rank p) / (b p * (candUtil p x X : ℝ)) ≤ lam := by
    have h1 : f .source (.rank p) / (b p * (candUtil p x X : ℝ)) ≤ fbMaxRatio b x X f := by
      unfold fbMaxRatio
      exact Finset.le_sup' (fun p : Ranking m => f .source (.rank p) /
        (b p * (candUtil p x X : ℝ))) (mem_univ p)
    linarith
  obtain ⟨hfcap, hfrow, hfnn, hfE, _, _, _, _⟩ := fb_flow_props b x X f hfmax.1
  by_cases hbu : b p * (candUtil p x X : ℝ) = 0
  · have hf0 : f .source (.rank p) = 0 := by
      rcases mul_eq_zero.1 hbu with hb0 | hu0
      · have := hfcap p; rw [hb0] at this; linarith [this.1, this.2]
      · rw [hfrow p]
        refine sum_eq_zero fun y _ => hfE p y ?_
        rintro ⟨hyX, hyx, hpr⟩
        have hu0' : candUtil p x X = 0 := by exact_mod_cast hu0
        unfold candUtil at hu0'
        rw [card_eq_zero] at hu0'
        have : y ∈ (X.erase x).filter (fun y => p.Prefers x y) :=
          mem_filter.2 ⟨mem_erase.2 ⟨hyx, hyX⟩, hpr⟩
        rw [hu0'] at this
        exact absurd this (Finset.notMem_empty _)
    rw [hf0, zero_mul]
    have : 4 * b p * (candUtil p x X : ℝ) = 4 * (b p * (candUtil p x X : ℝ)) := by ring
    rw [this, hbu, mul_zero]
  · have hpos : 0 < b p * (candUtil p x X : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (hb p) (Nat.cast_nonneg _)) (Ne.symm hbu)
    have hf : f .source (.rank p) ≤ lam * (b p * (candUtil p x X : ℝ)) := by
      rw [div_le_iff₀ hpos] at hfr; linarith
    have hnn0 : 0 < nr * (nr + 1) := by positivity
    have hlamn : lam * (nr * (nr + 1)) = 4 := by rw [hlam]; field_simp
    calc f .source (.rank p) * (nr * (nr + 1))
        ≤ lam * (b p * (candUtil p x X : ℝ)) * (nr * (nr + 1)) :=
          mul_le_mul_of_nonneg_right hf hnn0.le
      _ = (lam * (nr * (nr + 1))) * (b p * (candUtil p x X : ℝ)) := by ring
      _ = 4 * b p * (candUtil p x X : ℝ) := by rw [hlamn]; ring

end PropRankAgg.PRA

-- ===== Solutions/PRA/AvgUtil.lean =====

open ManipPotential Finset

namespace PropRankAgg.PRA

lemma avg_aux_sum_succ (m : ℕ) : ∑ k ∈ range m, ((k : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma avg_aux_sum_bound (m : ℕ) : ∑ k ∈ range m, ((m : ℝ) - (k + 1)) = (m : ℝ) * (m - 1) / 2 := by
  rw [sum_sub_distrib, avg_aux_sum_succ]; simp; ring

/-- Weighted payment inequality: payments `g k ∈ [0, m-(k+1)]` in rounds `k < m`, weighted by
`W (m-1-k)`, dominate `G (G + 3/4)` with `G = ∑ g`. -/
theorem weighted_payment_ineq (W : ℕ → ℝ) (hW3 : ∀ n : ℕ, 3 ≤ n → (n : ℝ) * (n + 1) ≤ W n)
    (hW12 : ∀ a1 a2 : ℝ, 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 2 →
      (a1 + a2) * (a1 + a2 + 3 / 4) ≤ a1 * W 1 + a2 * W 2)
    (m : ℕ) (g : ℕ → ℝ) (hg : ∀ k < m, 0 ≤ g k ∧ g k ≤ (m : ℝ) - (k + 1)) :
    (∑ k ∈ range m, g k) * ((∑ k ∈ range m, g k) + 3 / 4) ≤
      ∑ k ∈ range m, g k * W (m - 1 - k) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    by_cases hm : m + 1 ≤ 3
    · have hg0 := hg 0 (by omega)
      have hm2 : m ≤ 2 := by omega
      interval_cases m
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have : g 0 = 0 := by push_cast at hg0; linarith [hg0.1, hg0.2]
        simp [this]
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have hg1 := hg 1 (by omega)
        push_cast at hg0 hg1
        have : g 1 = 0 := by linarith [hg1.1, hg1.2]
        have := hW12 (g 0) 0 hg0.1 (by linarith [hg0.2]) le_rfl (by norm_num)
        simp only [show (2 - 1 - 0 : ℕ) = 1 by rfl, show (2 - 1 - 1 : ℕ) = 0 by rfl]
        rw [‹g 1 = 0›]; simp only [add_zero, zero_mul] at this ⊢; linarith
      · simp only [sum_range_succ, sum_range_zero, zero_add]
        have hg1 := hg 1 (by omega)
        have hg2 := hg 2 (by omega)
        push_cast at hg0 hg1 hg2
        have h2 : g 2 = 0 := by linarith [hg2.1, hg2.2]
        have := hW12 (g 1) (g 0) hg1.1 (by linarith [hg1.2]) hg0.1 (by linarith [hg0.2])
        simp only [show (3 - 1 - 0 : ℕ) = 2 by rfl, show (3 - 1 - 1 : ℕ) = 1 by rfl,
          show (3 - 1 - 2 : ℕ) = 0 by rfl]
        rw [h2]; nlinarith
    · push Not at hm
      have hg' : ∀ k < m, 0 ≤ g (k + 1) ∧ g (k + 1) ≤ (m : ℝ) - (k + 1) := by
        intro k hk
        have := hg (k + 1) (by omega)
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      have IH := ih (fun k => g (k + 1)) hg'
      rw [sum_range_succ', sum_range_succ']
      have hre : ∑ k ∈ range m, g (k + 1) * W (m + 1 - 1 - (k + 1)) =
          ∑ k ∈ range m, g (k + 1) * W (m - 1 - k) := by
        refine sum_congr rfl fun k hk => ?_
        congr 2; omega
      rw [hre]
      simp only [show m + 1 - 1 - 0 = m by omega]
      set A := ∑ k ∈ range m, g (k + 1) with hA
      set S' := ∑ k ∈ range m, g (k + 1) * W (m - 1 - k)
      have hAle : A ≤ (m : ℝ) * (m - 1) / 2 := by
        rw [← avg_aux_sum_bound]; exact sum_le_sum fun k hk => (hg' k (mem_range.1 hk)).2
      have ha := hg 0 (by omega)
      push_cast at ha
      have hWm := hW3 m (by omega)
      have hm1 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      have hkey : 2 * A + g 0 + 3 / 4 ≤ W m := by nlinarith [ha.2]
      nlinarith [ha.1]

/-- Abstract form of Theorems 4.6 / 5.6: any budget process with these properties guarantees
the average-utility bound to every subprofile. -/
theorem avg_util_of_payments {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (b : ℕ → Ranking m → ℝ) (W : ℕ → ℝ)
    (hW3 : ∀ n : ℕ, 3 ≤ n → (n : ℝ) * (n + 1) ≤ W n)
    (hW12 : ∀ a1 a2 : ℝ, 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 2 →
      (a1 + a2) * (a1 + a2 + 3 / 4) ≤ a1 * W 1 + a2 * W 2)
    (h0 : ∀ p, b 0 p = R p * (m.choose 2 : ℝ))
    (hnn : ∀ k ≤ m, ∀ p, 0 ≤ b k p)
    (hmono : ∀ k < m, ∀ p, b (k + 1) p ≤ b k p)
    (hround : ∀ k < m, ∑ p, (b k p - b (k + 1) p) ≤ (m : ℝ) - (k + 1))
    (hrem : ∑ p, b m p ≤ 3 / 4)
    (hW : ∀ k (h : k < m), ∀ p, (b k p - b (k + 1) p) * W (m - 1 - k) ≤
      4 * b k p * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ))
    (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by
  classical
  set C : ℝ := (m.choose 2 : ℝ) with hCdef
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  -- per-round utilities as a function on ℕ
  let U : ℕ → Ranking m → ℝ := fun k p =>
    if h : k < m then (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) else 0
  have hU0 : ∀ k p, 0 ≤ U k p := by
    intro k p; simp only [U]; split_ifs <;> positivity
  have hutil : ∀ p, (util p o : ℝ) = ∑ k ∈ range m, U k p := by
    intro p
    rw [util_eq_sum]; push_cast
    rw [← Equiv.sum_comp o.symm]
    simp only [Equiv.apply_symm_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun k => U k p) m]
    refine sum_congr rfl fun i _ => ?_
    simp only [U, dif_pos i.2, Fin.eta]
  -- theta
  let θ : Ranking m → ℝ := fun p => S p / R p
  have hθ : ∀ p, 0 ≤ θ p ∧ θ p ≤ 1 ∧ S p = θ p * R p := by
    intro p
    obtain ⟨hS0, hSR⟩ := hS p
    rcases (hR.1 p).1.eq_or_lt with h | h
    · have : S p = 0 := le_antisymm (h ▸ hSR) hS0
      simp [θ, ← h, this]
    · refine ⟨div_nonneg hS0 h.le, (div_le_one h).2 hSR, ?_⟩
      simp only [θ]; field_simp
  -- monotone budgets
  have hle0 : ∀ k ≤ m, ∀ p, b k p ≤ b 0 p := by
    intro k
    induction k with
    | zero => intro _ p; exact le_rfl
    | succ k ih => intro hk p; exact (hmono k (by omega) p).trans (ih (by omega) p)
  let g : ℕ → ℝ := fun k => ∑ p, θ p * (b k p - b (k + 1) p)
  have hg : ∀ k < m, 0 ≤ g k ∧ g k ≤ (m : ℝ) - (k + 1) := by
    intro k hk
    constructor
    · exact sum_nonneg fun p _ => mul_nonneg (hθ p).1 (by linarith [hmono k hk p])
    · refine le_trans ?_ (hround k hk)
      refine sum_le_sum fun p _ => ?_
      have := hmono k hk p
      have h1 := (hθ p).2.1
      nlinarith [(hθ p).1]
  have hineq := weighted_payment_ineq W hW3 hW12 m g hg
  -- total payment
  set G := ∑ k ∈ range m, g k with hGdef
  have hG : G = ∑ p, θ p * (b 0 p - b m p) := by
    rw [hGdef]; simp only [g]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, sum_range_sub']
  have hG0 : 0 ≤ G := sum_nonneg fun k hk => (hg k (mem_range.1 hk)).1
  have hsizeS : size S = ∑ p, θ p * R p := by
    unfold size; exact sum_congr rfl fun p _ => (hθ p).2.2
  have hGlow : C * size S - 3 / 4 ≤ G := by
    rw [hG]
    have h1 : ∑ p, θ p * (b 0 p - b m p) = C * size S - ∑ p, θ p * b m p := by
      rw [hsizeS, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [h0]; ring
    have h2 : ∑ p, θ p * b m p ≤ ∑ p, b m p := by
      refine sum_le_sum fun p _ => ?_
      have := hnn m le_rfl p
      nlinarith [(hθ p).2.1, (hθ p).1]
    linarith
  -- weighted sum bound
  have hW' : ∑ k ∈ range m, g k * W (m - 1 - k) ≤ 4 * C * ∑ p, S p * (util p o : ℝ) := by
    calc ∑ k ∈ range m, g k * W (m - 1 - k)
        = ∑ k ∈ range m, ∑ p, θ p * ((b k p - b (k + 1) p) * W (m - 1 - k)) := by
          refine sum_congr rfl fun k _ => ?_
          simp only [g]; rw [sum_mul]
          exact sum_congr rfl fun p _ => by ring
      _ ≤ ∑ k ∈ range m, ∑ p, θ p * (4 * b 0 p * U k p) := by
          refine sum_le_sum fun k hk => sum_le_sum fun p _ => ?_
          have hk' := mem_range.1 hk
          refine mul_le_mul_of_nonneg_left ?_ (hθ p).1
          have h1 := hW k hk' p
          have h2 : U k p = (candUtil p (o.symm ⟨k, hk'⟩) (laterCands o k) : ℝ) := by
            simp only [U, dif_pos hk']
          rw [h2]
          have h3 := hle0 k hk'.le p
          have h4 : (0 : ℝ) ≤ candUtil p (o.symm ⟨k, hk'⟩) (laterCands o k) := Nat.cast_nonneg _
          nlinarith
      _ = 4 * C * ∑ p, S p * (util p o : ℝ) := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [hutil p, (hθ p).2.2, h0, mul_sum, mul_sum]
          exact sum_congr rfl fun k _ => by ring
  have hmain : G * (G + 3 / 4) ≤ 4 * C * ∑ p, S p * (util p o : ℝ) := hineq.trans hW'
  have hX : 0 ≤ ∑ p, S p * (util p o : ℝ) :=
    sum_nonneg fun p _ => mul_nonneg (hS p).1 (Nat.cast_nonneg _)
  have hS0 : 0 ≤ size S := sum_nonneg fun p _ => (hS p).1
  set X := ∑ p, S p * (util p o : ℝ)
  set T := C * size S with hT
  by_cases hTs : T ≤ 3 / 4
  · have : size S * (C * size S / 4 - 3 / 16) = size S * (T - 3 / 4) / 4 := by rw [hT]; ring
    rw [this]
    have : size S * (T - 3 / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS0 (by linarith)
    linarith
  · push Not at hTs
    have hCpos : 0 < C := by
      rcases hC0.eq_or_lt with h | h
      · rw [hT, ← h] at hTs; norm_num at hTs
      · exact h
    have hGT : T - 3 / 4 ≤ G := hGlow
    have h1 : (T - 3 / 4) * T ≤ G * (G + 3 / 4) := by nlinarith
    have h2 : C * (size S * (C * size S - 3 / 4)) ≤ C * (4 * X) := by
      have : C * (size S * (C * size S - 3 / 4)) = (T - 3 / 4) * T := by rw [hT]; ring
      rw [this]; linarith
    have h3 := le_of_mul_le_mul_left h2 hCpos
    linarith

end PropRankAgg.PRA

-- ===== Solutions/Sol_thm56_main.lean =====

open ManipPotential PropRankAgg

theorem solution {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBStarRun R o flows)
    (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by
  have hr := hrun.1
  refine PRA.avg_util_of_payments R hR o (fbBudget R flows)
    (fun n => if 3 ≤ n then (n : ℝ) * ((n : ℝ) + 1) else if n = 0 then 0 else 4)
    (fun n hn => by simp [hn]) ?_ (fun p => rfl) (PRA.fb_nonneg R hR o flows hr)
    (PRA.fb_mono R hR o flows hr) (PRA.fb_round_le R hR o flows hr) (PRA.fb_rem R hR o flows hr)
    ?_ S hS
  · intro a1 a2 h1 h1' h2 h2'
    norm_num
    nlinarith
  · intro k h p
    have hb := PRA.fb_nonneg R hR o flows hr k h.le p
    have hu : (0 : ℝ) ≤ (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) := Nat.cast_nonneg _
    by_cases h3 : 3 ≤ m - 1 - k
    · simp only [if_pos h3]
      exact PRA.fb_star_weight R hR o flows hrun k h h3 p
    · simp only [if_neg h3]
      split_ifs with h0
      · rw [mul_zero]; positivity
      · have := PRA.fb_pay_le_bu R hR o flows hr k h p
        nlinarith
