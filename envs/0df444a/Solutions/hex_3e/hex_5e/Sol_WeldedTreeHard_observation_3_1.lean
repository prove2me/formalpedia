-- Prove2me | solution 1 for WeldedTreeHard.observation_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:37:48.100584+00:00
-- url     : https://prove2.me/submissions/059d2d24-825f-4382-9a27-4722c23903d1

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WTH31

/-! ### Hall peeling for regular bipartite relations on `ℕ` -/

lemma hall_inj (L : Finset ℕ) (nbr : ℕ → Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ x ∈ L, (nbr x).card = k)
    (hdeg' : ∀ y, (L.filter (fun x => y ∈ nbr x)).card ≤ k) :
    ∃ f : ℕ → ℕ, (∀ x ∈ L, f x ∈ nbr x) ∧ Set.InjOn f L := by
  classical
  have hHall : ∀ s : Finset L, s.card ≤ (s.biUnion (fun x => nbr x.1)).card := by
    intro s
    have key := Finset.card_mul_le_card_mul (fun (x : L) (y : ℕ) => y ∈ nbr x.1)
      (s := s) (t := s.biUnion (fun x => nbr x.1)) (m := k) (n := k) ?_ ?_
    · exact Nat.le_of_mul_le_mul_right key hk
    · intro x hx
      have : (s.biUnion (fun x => nbr x.1)).bipartiteAbove (fun (x : L) (y : ℕ) => y ∈ nbr x.1) x =
          nbr x.1 := by
        ext y
        simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨⟨x, hx, h⟩, h⟩
      rw [this, hdeg x.1 x.2]
    · intro y _
      calc (s.bipartiteBelow (fun (x : L) (y : ℕ) => y ∈ nbr x.1) y).card
          = ((s.bipartiteBelow (fun (x : L) (y : ℕ) => y ∈ nbr x.1) y).map
              (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
        _ ≤ (L.filter (fun x => y ∈ nbr x)).card := by
            apply Finset.card_le_card
            intro z hz
            simp only [Finset.mem_map, Finset.bipartiteBelow, Finset.mem_filter,
              Function.Embedding.coe_subtype] at hz
            obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hz
            exact Finset.mem_filter.mpr ⟨a.2, ha⟩
        _ ≤ k := hdeg' y
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : L => nbr x.1)).mp hHall
  refine ⟨fun x => if h : x ∈ L then f ⟨x, h⟩ else 0, ?_, ?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact hf ⟨x, hx⟩
  · intro x hx x' hx' h
    simp only [dif_pos (Finset.mem_coe.mp hx), dif_pos (Finset.mem_coe.mp hx')] at h
    exact congrArg Subtype.val (hfinj h)

lemma peel (L R : Finset ℕ) (nbr : ℕ → Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hsub : ∀ x ∈ L, nbr x ⊆ R)
    (hdeg : ∀ x ∈ L, (nbr x).card = k)
    (hdegR : ∀ y ∈ R, (L.filter (fun x => y ∈ nbr x)).card = k) :
    ∃ f : ℕ → ℕ, (∀ x ∈ L, f x ∈ nbr x) ∧ Set.InjOn f L ∧
      (∀ x ∈ L, ((nbr x).erase (f x)).card = k - 1) ∧
      (∀ y ∈ R, (L.filter (fun x => y ∈ (nbr x).erase (f x))).card = k - 1) := by
  classical
  have hdeg' : ∀ y, (L.filter (fun x => y ∈ nbr x)).card ≤ k := by
    intro y
    by_cases hy : y ∈ R
    · exact (hdegR y hy).le
    · have : L.filter (fun x => y ∈ nbr x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hyx
        exact hy (hsub x hx hyx)
      rw [this]; simp
  obtain ⟨f, hf, hinj⟩ := hall_inj L nbr k hk hdeg hdeg'
  -- `|L| = |R|`
  have hLR : L.card = R.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := L) (t := R) (r := fun x y => y ∈ nbr x)
    have h1 : ∑ x ∈ L, (R.bipartiteAbove (fun x y => y ∈ nbr x) x).card = ∑ x ∈ L, k := by
      apply Finset.sum_congr rfl
      intro x hx
      have : R.bipartiteAbove (fun x y => y ∈ nbr x) x = nbr x := by
        ext y
        simp only [Finset.bipartiteAbove, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub x hx h, h⟩⟩
      rw [this, hdeg x hx]
    have h2 : ∑ y ∈ R, (L.bipartiteBelow (fun x y => y ∈ nbr x) y).card = ∑ y ∈ R, k := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hdegR y hy
    rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_right hk h
  -- surjectivity onto `R`
  have hsurj : ∀ y ∈ R, ∃ x ∈ L, f x = y := by
    have himg : L.image f = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hsub x hx (hf x hx)
      · rw [Finset.card_image_of_injOn hinj, hLR]
    intro y hy
    rw [← himg, Finset.mem_image] at hy
    exact hy
  refine ⟨f, hf, hinj, ?_, ?_⟩
  · intro x hx
    rw [Finset.card_erase_of_mem (hf x hx), hdeg x hx]
  · intro y hy
    obtain ⟨x0, hx0, hfx0⟩ := hsurj y hy
    have : L.filter (fun x => y ∈ (nbr x).erase (f x)) = (L.filter (fun x => y ∈ nbr x)).erase x0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hne, hyx⟩
        refine ⟨?_, hx, hyx⟩
        rintro rfl
        exact hne hfx0.symm
      · rintro ⟨hne, hx, hyx⟩
        refine ⟨hx, ?_, hyx⟩
        intro h
        apply hne
        exact hinj hx hx0 (h.symm.trans hfx0.symm)
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx0, hfx0 ▸ hf x0 hx0⟩), hdegR y hy]

/-- Three-fold peeling of a 3-regular bipartite relation. -/
lemma decomp3 (L R : Finset ℕ) (nbr : ℕ → Finset ℕ)
    (hsub : ∀ x ∈ L, nbr x ⊆ R)
    (hdeg : ∀ x ∈ L, (nbr x).card = 3)
    (hdegR : ∀ y ∈ R, (L.filter (fun x => y ∈ nbr x)).card = 3) :
    ∃ f₁ f₂ f₃ : ℕ → ℕ, Set.InjOn f₁ L ∧ Set.InjOn f₂ L ∧ Set.InjOn f₃ L ∧
      ∀ x ∈ L, ∀ y ∈ nbr x, y = f₁ x ∨ y = f₂ x ∨ y = f₃ x := by
  classical
  obtain ⟨f₁, hf₁, hinj₁, hd₁, hdR₁⟩ := peel L R nbr 3 (by norm_num) hsub hdeg hdegR
  set nbr₂ := fun x => (nbr x).erase (f₁ x) with hn₂
  have hsub₂ : ∀ x ∈ L, nbr₂ x ⊆ R := fun x hx => (Finset.erase_subset _ _).trans (hsub x hx)
  obtain ⟨f₂, hf₂, hinj₂, hd₂, hdR₂⟩ := peel L R nbr₂ 2 (by norm_num) hsub₂ hd₁ hdR₁
  set nbr₃ := fun x => (nbr₂ x).erase (f₂ x) with hn₃
  have hsub₃ : ∀ x ∈ L, nbr₃ x ⊆ R := fun x hx => (Finset.erase_subset _ _).trans (hsub₂ x hx)
  obtain ⟨f₃, hf₃, hinj₃, -, -⟩ := peel L R nbr₃ 1 (by norm_num) hsub₃ hd₂ hdR₂
  refine ⟨f₁, f₂, f₃, hinj₁, hinj₂, hinj₃, ?_⟩
  intro x hx y hy
  by_cases h1 : y = f₁ x
  · exact Or.inl h1
  · by_cases h2 : y = f₂ x
    · exact Or.inr (Or.inl h2)
    · right; right
      have hy₃ : y ∈ nbr₃ x := by
        simp only [hn₃, hn₂, Finset.mem_erase]
        exact ⟨h2, h1, hy⟩
      have hc : (nbr₃ x).card = 1 := hd₂ x hx
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      have h3 := hf₃ x hx
      rw [ha, Finset.mem_singleton] at h3 hy₃
      rw [hy₃, h3]

/-! ### The welded-tree graph -/

section Graph

variable {n : ℕ}

lemma pow_facts (n : ℕ) : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring

lemma col_T1 (w : ℕ) (h : w < 2 ^ (n + 1) - 1) : col n w = Nat.log 2 (w + 1) := by
  unfold col; rw [if_pos h]

lemma col_T2 (w : ℕ) (h : ¬ w < 2 ^ (n + 1) - 1) :
    col n w = 2 * n + 1 - Nat.log 2 (w - (2 ^ (n + 1) - 1) + 1) := by
  unfold col; rw [if_neg h]

lemma vertex_of (w : ℕ) (h : w + 2 < 2 ^ (n + 2)) : IsVertex n w := by
  unfold IsVertex numV
  omega

lemma parent_T1 (w : ℕ) (h1 : 2 ≤ w + 1) (h2 : w + 1 < 2 ^ (n + 1)) :
    parent n w = some ((w - 1) / 2) := by
  have hlt : w < 2 ^ (n + 1) - 1 := by omega
  have hc := col_T1 (n := n) w hlt
  have hL1 : 1 ≤ Nat.log 2 (w + 1) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h1)
  have hL2 : Nat.log 2 (w + 1) < n + 1 := Nat.log_lt_of_lt_pow (by omega) h2
  have hv : IsVertex n w := vertex_of w (by have := pow_facts n; omega)
  unfold parent
  rw [if_pos ⟨hv, by rw [hc]; exact hL1, by rw [hc]; omega⟩]

lemma parent_T2 (w : ℕ) (h1 : 2 ^ (n + 1) ≤ w) (h2 : w - (2 ^ (n + 1) - 1) + 1 < 2 ^ (n + 1)) :
    parent n w = some ((w - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1) := by
  have hnlt : ¬ w < 2 ^ (n + 1) - 1 := by omega
  have hc := col_T2 (n := n) w hnlt
  have hL1 : 1 ≤ Nat.log 2 (w - (2 ^ (n + 1) - 1) + 1) :=
    Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
  have hL2 : Nat.log 2 (w - (2 ^ (n + 1) - 1) + 1) < n + 1 := Nat.log_lt_of_lt_pow (by omega) h2
  have hv : IsVertex n w := vertex_of w (by have := pow_facts n; omega)
  unfold parent
  rw [if_neg (by rintro ⟨_, _, h⟩; rw [hc] at h; omega)]
  rw [if_pos ⟨hv, by rw [hc]; omega, by rw [hc]; omega⟩]

lemma two_le_n (G : WeldedInstance n) (hW : G.IsWeld) (hn : Even n) : 2 ≤ n := by
  by_contra h
  have h0 : n = 0 := by obtain ⟨k, hk⟩ := hn; omega
  subst h0
  have hleaf : IsLeaf 0 0 := ⟨by unfold IsVertex numV; norm_num, Or.inl (by simp [col])⟩
  have hc := hW.2.1 0 hleaf
  have hsub : G.weld.filter (fun p => p.1 = 0 ∨ p.2 = 0) ⊆ {(0, 1)} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hW.1 p hp.1
    obtain ⟨a, c⟩ := p
    simp only at h1 h2 h3 h4
    unfold IsVertex numV at h1 h3
    norm_num at h1 h3
    have ha : a = 0 := by
      interval_cases a
      · rfl
      · simp [col] at h2
    have hc' : c = 1 := by
      interval_cases c
      · simp [col] at h4
      · rfl
    rw [Finset.mem_singleton, ha, hc']
  have := Finset.card_le_card hsub
  rw [hc, Finset.card_singleton] at this
  omega


lemma parent_none0 (hn : 1 ≤ n) : parent n 0 = none := by
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : col n 0 = 0 := by
    rw [col_T1 0 (by omega)]
    simp [Nat.log_one_right]
  unfold parent
  rw [hc]
  rw [if_neg (by rintro ⟨_, h, _⟩; omega), if_neg (by rintro ⟨_, h, _⟩; omega)]

lemma parent_noneo (hn : 1 ≤ n) : parent n (2 ^ (n + 1) - 1) = none := by
  unfold parent
  have hc : col n (2 ^ (n + 1) - 1) = 2 * n + 1 := by
    rw [col_T2 _ (by omega)]
    have : 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1) + 1 = 1 := by omega
    rw [this, Nat.log_one_right]; omega
  rw [if_neg (by rintro ⟨_, h, _⟩; omega), if_neg (by rintro ⟨_, _, h⟩; omega)]

lemma parent_closed (hn : 1 ≤ n) (v : ℕ) :
    parent n v = if 1 ≤ v ∧ v < 2 ^ (n + 1) - 1 then some ((v - 1) / 2)
      else if 2 ^ (n + 1) ≤ v ∧ v < 2 ^ (n + 2) - 2 then
        some ((v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1)
      else none := by
  have e4 := pow_facts n
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  split_ifs with h1 h3
  · exact parent_T1 v (by omega) (by omega)
  · exact parent_T2 v h3.1 (by omega)
  · by_cases hv0 : v = 0
    · subst hv0; exact parent_none0 hn
    · by_cases hvo : v = 2 ^ (n + 1) - 1
      · subst hvo; exact parent_noneo hn
      · have hv : ¬ IsVertex n v := by unfold IsVertex numV; omega
        unfold parent
        rw [if_neg (by rintro ⟨h, _⟩; exact hv h), if_neg (by rintro ⟨h, _⟩; exact hv h)]

lemma parent_some_iff (hn : 1 ≤ n) (v w : ℕ) :
    parent n v = some w ↔
      (1 ≤ v ∧ v < 2 ^ (n + 1) - 1 ∧ w = (v - 1) / 2) ∨
      (2 ^ (n + 1) ≤ v ∧ v < 2 ^ (n + 2) - 2 ∧ w = (v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1) := by
  rw [parent_closed hn]
  split_ifs with h1 h2
  · simp only [Option.some.injEq]
    constructor
    · intro h; left; exact ⟨h1.1, h1.2, h.symm⟩
    · rintro (⟨_, _, h⟩ | ⟨h3, _, _⟩)
      · exact h.symm
      · omega
  · simp only [Option.some.injEq]
    constructor
    · intro h; right; exact ⟨h2.1, h2.2, h.symm⟩
    · rintro (⟨_, h3, _⟩ | ⟨_, _, h⟩)
      · omega
      · exact h.symm
  · simp only [reduceCtorEq, false_iff]
    rintro (⟨h3, h4, _⟩ | ⟨h3, h4, _⟩)
    · exact h1 ⟨h3, h4⟩
    · exact h2 ⟨h3, h4⟩

lemma weld_range (G : WeldedInstance n) (hW : G.IsWeld) (u w : ℕ) (h : (u, w) ∈ G.weld) :
    2 ^ n - 1 ≤ u ∧ u < 2 ^ (n + 1) - 1 ∧
      2 ^ (n + 1) - 1 + (2 ^ n - 1) ≤ w ∧ w < 2 ^ (n + 2) - 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hW.1 _ h
  simp only at h1 h2 h3 h4
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1 := Nat.one_le_two_pow (n := n)
  unfold IsVertex numV at h1 h3
  have hu : u < 2 ^ (n + 1) - 1 := by
    by_contra hc
    rw [col_T2 u hc] at h2
    have hL : n + 1 ≤ Nat.log 2 (u - (2 ^ (n + 1) - 1) + 1) := by omega
    have := Nat.pow_le_of_le_log (by omega) hL
    omega
  have hw : ¬ w < 2 ^ (n + 1) - 1 := by
    intro hc
    rw [col_T1 w hc] at h4
    have : Nat.log 2 (w + 1) < n + 1 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  rw [col_T1 u hu] at h2
  rw [col_T2 w hw] at h4
  have hu2 := Nat.pow_log_le_self 2 (show u + 1 ≠ 0 by omega)
  rw [h2] at hu2
  have hL : Nat.log 2 (w - (2 ^ (n + 1) - 1) + 1) = n := by omega
  have hw2 := Nat.pow_log_le_self 2 (show w - (2 ^ (n + 1) - 1) + 1 ≠ 0 by omega)
  rw [hL] at hw2
  omega

/-- The weld partners of `v`. -/
def Wset (G : WeldedInstance n) (v : ℕ) : Finset ℕ :=
  (Finset.range (numV n)).filter fun w => (v, w) ∈ G.weld ∨ (w, v) ∈ G.weld

lemma Wset_card (G : WeldedInstance n) (hW : G.IsWeld) (v : ℕ)
    (hv : 2 ^ n - 1 ≤ v ∧ v < 2 ^ (n + 1) - 1 ∨
      2 ^ (n + 1) - 1 + (2 ^ n - 1) ≤ v ∧ v < 2 ^ (n + 2) - 2) :
    (Wset G v).card = 2 := by
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1 := Nat.one_le_two_pow (n := n)
  have hleaf : IsLeaf n v := by
    refine ⟨by unfold IsVertex numV; omega, ?_⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [col_T1 v h2]
      exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    · right
      rw [col_T2 v (by omega)]
      have : Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) = n :=
        Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
      omega
  have hc := hW.2.1 v hleaf
  have heq : Wset G v = (G.weld.filter fun p => p.1 = v ∨ p.2 = v).image
      (fun p => if p.1 = v then p.2 else p.1) := by
    ext w
    simp only [Wset, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨hw, h | h⟩
      · exact ⟨v, w, ⟨h, Or.inl rfl⟩, by simp⟩
      · refine ⟨w, v, ⟨h, Or.inr rfl⟩, ?_⟩
        have := weld_range G hW w v h
        have : w ≠ v := by omega
        simp [this]
    · rintro ⟨a, b, ⟨hab, h⟩, rfl⟩
      have hr := weld_range G hW a b hab
      rcases h with rfl | rfl
      · simp only [if_true]
        exact ⟨by unfold numV; omega, Or.inl hab⟩
      · have : a ≠ b := by omega
        simp only [this, if_false]
        exact ⟨by unfold numV; omega, Or.inr hab⟩
  rw [heq, Finset.card_image_of_injOn, hc]
  intro p hp p' hp' hpp
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hp'
  have hr := weld_range G hW p.1 p.2 hp.1
  have hr' := weld_range G hW p'.1 p'.2 hp'.1
  simp only at hpp
  rcases hp.2 with h1 | h1 <;> rcases hp'.2 with h2 | h2
  · rw [if_pos h1, if_pos h2] at hpp
    exact Prod.ext (h1.trans h2.symm) hpp
  · omega
  · omega
  · have : p.1 ≠ v := by omega
    have : p'.1 ≠ v := by omega
    rw [if_neg ‹p.1 ≠ v›, if_neg ‹p'.1 ≠ v›] at hpp
    exact Prod.ext hpp (h1.trans h2.symm)

/-- Adjacency of the welded-tree graph with the extra root edge `{0, r(T₂)}`. -/
def Adj (G : WeldedInstance n) (v w : ℕ) : Prop :=
  parent n v = some w ∨ parent n w = some v ∨ (v, w) ∈ G.weld ∨ (w, v) ∈ G.weld ∨
    (v = 0 ∧ w = 2 ^ (n + 1) - 1) ∨ (v = 2 ^ (n + 1) - 1 ∧ w = 0)

lemma Adj_symm (G : WeldedInstance n) (v w : ℕ) : Adj G v w ↔ Adj G w v := by
  unfold Adj; tauto

open Classical in
noncomputable def nbr (G : WeldedInstance n) (v : ℕ) : Finset ℕ :=
  (Finset.range (numV n)).filter (Adj G v)

lemma card3 (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma deg3 (G : WeldedInstance n) (hW : G.IsWeld) (hn2 : 2 ≤ n) (v : ℕ) (hv : v < numV n) :
    (nbr G v).card = 3 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn2
  unfold numV at hv
  have hwr := weld_range G hW
  by_cases hA : v < 2 ^ n - 1
  · by_cases h0 : v = 0
    · subst h0
      have : nbr G 0 = {2 ^ (n + 1) - 1, 1, 2} := by
        ext w
        simp only [nbr, Adj, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, parent_some_iff hn1]
        constructor
        · rintro ⟨hw, h | h | h | h | h | h⟩
          · omega
          · omega
          · have := hwr _ _ h; omega
          · have := hwr _ _ h; omega
          · omega
          · omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨by unfold numV; omega, by simp⟩
          · exact ⟨by unfold numV; omega, Or.inr (Or.inl (Or.inl ⟨le_refl _, by omega, rfl⟩))⟩
          · exact ⟨by unfold numV; omega, Or.inr (Or.inl (Or.inl ⟨by norm_num, by omega, rfl⟩))⟩
      rw [this]; exact card3 _ _ _ (by omega) (by omega) (by omega)
    · have : nbr G v = {(v - 1) / 2, 2 * v + 1, 2 * v + 2} := by
        ext w
        simp only [nbr, Adj, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, parent_some_iff hn1]
        constructor
        · rintro ⟨hw, h | h | h | h | h | h⟩
          · omega
          · omega
          · have := hwr _ _ h; omega
          · have := hwr _ _ h; omega
          · omega
          · omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨by unfold numV; omega, Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)⟩
          · exact ⟨by unfold numV; omega, Or.inr (Or.inl (Or.inl ⟨by omega, by omega, by omega⟩))⟩
          · exact ⟨by unfold numV; omega, Or.inr (Or.inl (Or.inl ⟨by omega, by omega, by omega⟩))⟩
      rw [this]; exact card3 _ _ _ (by omega) (by omega) (by omega)
  · by_cases hB : v < 2 ^ (n + 1) - 1
    · -- `T₁` leaf
      have : nbr G v = insert ((v - 1) / 2) (Wset G v) := by
        ext w
        simp only [nbr, Adj, Wset, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          parent_some_iff hn1]
        constructor
        · rintro ⟨hw, h | h | h | h | h | h⟩
          · left; omega
          · omega
          · right; exact ⟨hw, Or.inl h⟩
          · right; exact ⟨hw, Or.inr h⟩
          · omega
          · omega
        · rintro (rfl | ⟨hw, h | h⟩)
          · exact ⟨by unfold numV; omega, Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)⟩
          · exact ⟨hw, Or.inr (Or.inr (Or.inl h))⟩
          · exact ⟨hw, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
      rw [this, Finset.card_insert_of_notMem, Wset_card G hW v (Or.inl ⟨by omega, hB⟩)]
      intro hmem
      simp only [Wset, Finset.mem_filter] at hmem
      rcases hmem.2 with h | h
      · have := hwr _ _ h; omega
      · have := hwr _ _ h; omega
    · by_cases hC : v < 2 ^ (n + 1) - 1 + (2 ^ n - 1)
      · by_cases ho : v = 2 ^ (n + 1) - 1
        · subst ho
          have : nbr G (2 ^ (n + 1) - 1) = {0, 2 ^ (n + 1), 2 ^ (n + 1) + 1} := by
            ext w
            simp only [nbr, Adj, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton, parent_some_iff hn1]
            constructor
            · rintro ⟨hw, h | h | h | h | h | h⟩
              · omega
              · omega
              · have := hwr _ _ h; omega
              · have := hwr _ _ h; omega
              · omega
              · omega
            · rintro (rfl | rfl | rfl)
              · exact ⟨by unfold numV; omega, by simp⟩
              · exact ⟨by unfold numV; omega,
                  Or.inr (Or.inl (Or.inr ⟨le_refl _, by omega, by omega⟩))⟩
              · exact ⟨by unfold numV; omega,
                  Or.inr (Or.inl (Or.inr ⟨by omega, by omega, by omega⟩))⟩
          rw [this]; exact card3 _ _ _ (by omega) (by omega) (by omega)
        · have : nbr G v = {(v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1, 2 * v + 2 - 2 ^ (n + 1),
              2 * v + 3 - 2 ^ (n + 1)} := by
            ext w
            simp only [nbr, Adj, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton, parent_some_iff hn1]
            constructor
            · rintro ⟨hw, h | h | h | h | h | h⟩
              · omega
              · omega
              · have := hwr _ _ h; omega
              · have := hwr _ _ h; omega
              · omega
              · omega
            · rintro (rfl | rfl | rfl)
              · exact ⟨by unfold numV; omega, Or.inl (Or.inr ⟨by omega, by omega, rfl⟩)⟩
              · exact ⟨by unfold numV; omega,
                  Or.inr (Or.inl (Or.inr ⟨by omega, by omega, by omega⟩))⟩
              · exact ⟨by unfold numV; omega,
                  Or.inr (Or.inl (Or.inr ⟨by omega, by omega, by omega⟩))⟩
          rw [this]; exact card3 _ _ _ (by omega) (by omega) (by omega)
      · -- `T₂` leaf
        have : nbr G v = insert ((v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1) (Wset G v) := by
          ext w
          simp only [nbr, Adj, Wset, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            parent_some_iff hn1]
          constructor
          · rintro ⟨hw, h | h | h | h | h | h⟩
            · left; omega
            · omega
            · right; exact ⟨hw, Or.inl h⟩
            · right; exact ⟨hw, Or.inr h⟩
            · omega
            · omega
          · rintro (rfl | ⟨hw, h | h⟩)
            · exact ⟨by unfold numV; omega, Or.inl (Or.inr ⟨by omega, by omega, rfl⟩)⟩
            · exact ⟨hw, Or.inr (Or.inr (Or.inl h))⟩
            · exact ⟨hw, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
        rw [this, Finset.card_insert_of_notMem, Wset_card G hW v (Or.inr ⟨by omega, hv⟩)]
        intro hmem
        simp only [Wset, Finset.mem_filter] at hmem
        rcases hmem.2 with h | h
        · have := hwr _ _ h; omega
        · have := hwr _ _ h; omega

/-- The side of the bipartition (parity of the column). -/
def side (n v : ℕ) : ℕ :=
  if v < 2 ^ (n + 1) - 1 then Nat.log 2 (v + 1) % 2
  else (Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) + 1) % 2

lemma side01 (v : ℕ) : side n v = 0 ∨ side n v = 1 := by
  unfold side; split_ifs <;> omega

lemma side_parent (hn : 1 ≤ n) (v w : ℕ) (h : parent n v = some w) : side n v ≠ side n w := by
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1 := Nat.one_le_two_pow (n := n)
  rw [parent_some_iff hn] at h
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · unfold side
    rw [if_pos h2, if_pos (by omega)]
    have e : (v - 1) / 2 + 1 = (v + 1) / 2 := by omega
    rw [e, Nat.log_div_base]
    have : 1 ≤ Nat.log 2 (v + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  · unfold side
    rw [if_neg (by omega), if_neg (by omega)]
    have e : (v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1) + 1 =
        (v - (2 ^ (n + 1) - 1) + 1) / 2 := by omega
    rw [e, Nat.log_div_base]
    have : 1 ≤ Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega

lemma side_weld (G : WeldedInstance n) (hW : G.IsWeld) (hn : Even n) (u w : ℕ)
    (h : (u, w) ∈ G.weld) : side n u = 0 ∧ side n w = 1 := by
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1 := Nat.one_le_two_pow (n := n)
  obtain ⟨h1, h2, h3, h4⟩ := weld_range G hW u w h
  obtain ⟨k, hk⟩ := hn
  unfold side
  rw [if_pos h2, if_neg (by omega)]
  have hu : Nat.log 2 (u + 1) = n := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hw : Nat.log 2 (w - (2 ^ (n + 1) - 1) + 1) = n :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  rw [hu, hw]
  omega

lemma side_adj (G : WeldedInstance n) (hW : G.IsWeld) (hn : Even n) (hn2 : 2 ≤ n) (v w : ℕ)
    (h : Adj G v w) : side n v ≠ side n w := by
  have hn1 : 1 ≤ n := by omega
  rcases h with h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact side_parent hn1 v w h
  · exact (side_parent hn1 w v h).symm
  · have := side_weld G hW hn v w h; omega
  · have := side_weld G hW hn w v h; omega
  · have h2 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold side
    rw [if_pos (by omega), if_neg (by omega)]
    simp
  · have h2 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold side
    rw [if_neg (by omega), if_pos (by omega)]
    simp

lemma edge_cases (G : WeldedInstance n) (e : Edge) (he : e ∈ G.edges) :
    (∃ a pa, e = Edge.tree a ∧ a < numV n ∧ parent n a = some pa) ∨
    (∃ u w, e = Edge.weld u w ∧ (u, w) ∈ G.weld) := by
  unfold WeldedInstance.edges at he
  rw [Finset.mem_union] at he
  rcases he with he | he
  · left
    unfold treeEdges at he
    rw [Finset.mem_image] at he
    obtain ⟨a, ha, rfl⟩ := he
    rw [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp ha.2
    exact ⟨a, pa, rfl, ha.1, hpa⟩
  · right
    unfold weldEdges at he
    rw [Finset.mem_image] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact ⟨q.1, q.2, rfl, hq⟩

lemma edge_adj (G : WeldedInstance n) (hW : G.IsWeld) (hn2 : 2 ≤ n) (e : Edge)
    (he : e ∈ G.edges) :
    Adj G e.tail (e.head n) ∧ e.tail < numV n ∧ e.head n < numV n := by
  have hn1 : 1 ≤ n := by omega
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1' := Nat.one_le_two_pow (n := n)
  rcases edge_cases G e he with ⟨a, pa, rfl, ha, hpa⟩ | ⟨u, w, rfl, huw⟩
  · simp only [Edge.tail, Edge.head, hpa, Option.getD_some]
    refine ⟨Or.inl hpa, ha, ?_⟩
    have := (parent_some_iff hn1 a pa).mp hpa
    unfold numV at ha ⊢
    omega
  · simp only [Edge.tail, Edge.head]
    have := weld_range G hW u w huw
    exact ⟨Or.inr (Or.inr (Or.inl huw)), by unfold numV; omega, by unfold numV; omega⟩

lemma edge_eq (G : WeldedInstance n) (hW : G.IsWeld) (hn2 : 2 ≤ n) (e e' : Edge)
    (he : e ∈ G.edges) (he' : e' ∈ G.edges)
    (h : (e.tail = e'.tail ∧ e.head n = e'.head n) ∨ (e.tail = e'.head n ∧ e.head n = e'.tail)) :
    e = e' := by
  have hn1 : 1 ≤ n := by omega
  have e4 := pow_facts n
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hn1' := Nat.one_le_two_pow (n := n)
  rcases edge_cases G e he with ⟨a, pa, rfl, ha, hpa⟩ | ⟨u, w, rfl, huw⟩ <;>
    rcases edge_cases G e' he' with ⟨b, pb, rfl, hb, hpb⟩ | ⟨u', w', rfl, huw'⟩
  · simp only [Edge.tail, Edge.head, hpa, hpb, Option.getD_some] at h
    have h1 := (parent_some_iff hn1 a pa).mp hpa
    have h2 := (parent_some_iff hn1 b pb).mp hpb
    rcases h with ⟨rfl, _⟩ | ⟨h3, h4⟩
    · rfl
    · exfalso; omega
  · simp only [Edge.tail, Edge.head, hpa, Option.getD_some] at h
    have h1 := (parent_some_iff hn1 a pa).mp hpa
    have h2 := weld_range G hW u' w' huw'
    exfalso; omega
  · simp only [Edge.tail, Edge.head, hpb, Option.getD_some] at h
    have h1 := (parent_some_iff hn1 b pb).mp hpb
    have h2 := weld_range G hW u w huw
    exfalso; omega
  · simp only [Edge.tail, Edge.head] at h
    have h1 := weld_range G hW u w huw
    have h2 := weld_range G hW u' w' huw'
    rcases h with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
    · rfl
    · exfalso; omega

end Graph

end WTH31

open WTH31 in
/-- **Observation 3.1** (Edge coloring `G_n`; Miloschewsky–Podder, arXiv:2609.20651v1, Observation 3.1,
p. 12). For any `G_n`, there exists a proper edge coloring `Color : E_n → C`.

**Formalization Note.** `G_n` is any welded tree of even height `n` (Section 3.1): two binary trees on the
structural indices whose leaves are joined by one bipartite cycle (the published `WeldedInstance.IsWeld`
on the weld edges); `C` has three colors (`Fin 3`); the conclusion is the published `IsProperColoring` of
the instance with the coloring replaced by `Color`. -/
theorem solution (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hW : G.IsWeld) :
    ∃ Color : Edge → Fin 3, ({ G with color := Color } : WeldedInstance n).IsProperColoring := by
  classical
  have hn2 := two_le_n G hW hn
  set L := (Finset.range (numV n)).filter (fun v => side n v = 0) with hL
  set R := (Finset.range (numV n)).filter (fun v => side n v = 1) with hR
  have hsub : ∀ x ∈ L, nbr G x ⊆ R := by
    intro x hx y hy
    simp only [hL, hR, nbr, Finset.mem_filter, Finset.mem_range] at hx hy ⊢
    refine ⟨hy.1, ?_⟩
    have := side_adj G hW hn hn2 x y hy.2
    rcases side01 (n := n) y with h | h
    · exact absurd (hx.2.trans h.symm) this
    · exact h
  have hdeg : ∀ x ∈ L, (nbr G x).card = 3 := fun x hx =>
    deg3 G hW hn2 x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  have hdegR : ∀ y ∈ R, (L.filter (fun x => y ∈ nbr G x)).card = 3 := by
    intro y hy
    have : L.filter (fun x => y ∈ nbr G x) = nbr G y := by
      ext x
      simp only [hL, hR, nbr, Finset.mem_filter, Finset.mem_range] at hy ⊢
      constructor
      · rintro ⟨⟨hx, _⟩, _, hxy⟩
        exact ⟨hx, (Adj_symm G x y).mp hxy⟩
      · rintro ⟨hx, hyx⟩
        have hxy := (Adj_symm G y x).mp hyx
        have := side_adj G hW hn hn2 y x hyx
        refine ⟨⟨hx, ?_⟩, hy.1, hxy⟩
        rcases side01 (n := n) x with h | h
        · exact h
        · exact absurd (hy.2.trans h.symm) this
    rw [this]
    exact deg3 G hW hn2 y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  obtain ⟨f₁, f₂, f₃, hi₁, hi₂, hi₃, hcov⟩ := decomp3 L R (nbr G) hsub hdeg hdegR
  set X : Edge → ℕ := fun e => if side n e.tail = 0 then e.tail else e.head n with hX
  set Y : Edge → ℕ := fun e => if side n e.tail = 0 then e.head n else e.tail with hY
  have hXY : ∀ e ∈ G.edges, X e ∈ L ∧ Y e ∈ R ∧ Y e ∈ nbr G (X e) ∧
      ((X e = e.tail ∧ Y e = e.head n) ∨ (X e = e.head n ∧ Y e = e.tail)) := by
    intro e he
    obtain ⟨hadj, ht, hh⟩ := edge_adj G hW hn2 e he
    have hs := side_adj G hW hn hn2 _ _ hadj
    simp only [hX, hY, hL, hR, nbr, Finset.mem_filter, Finset.mem_range]
    split_ifs with h0
    · refine ⟨⟨ht, h0⟩, ⟨hh, ?_⟩, ⟨hh, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      rcases side01 (n := n) (e.head n) with h | h
      · exact absurd (h0.trans h.symm) hs
      · exact h
    · have h1 : side n e.tail = 1 := (side01 _).resolve_left h0
      have h0' : side n (e.head n) = 0 := by
        rcases side01 (n := n) (e.head n) with h | h
        · exact h
        · exact absurd (h1.trans h.symm) hs
      exact ⟨⟨hh, h0'⟩, ⟨ht, h1⟩, ⟨ht, (Adj_symm G _ _).mp hadj⟩, Or.inr ⟨rfl, rfl⟩⟩
  have key : ∀ (f : ℕ → ℕ), Set.InjOn f L → ∀ e ∈ G.edges, ∀ e' ∈ G.edges, e ≠ e' →
      (∃ v, e.Incident n v ∧ e'.Incident n v) → f (X e) = Y e → f (X e') = Y e' → False := by
    intro f hf e he e' he' hne ⟨v, hv, hv'⟩ h1 h2
    obtain ⟨hxL, hyR, _, hxy⟩ := hXY e he
    obtain ⟨hxL', hyR', _, hxy'⟩ := hXY e' he'
    have hv1 : v = X e ∨ v = Y e := by
      unfold Edge.Incident at hv
      rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hv with h | h
      · exact Or.inl (h.trans ha.symm)
      · exact Or.inr (h.trans hb.symm)
      · exact Or.inr (h.trans hb.symm)
      · exact Or.inl (h.trans ha.symm)
    have hv2 : v = X e' ∨ v = Y e' := by
      unfold Edge.Incident at hv'
      rcases hxy' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hv' with h | h
      · exact Or.inl (h.trans ha.symm)
      · exact Or.inr (h.trans hb.symm)
      · exact Or.inr (h.trans hb.symm)
      · exact Or.inl (h.trans ha.symm)
    have sx := (Finset.mem_filter.mp hxL).2
    have sy := (Finset.mem_filter.mp hyR).2
    have sx' := (Finset.mem_filter.mp hxL').2
    have sy' := (Finset.mem_filter.mp hyR').2
    have hsame : X e = X e' := by
      rcases hv1 with h | h <;> rcases hv2 with h' | h'
      · exact h.symm.trans h'
      · exfalso
        have h3 : X e = Y e' := h.symm.trans h'
        rw [h3] at sx
        omega
      · exfalso
        have h3 : Y e = X e' := h.symm.trans h'
        rw [h3] at sy
        omega
      · apply hf hxL hxL'
        rw [h1, h2, ← h, ← h']
    have hYs : Y e = Y e' := by rw [← h1, ← h2, hsame]
    apply hne
    apply edge_eq G hW hn2 e e' he he'
    rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hxy' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · left; exact ⟨ha.symm.trans (hsame.trans ha'), hb.symm.trans (hYs.trans hb')⟩
    · right; exact ⟨ha.symm.trans (hsame.trans ha'), hb.symm.trans (hYs.trans hb')⟩
    · right; exact ⟨hb.symm.trans (hYs.trans hb'), ha.symm.trans (hsame.trans ha')⟩
    · left; exact ⟨hb.symm.trans (hYs.trans hb'), ha.symm.trans (hsame.trans ha')⟩
  have hf₃ : ∀ e ∈ G.edges, f₁ (X e) ≠ Y e → f₂ (X e) ≠ Y e → f₃ (X e) = Y e := by
    intro e he h1 h2
    obtain ⟨hxL, _, hyn, _⟩ := hXY e he
    rcases hcov (X e) hxL (Y e) hyn with h | h | h
    · exact absurd h.symm h1
    · exact absurd h.symm h2
    · exact h.symm
  refine ⟨fun e => if f₁ (X e) = Y e then 0 else if f₂ (X e) = Y e then 1 else 2, ?_⟩
  intro e he e' he' hne hinc
  have he0 : e ∈ G.edges := he
  have he0' : e' ∈ G.edges := he'
  show (if f₁ (X e) = Y e then (0 : Fin 3) else if f₂ (X e) = Y e then 1 else 2) ≠
    (if f₁ (X e') = Y e' then (0 : Fin 3) else if f₂ (X e') = Y e' then 1 else 2)
  by_cases a1 : f₁ (X e) = Y e <;> by_cases b1 : f₁ (X e') = Y e'
  · exact absurd (key f₁ hi₁ e he0 e' he0' hne hinc a1 b1) id
  · rw [if_pos a1, if_neg b1]; split_ifs <;> decide
  · rw [if_neg a1, if_pos b1]; split_ifs <;> decide
  · rw [if_neg a1, if_neg b1]
    by_cases a2 : f₂ (X e) = Y e <;> by_cases b2 : f₂ (X e') = Y e'
    · exact absurd (key f₂ hi₂ e he0 e' he0' hne hinc a2 b2) id
    · rw [if_pos a2, if_neg b2]; decide
    · rw [if_neg a2, if_pos b2]; decide
    · exact absurd (key f₃ hi₃ e he0 e' he0' hne hinc (hf₃ e he0 a1 a2) (hf₃ e' he0' b1 b2)) id
