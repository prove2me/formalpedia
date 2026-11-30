-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.bf_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:28:58.615102+00:00
-- url     : https://prove2.me/submissions/db7ba79a-78fe-4fab-9e59-0355d746415c

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS
namespace BFx
theorem fm_le_init (L : List ℕ) : ∀ x : ℕ, L.foldl min x ≤ x := by
  induction L with
  | nil => intro x; simp
  | cons y L ih => intro x; simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)
theorem fm_le_mem (L : List ℕ) : ∀ x y : ℕ, y ∈ L → L.foldl min x ≤ y := by
  induction L with
  | nil => intro x y h; simp at h
  | cons z L ih =>
    intro x y h
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (fm_le_init L _).trans (min_le_right _ _)
    · exact ih _ _ h
theorem fm_cases (L : List ℕ) : ∀ x : ℕ, L.foldl min x = x ∨ L.foldl min x ∈ L := by
  induction L with
  | nil => intro x; simp
  | cons z L ih =>
    intro x
    simp only [List.foldl_cons]
    rcases ih (min x z) with h | h
    · rw [h]; rcases min_choice x z with h' | h' <;> rw [h'] <;> simp
    · right; exact List.mem_cons_of_mem _ h
section
variable (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
def init0 : List ℕ × ℕ :=
  ((List.range pr.n).map (fun j => if j = u then 0 else infD pr p), infD pr p)
def S (k : ℕ) : List ℕ × ℕ := (relax pr u X sig p ans)^[k] (init0 pr u p)
def g (k b : ℕ) : ℕ := (S pr u X sig p ans k).1.getD b 0
def Lin (k b : ℕ) : List ℕ :=
  ((List.range pr.n).filter fun a => exch pr u sig ans a b).map fun a =>
    g pr u X sig p ans k a + wEx pr sig p a b
def Tm (k : ℕ) : List ℕ :=
  (List.range pr.n).flatMap fun a =>
    ((List.range (pr.m + 1)).filter fun i => free pr u X sig ans a i).map fun i =>
      g pr u X sig p ans k a + wFr pr p a i
theorem S_succ (k : ℕ) : S pr u X sig p ans (k+1) = relax pr u X sig p ans (S pr u X sig p ans k) := by
  simp only [S]; exact Function.iterate_succ_apply' _ _ _
theorem len (k : ℕ) : (S pr u X sig p ans k).1.length = pr.n := by
  induction k with
  | zero => simp [S, init0]
  | succ k ih => rw [S_succ]; simp [relax]
theorem g_succ (k b : ℕ) (hb : b < pr.n) :
    g pr u X sig p ans (k+1) b = (Lin pr u X sig p ans k b).foldl min (g pr u X sig p ans k b) := by
  unfold g; rw [S_succ]
  simp only [relax]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  rfl
theorem D_succ (k : ℕ) : (S pr u X sig p ans (k+1)).2 =
    (Tm pr u X sig p ans k).foldl min (S pr u X sig p ans k).2 := by
  rw [S_succ]; rfl
theorem g_zero (b : ℕ) (hb : b < pr.n) : g pr u X sig p ans 0 b = if b = u then 0 else infD pr p := by
  unfold g S init0
  simp only [Function.iterate_zero, id]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  rfl
theorem wEx_pos (a b : ℕ) : 1 ≤ wEx pr sig p a b := by unfold wEx; omega
theorem g_succ_le (k b : ℕ) (hb : b < pr.n) : g pr u X sig p ans (k+1) b ≤ g pr u X sig p ans k b := by
  rw [g_succ pr u X sig p ans k b hb]; exact fm_le_init _ _
theorem g_mono (b : ℕ) (hb : b < pr.n) : ∀ k d, g pr u X sig p ans (k+d) b ≤ g pr u X sig p ans k b := by
  intro k d
  induction d with
  | zero => simp
  | succ d ih => exact (g_succ_le pr u X sig p ans (k+d) b hb).trans ih
theorem g_anti (b : ℕ) (hb : b < pr.n) (k k' : ℕ) (h : k ≤ k') :
    g pr u X sig p ans k' b ≤ g pr u X sig p ans k b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact g_mono pr u X sig p ans b hb k d
theorem mem_Lin (k b y : ℕ) : y ∈ Lin pr u X sig p ans k b ↔
    ∃ a, a < pr.n ∧ exch pr u sig ans a b = true ∧ g pr u X sig p ans k a + wEx pr sig p a b = y := by
  simp [Lin, List.mem_map, List.mem_filter, List.mem_range, and_assoc]
theorem g_le_arc (k a b : ℕ) (ha : a < pr.n) (hb : b < pr.n) (hab : exch pr u sig ans a b = true) :
    g pr u X sig p ans (k+1) b ≤ g pr u X sig p ans k a + wEx pr sig p a b := by
  rw [g_succ pr u X sig p ans k b hb]
  exact fm_le_mem _ _ _ ((mem_Lin pr u X sig p ans k b _).2 ⟨a, ha, hab, rfl⟩)
theorem chain (j : ℕ) : ∀ b, b < pr.n → g pr u X sig p ans (j+1) b < g pr u X sig p ans j b →
    ∃ T : Finset ℕ, T ⊆ Finset.range pr.n ∧ T.card = j+1 ∧ b ∈ T ∧
      ∀ x ∈ T, ∃ i ≤ j+1, g pr u X sig p ans i x ≤ g pr u X sig p ans (j+1) b := by
  induction j with
  | zero =>
    intro b hb _
    refine ⟨{b}, by simp [hb], by simp, by simp, ?_⟩
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact ⟨1, le_rfl, le_rfl⟩
  | succ j ih =>
    intro b hb hlt
    have hc := fm_cases (Lin pr u X sig p ans (j+1) b) (g pr u X sig p ans (j+1) b)
    rw [← g_succ pr u X sig p ans (j+1) b hb] at hc
    rcases hc with hc | hc
    · omega
    obtain ⟨a, ha, hab, hval⟩ := (mem_Lin pr u X sig p ans (j+1) b _).1 hc
    have h1 := g_le_arc pr u X sig p ans j a b ha hb hab
    have hw := wEx_pos pr sig p a b
    have hach : g pr u X sig p ans (j+1) a < g pr u X sig p ans j a := by omega
    obtain ⟨T, hT, hcard, haT, hprop⟩ := ih a ha hach
    have hbT : b ∉ T := by
      intro hbT
      obtain ⟨i, hi, hgi⟩ := hprop b hbT
      have := g_anti pr u X sig p ans b hb i (j+1+1) (by omega)
      omega
    refine ⟨insert b T, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
    · intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · simpa using hb
      · exact hT hx
    · rw [Finset.card_insert_of_notMem hbT, hcard]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨j+1+1, le_rfl, le_rfl⟩
      · obtain ⟨i, hi, hgi⟩ := hprop x hx
        exact ⟨i, by omega, by omega⟩
theorem stable (j : ℕ) (hj : pr.n ≤ j) (b : ℕ) (hb : b < pr.n) :
    g pr u X sig p ans (j+1) b = g pr u X sig p ans j b := by
  by_contra hne
  have hlt : g pr u X sig p ans (j+1) b < g pr u X sig p ans j b :=
    lt_of_le_of_ne (g_succ_le pr u X sig p ans j b hb) hne
  obtain ⟨T, hT, hcard, -, -⟩ := chain pr u X sig p ans j b hb hlt
  have := Finset.card_le_card hT
  simp at this; omega
theorem realize (k : ℕ) : ∀ b, b < pr.n → g pr u X sig p ans k b = g pr u X sig p ans 0 b ∨
    ∃ a, a < pr.n ∧ exch pr u sig ans a b = true ∧ ∃ j < k,
      g pr u X sig p ans k b = g pr u X sig p ans j a + wEx pr sig p a b := by
  induction k with
  | zero => intro b _; left; rfl
  | succ k ih =>
    intro b hb
    have hc := fm_cases (Lin pr u X sig p ans k b) (g pr u X sig p ans k b)
    rw [← g_succ pr u X sig p ans k b hb] at hc
    rcases hc with hc | hc
    · rw [hc]
      rcases ih b hb with h | ⟨a, ha, hab, j, hj, h⟩
      · left; exact h
      · right; exact ⟨a, ha, hab, j, by omega, h⟩
    · obtain ⟨a, ha, hab, hval⟩ := (mem_Lin pr u X sig p ans k b _).1 hc
      right; exact ⟨a, ha, hab, k, by omega, hval.symm⟩
theorem mem_Tm (k y : ℕ) : y ∈ Tm pr u X sig p ans k ↔
    ∃ a, a < pr.n ∧ ∃ i, i ≤ pr.m ∧ free pr u X sig ans a i = true ∧
      g pr u X sig p ans k a + wFr pr p a i = y := by
  simp only [Tm, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ha, i, ⟨hi, hf⟩, rfl⟩; exact ⟨a, ha, i, by omega, hf, rfl⟩
  · rintro ⟨a, ha, i, hi, hf, rfl⟩; exact ⟨a, ha, i, ⟨by omega, hf⟩, rfl⟩
theorem D_le_mem (k a i : ℕ) (ha : a < pr.n) (hi : i ≤ pr.m) (hf : free pr u X sig ans a i = true) :
    (S pr u X sig p ans (k+1)).2 ≤ g pr u X sig p ans k a + wFr pr p a i := by
  rw [D_succ]; exact fm_le_mem _ _ _ ((mem_Tm pr u X sig p ans k _).2 ⟨a, ha, i, hi, hf, rfl⟩)
theorem D_realize (k : ℕ) : (S pr u X sig p ans k).2 = infD pr p ∨
    ∃ a, a < pr.n ∧ ∃ i, i ≤ pr.m ∧ free pr u X sig ans a i = true ∧ ∃ j < k,
      (S pr u X sig p ans k).2 = g pr u X sig p ans j a + wFr pr p a i := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    have hc := fm_cases (Tm pr u X sig p ans k) (S pr u X sig p ans k).2
    rw [← D_succ] at hc
    rcases hc with hc | hc
    · rw [hc]
      rcases ih with h | ⟨a, ha, i, hi, hf, j, hj, h⟩
      · left; exact h
      · right; exact ⟨a, ha, i, hi, hf, j, by omega, h⟩
    · obtain ⟨a, ha, i, hi, hf, hval⟩ := (mem_Tm pr u X sig p ans k _).1 hc
      right; exact ⟨a, ha, i, hi, hf, k, by omega, hval.symm⟩
theorem D_le_init (k : ℕ) : (S pr u X sig p ans k).2 ≤ infD pr p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [D_succ]; exact (fm_le_init _ _).trans ih
theorem free_u (hsu : sat pr.m sig u = pr.m + 1) : free pr u X sig ans u pr.m = true := by
  unfold free; simp [hsu]
theorem wFr_u_lt : wFr pr p u pr.m < infD pr p := by
  have h1 : rcFr pr p u pr.m ≤ big pr := by
    unfold rcFr dget; simp
  have h2 : K2 pr * rcFr pr p u pr.m ≤ K2 pr * (p.sum + big pr) :=
    Nat.mul_le_mul_left _ (h1.trans (Nat.le_add_left _ _))
  have h3 : K2 pr * (p.sum + big pr) + 1 ≤ (pr.n + 2) * (K2 pr * (p.sum + big pr) + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold wFr infD; omega
end
end BFx
end FacilityIncompatibilities.UniformMatroid.LS
namespace FacilityIncompatibilities.UniformMatroid.LS
open BFx
theorem bf_spec (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (hu : u < pr.n) (hsu : sat pr.m sig u = pr.m + 1) :
    let r := bf pr u X sig p ans
    r.1.length = pr.n ∧
    (∀ b < pr.n, r.1.getD b 0 ≤ infD pr p) ∧ r.2 < infD pr p ∧
    r.1.getD u 0 = 0 ∧
    (∀ a < pr.n, ∀ b < pr.n, exch pr u sig ans a b = true →
      r.1.getD b 0 ≤ r.1.getD a 0 + wEx pr sig p a b) ∧
    (∀ a < pr.n, ∀ i ≤ pr.m, free pr u X sig ans a i = true →
      r.2 ≤ r.1.getD a 0 + wFr pr p a i) ∧
    (∀ b < pr.n, r.1.getD b 0 < infD pr p → b ≠ u →
      ∃ a < pr.n, exch pr u sig ans a b = true ∧ r.1.getD a 0 + wEx pr sig p a b = r.1.getD b 0) ∧
    (∃ a < pr.n, ∃ i ≤ pr.m, free pr u X sig ans a i = true ∧ r.1.getD a 0 + wFr pr p a i = r.2) := by
  have hbf : bf pr u X sig p ans = S pr u X sig p ans (pr.n + 2) := rfl
  dsimp only
  rw [hbf]
  have hG : ∀ b, (S pr u X sig p ans (pr.n + 2)).1.getD b 0 = g pr u X sig p ans (pr.n + 2) b :=
    fun b => rfl
  simp only [hG]
  have hst : ∀ a, a < pr.n → g pr u X sig p ans (pr.n + 2) a = g pr u X sig p ans (pr.n + 1) a :=
    fun a ha => stable pr u X sig p ans (pr.n + 1) (by omega) a ha
  have hle0 : ∀ b, b < pr.n → g pr u X sig p ans (pr.n + 2) b ≤ g pr u X sig p ans 0 b :=
    fun b hb => g_anti pr u X sig p ans b hb 0 _ (by omega)
  have hu0 : g pr u X sig p ans (pr.n + 2) u = 0 := by
    have := hle0 u hu; rw [g_zero pr u X sig p ans u hu, if_pos rfl] at this; omega
  have hu1 : g pr u X sig p ans (pr.n + 1) u = 0 := by rw [← hst u hu]; exact hu0
  have hfix : ∀ a < pr.n, ∀ i ≤ pr.m, free pr u X sig ans a i = true →
      (S pr u X sig p ans (pr.n + 2)).2 ≤ g pr u X sig p ans (pr.n + 2) a + wFr pr p a i := by
    intro a ha i hi hf
    rw [hst a ha]; exact D_le_mem pr u X sig p ans (pr.n + 1) a i ha hi hf
  have hDlt : (S pr u X sig p ans (pr.n + 2)).2 < infD pr p := by
    have := hfix u hu pr.m le_rfl (free_u pr u X sig ans hsu)
    have h2 := wFr_u_lt pr u p
    omega
  have hexfix : ∀ a < pr.n, ∀ b < pr.n, exch pr u sig ans a b = true →
      g pr u X sig p ans (pr.n + 2) b ≤ g pr u X sig p ans (pr.n + 2) a + wEx pr sig p a b := by
    intro a ha b hb hab
    rw [hst a ha]; exact g_le_arc pr u X sig p ans (pr.n + 1) a b ha hb hab
  refine ⟨len pr u X sig p ans _, ?_, hDlt, hu0, hexfix, hfix, ?_, ?_⟩
  · intro b hb
    have := hle0 b hb
    rw [g_zero pr u X sig p ans b hb] at this
    split_ifs at this <;> omega
  · intro b hb hlt hbu
    rcases realize pr u X sig p ans (pr.n + 2) b hb with h | ⟨a, ha, hab, j, hj, h⟩
    · rw [h, g_zero pr u X sig p ans b hb, if_neg hbu] at hlt; omega
    · refine ⟨a, ha, hab, ?_⟩
      have h1 := g_anti pr u X sig p ans a ha j (pr.n + 2) (by omega)
      have h2 := hexfix a ha b hb hab
      omega
  · rcases D_realize pr u X sig p ans (pr.n + 2) with h | ⟨a, ha, i, hi, hf, j, hj, h⟩
    · omega
    · refine ⟨a, ha, i, hi, hf, ?_⟩
      have h1 := g_anti pr u X sig p ans a ha j (pr.n + 2) (by omega)
      have h2 := hfix a ha i hi hf
      omega
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (hu : u < pr.n) (hsu : sat pr.m sig u = pr.m + 1) :
    let r := bf pr u X sig p ans
    r.1.length = pr.n ∧
    (∀ b < pr.n, r.1.getD b 0 ≤ infD pr p) ∧ r.2 < infD pr p ∧
    r.1.getD u 0 = 0 ∧
    (∀ a < pr.n, ∀ b < pr.n, exch pr u sig ans a b = true →
      r.1.getD b 0 ≤ r.1.getD a 0 + wEx pr sig p a b) ∧
    (∀ a < pr.n, ∀ i ≤ pr.m, free pr u X sig ans a i = true →
      r.2 ≤ r.1.getD a 0 + wFr pr p a i) ∧
    (∀ b < pr.n, r.1.getD b 0 < infD pr p → b ≠ u →
      ∃ a < pr.n, exch pr u sig ans a b = true ∧ r.1.getD a 0 + wEx pr sig p a b = r.1.getD b 0) ∧
    (∃ a < pr.n, ∃ i ≤ pr.m, free pr u X sig ans a i = true ∧ r.1.getD a 0 + wFr pr p a i = r.2) := by
  apply FacilityIncompatibilities.UniformMatroid.LS.bf_spec <;> assumption
