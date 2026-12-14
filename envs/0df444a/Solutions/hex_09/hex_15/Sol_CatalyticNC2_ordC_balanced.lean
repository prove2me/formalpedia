-- Prove2me | solution 1 for CatalyticNC2.ordC_balanced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:42.538792+00:00
-- url     : https://prove2.me/submissions/47eb5af0-54da-47e6-95c3-e415c1060494

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Theorems.hex_4f.hex_77.Thm_CatalyticNC2_splitC_spec
import Theorems.hex_6d.hex_90.Thm_CatalyticNC2_ordC_rankC
import Theorems.hex_6a.hex_d6.Thm_CatalyticNC2_rankC_ordC
import Theorems.hex_9d.hex_bc.Thm_CatalyticNC2_mem_childArc_ordC
open CatalyticNC2

/-!
# The concrete listing `ordC` is a balanced system

Write `N = |S| = 2m+1` and `RE S = {x ∈ S | x+1 ∉ S}` (right ends); `S` is a union of at most
`k` intervals iff `|RE S| ≤ k`.  For an arc `A` (the elements whose position lies in a cyclic
window of length `m`) a right end `x` of `A` is a right end of `S` or a *crossing*
(`x ∈ A`, `x+1 ∈ S \ A`).  If `T ⊆ RE S` is disjoint from `A` and `K` contains all crossings,
then `|RE A| ≤ |RE S| - |T| + |K|`.

* Sorted listing: at most one crossing `x0` (the last position of the window).  If
  `|RE S| ≤ 63` this is enough.  If `S` has no interval of length `m+3`, the first right end
  `z ≥ x0` of `S` lies outside the window.
* Split listing (`|RE S| = 64` and a long interval `C = [p,r)`): `g` is at position `m+1`,
  `M = max D` at position `n1+d-1`, `r-1` at position `2m`; all three are right ends of `S`.
  Crossings are of type L (window ends at `x`) or Q (`x = q-1`), and window arithmetic gives
  enough right ends of `S` outside the arc in each case.
-/

namespace CatalyticNC2.Sol_ordC_balanced

/-- Right ends of `S`. -/
def RE (S : Finset ℕ) : Finset ℕ := S.filter (fun x => x + 1 ∉ S)

theorem mem_RE {S : Finset ℕ} {x : ℕ} : x ∈ RE S ↔ x ∈ S ∧ x + 1 ∉ S := by
  unfold RE; exact Finset.mem_filter

theorem card_RE_le_of_isUnion {k : ℕ} {S : Finset ℕ} (h : IsUnionOfIntervals k S) :
    (RE S).card ≤ k := by
  classical
  obtain ⟨I, hI⟩ := h
  have hsub : RE S ⊆ (Finset.univ : Finset (Fin k)).image (fun j => (I j).2 - 1) := by
    intro x hx
    rw [mem_RE] at hx
    obtain ⟨hxS, hx1⟩ := hx
    rw [hI] at hxS hx1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, not_exists,
      not_and, not_lt] at hxS hx1
    obtain ⟨j, hj1, hj2⟩ := hxS
    have := hx1 j (by omega)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, by omega⟩
  calc (RE S).card ≤ ((Finset.univ : Finset (Fin k)).image (fun j => (I j).2 - 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

theorem exists_run {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∃ e, x ≤ e ∧ e ∈ RE S ∧ ∀ y, x ≤ y → y ≤ e → y ∈ S := by
  classical
  have hP : ∃ y, x ≤ y ∧ y + 1 ∉ S := by
    refine ⟨x + S.sup id, by omega, fun h => ?_⟩
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  have hall : ∀ y, x ≤ y → y ≤ Nat.find hP → y ∈ S := by
    intro y hxy
    induction y, hxy using Nat.le_induction with
    | base => intro _; exact hx
    | succ y hxy ih =>
      intro hy
      have hyS := ih (by omega)
      by_contra hcon
      have := Nat.find_min' hP ⟨hxy, hcon⟩
      omega
  exact ⟨Nat.find hP, (Nat.find_spec hP).1,
    mem_RE.2 ⟨hall _ (Nat.find_spec hP).1 le_rfl, (Nat.find_spec hP).2⟩, hall⟩

theorem isUnion_of_card_RE_le {k : ℕ} {S : Finset ℕ} (h : (RE S).card ≤ k) :
    IsUnionOfIntervals k S := by
  classical
  have hst : ∀ e, ∃ a, ∀ y, a ≤ y → y ≤ e → y ∈ S := fun e => ⟨e + 1, fun y h1 h2 => by omega⟩
  have hl : (RE S).toList.length = (RE S).card := Finset.length_toList _
  refine ⟨fun j => if hj : j.1 < (RE S).toList.length then
      (Nat.find (hst ((RE S).toList[j.1])), (RE S).toList[j.1] + 1) else (0, 0), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico]
  constructor
  · intro hx
    obtain ⟨e, hxe, he, hrun⟩ := exists_run hx
    have hel : e ∈ (RE S).toList := Finset.mem_toList.2 he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hel
    refine ⟨⟨j, by omega⟩, ?_⟩
    have h1 : Nat.find (hst e) ≤ x := Nat.find_min' (hst e) hrun
    simp only [hj, dite_true, hje]
    omega
  · rintro ⟨j, hj⟩
    by_cases hjl : j.1 < (RE S).toList.length
    · simp only [hjl, dite_true] at hj
      exact Nat.find_spec (hst ((RE S).toList[j.1])) x hj.1 (by omega)
    · simp only [hjl, dite_false] at hj
      omega

/-- Exchange count: right ends of a subset `A` of `X`. -/
theorem card_RE_le_exchange {X A T K : Finset ℕ} {c : ℕ} (hA : A ⊆ X) (hT : T ⊆ RE X)
    (hTA : ∀ t ∈ T, t ∉ A) (hK : ∀ x ∈ A, x + 1 ∈ X → x + 1 ∉ A → x ∈ K)
    (hc : K.card ≤ T.card + c) : (RE A).card ≤ (RE X).card + c := by
  classical
  have hsub : RE A ⊆ (RE X \ T) ∪ K := by
    intro x hx
    rw [mem_RE] at hx
    by_cases h1 : x + 1 ∈ X
    · exact Finset.mem_union_right _ (hK x hx.1 h1 hx.2)
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.2 ⟨mem_RE.2 ⟨hA hx.1, h1⟩, fun ht => hTA x ht hx.1⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (RE X \ T) K
  have h3 := Finset.card_sdiff_add_card_eq_card hT
  omega

/-! ### Rank -/

/-- Rank of `x` in `D`. -/
def rk (D : Finset ℕ) (x : ℕ) : ℕ := (D.filter (· < x)).card

theorem rk_lt_rk {D : Finset ℕ} {x y : ℕ} (hx : x ∈ D) (hxy : x < y) : rk D x < rk D y := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  · have := h (Finset.mem_filter.2 ⟨hx, hxy⟩)
    rw [Finset.mem_filter] at this; omega

theorem rk_le_card (D : Finset ℕ) (x : ℕ) : rk D x ≤ D.card := Finset.card_filter_le _ _

theorem rk_lt_card {D : Finset ℕ} {x : ℕ} (hx : x ∈ D) : rk D x < D.card :=
  lt_of_lt_of_le (rk_lt_rk hx (Nat.lt_succ_self x)) (rk_le_card D (x + 1))

theorem rk_inj {D : Finset ℕ} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (h : rk D x = rk D y) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := rk_lt_rk hx hlt; omega
  · exact heq
  · have := rk_lt_rk hy hgt; omega

theorem rk_succ {D : Finset ℕ} {x : ℕ} (hx : x ∈ D) : rk D (x + 1) = rk D x + 1 := by
  classical
  unfold rk
  have : D.filter (· < x + 1) = insert x (D.filter (· < x)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : z = x
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h | ⟨h1, h2⟩)
      · subst h; exact ⟨hx, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [this, Finset.card_insert_of_notMem (by simp)]

theorem rk_max {D : Finset ℕ} {M : ℕ} (hM : M ∈ D) (hmax : ∀ y ∈ D, y ≤ M) :
    rk D M + 1 = D.card := by
  rw [← rk_succ hM]; unfold rk
  rw [Finset.filter_true_of_mem]
  intro y hy; have := hmax y hy; omega

theorem rk_add {D : Finset ℕ} {x : ℕ} (i : ℕ) (h : ∀ y, x ≤ y → y < x + i → y ∈ D) :
    rk D (x + i) = rk D x + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := rk_succ (h (x + i) (by omega) (by omega))
    have h2 := ih (fun y h1 h2 => h y h1 (by omega))
    rw [← Nat.add_assoc, h1, h2]; omega

/-! ### Windows -/

/-- Position `j` lies in the cyclic window of length `m` starting at `s` (modulo `N`). -/
def Win (N s m j : ℕ) : Prop := (s ≤ j ∧ j < s + m) ∨ j + N < s + m

instance (N s m j : ℕ) : Decidable (Win N s m j) := by unfold Win; infer_instance

theorem window_iff {N s len j : ℕ} (hs : s < N) (hj : j < N) (hlen : len ≤ N) :
    (∃ i < len, (s + i) % N = j) ↔ Win N s len j := by
  unfold Win
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases h1 : s + i < N
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : (s + i) % N = s + i - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨j - s, by omega, by rw [show s + (j - s) = j by omega, Nat.mod_eq_of_lt hj]⟩
    · refine ⟨j + N - s, by omega, ?_⟩
      rw [show s + (j + N - s) = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem arith_same {N s m j j' : ℕ} (hN : N = 2 * m + 1) (hs : s < N)
    (h1 : Win N s m j) (h2 : ¬ Win N s m (j + 1)) (h3 : j + 1 < N)
    (h1' : Win N s m j') (h2' : ¬ Win N s m (j' + 1)) (h3' : j' + 1 < N) : j = j' := by
  unfold Win at h1 h2 h1' h2'; omega

theorem arith_sorted {N s m j δ : ℕ} (hN : N = 2 * m + 1) (hs : s < N)
    (h1 : Win N s m j) (h2 : ¬ Win N s m (j + 1)) (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ m + 1)
    (hlt : j + δ < N) : ¬ Win N s m (j + δ) := by
  unfold Win at h1 h2 ⊢; omega

theorem arith_L {N s m j : ℕ} (hN : N = 2 * m + 1) (hs : s < N)
    (h1 : Win N s m j) (h2 : ¬ Win N s m (j + 1)) (h3 : j + 1 < N) :
    ¬ Win N s m (m + 1) ∨ ¬ Win N s m (2 * m) := by
  unfold Win at h1 h2 ⊢; omega

theorem arith_Q {N s m n1 d : ℕ} (hN : N = 2 * m + 1) (hs : s < N)
    (ha : 1 ≤ n1) (hb : m + 3 ≤ n1 + d) (hc : n1 + d ≤ 2 * m)
    (hq1 : Win N s m (n1 - 1)) (hq : ¬ Win N s m (n1 + d)) :
    ¬ Win N s m (2 * m) ∨ ¬ Win N s m (n1 + d - 1) := by
  unfold Win at hq1 hq ⊢; omega

theorem arith_LQ {N s m n1 d j : ℕ} (hN : N = 2 * m + 1) (hs : s < N)
    (ha : 1 ≤ n1) (hb : m + 3 ≤ n1 + d) (hc : n1 + d ≤ 2 * m)
    (h1 : Win N s m j) (h2 : ¬ Win N s m (j + 1)) (h3 : j + 1 < N)
    (hblk : j + 1 < n1 ∨ (n1 ≤ j ∧ j + 1 < n1 + d) ∨ n1 + d ≤ j)
    (hq1 : Win N s m (n1 - 1)) (hq : ¬ Win N s m (n1 + d)) :
    ¬ Win N s m (n1 + d - 1) ∧ (¬ Win N s m (m + 1) ∨ ¬ Win N s m (2 * m)) := by
  unfold Win at h1 h2 hq1 hq ⊢; omega

/-- The arc as a subset of `X`, described through the position function `f`. -/
def arcS (X : Finset ℕ) (f : ℕ → ℕ) (N s m : ℕ) : Finset ℕ :=
  X.filter (fun x => Win N s m (f x))

theorem mem_arcS {X : Finset ℕ} {f : ℕ → ℕ} {N s m x : ℕ} :
    x ∈ arcS X f N s m ↔ x ∈ X ∧ Win N s m (f x) := by
  unfold arcS; exact Finset.mem_filter

theorem arcS_subset (X : Finset ℕ) (f : ℕ → ℕ) (N s m : ℕ) : arcS X f N s m ⊆ X :=
  Finset.filter_subset _ _

/-! ### The sorted listing -/

theorem sorted_case (X : Finset ℕ) (m : ℕ) (hN : X.card = 2 * m + 1)
    (hRE : (RE X).card ≤ 64)
    (h : (RE X).card ≤ 63 ∨ ∀ a, ¬ Finset.Ico a (a + m + 3) ⊆ X) (s : ℕ) (hs : s < X.card) :
    (RE (arcS X (rk X) X.card s m)).card ≤ 64 := by
  classical
  have hAX := arcS_subset X (rk X) X.card s m
  by_cases hL : ∃ x0 ∈ arcS X (rk X) X.card s m, x0 + 1 ∈ X ∧ x0 + 1 ∉ arcS X (rk X) X.card s m
  · obtain ⟨x0, hx0A, hx0X, hx0nA⟩ := hL
    have hx0 := mem_arcS.1 hx0A
    have hW1 : ¬ Win X.card s m (rk X x0 + 1) := by
      rw [← rk_succ hx0.1]; exact fun hw => hx0nA (mem_arcS.2 ⟨hx0X, hw⟩)
    have hlt1 : rk X x0 + 1 < X.card := by rw [← rk_succ hx0.1]; exact rk_lt_card hx0X
    have hK : ∀ x ∈ arcS X (rk X) X.card s m, x + 1 ∈ X → x + 1 ∉ arcS X (rk X) X.card s m →
        x ∈ ({x0} : Finset ℕ) := by
      intro x hxA hx1 hx1A
      have hx := mem_arcS.1 hxA
      have hW1' : ¬ Win X.card s m (rk X x + 1) := by
        rw [← rk_succ hx.1]; exact fun hw => hx1A (mem_arcS.2 ⟨hx1, hw⟩)
      have hlt1' : rk X x + 1 < X.card := by rw [← rk_succ hx.1]; exact rk_lt_card hx1
      rw [Finset.mem_singleton]
      exact rk_inj hx.1 hx0.1 (arith_same hN hs hx.2 hW1' hlt1' hx0.2 hW1 hlt1)
    rcases h with h63 | hnobig
    · have := card_RE_le_exchange (T := ∅) (c := 1) hAX (Finset.empty_subset _) (by simp) hK
        (by simp)
      omega
    · obtain ⟨z, hx0z, hzRE, hrun⟩ := exists_run hx0.1
      have hzne : z ≠ x0 := by rintro rfl; exact (mem_RE.1 hzRE).2 hx0X
      have hzle : z < x0 + m + 2 := by
        by_contra hcon
        refine hnobig x0 (fun y hy => ?_)
        rw [Finset.mem_Ico] at hy
        exact hrun y hy.1 (by omega)
      have hrkz : rk X z = rk X x0 + (z - x0) := by
        have := rk_add (D := X) (x := x0) (z - x0) (fun y h1 h2 => hrun y h1 (by omega))
        rwa [show x0 + (z - x0) = z by omega] at this
      have hzlt := rk_lt_card (mem_RE.1 hzRE).1
      have hznA : z ∉ arcS X (rk X) X.card s m := by
        intro hzA
        have hw := (mem_arcS.1 hzA).2
        rw [hrkz] at hw
        exact arith_sorted hN hs hx0.2 hW1 (by omega) (by omega) (by omega) hw
      have := card_RE_le_exchange (T := {z}) (c := 0) hAX (by simpa using hzRE)
        (by simpa using hznA) hK (by simp)
      omega
  · have hK : ∀ x ∈ arcS X (rk X) X.card s m, x + 1 ∈ X → x + 1 ∉ arcS X (rk X) X.card s m →
        x ∈ (∅ : Finset ℕ) := by
      intro x hxA hx1 hx1A
      exact absurd ⟨x, hxA, hx1, hx1A⟩ hL
    have := card_RE_le_exchange (T := ∅) (c := 0) hAX (Finset.empty_subset _) (by simp) hK
      (by simp)
    omega

/-! ### The split listing -/

/-- Complement of the block `[p, r)` in `X`. -/
def Dc (X : Finset ℕ) (p r : ℕ) : Finset ℕ := X \ Finset.Ico p r

theorem mem_Dc {X : Finset ℕ} {p r x : ℕ} : x ∈ Dc X p r ↔ x ∈ X ∧ ¬ (p ≤ x ∧ x < r) := by
  unfold Dc; rw [Finset.mem_sdiff, Finset.mem_Ico]

theorem card_eq {X : Finset ℕ} {p r : ℕ} (hC : Finset.Ico p r ⊆ X) :
    X.card = (r - p) + (Dc X p r).card := by
  have := Finset.card_sdiff_add_card_eq_card hC
  rw [Nat.card_Ico] at this
  unfold Dc; omega

/-- Position function of the listing `[p,q)`, then `X \ [p,r)` sorted, then `[q,r)`. -/
def idx (X : Finset ℕ) (p q r : ℕ) (x : ℕ) : ℕ :=
  if p ≤ x ∧ x < r then
    (if x < q then x - p else (q - p) + (Dc X p r).card + (x - q))
  else (q - p) + rk (Dc X p r) x

theorem idx_D {X : Finset ℕ} {p q r x : ℕ} (hx : x ∈ Dc X p r) :
    idx X p q r x = (q - p) + rk (Dc X p r) x := by
  unfold idx; rw [if_neg (mem_Dc.1 hx).2]

theorem idx_C1 {X : Finset ℕ} {p q r x : ℕ} (h1 : p ≤ x) (h2 : x < q) (h3 : x < r) :
    idx X p q r x = x - p := by
  unfold idx; rw [if_pos ⟨h1, h3⟩, if_pos h2]

theorem idx_C2 {X : Finset ℕ} {p q r x : ℕ} (h1 : p ≤ x) (h2 : q ≤ x) (h3 : x < r) :
    idx X p q r x = (q - p) + (Dc X p r).card + (x - q) := by
  unfold idx; rw [if_pos ⟨h1, h3⟩, if_neg (by omega)]

theorem idx_spec (X : Finset ℕ) (p q r : ℕ) {x : ℕ} (hx : x ∈ X) :
    (p ≤ x ∧ x < r ∧ x < q ∧ idx X p q r x = x - p) ∨
    (p ≤ x ∧ x < r ∧ q ≤ x ∧
      idx X p q r x = (q - p) + (Dc X p r).card + (x - q)) ∨
    ((x < p ∨ r ≤ x) ∧ x ∈ Dc X p r ∧
      idx X p q r x = (q - p) + rk (Dc X p r) x ∧
      rk (Dc X p r) x < (Dc X p r).card) := by
  by_cases h : p ≤ x ∧ x < r
  · by_cases h2 : x < q
    · exact Or.inl ⟨h.1, h.2, h2, idx_C1 h.1 h2 h.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2, by omega, idx_C2 h.1 (by omega) h.2⟩)
  · have hxD : x ∈ Dc X p r := mem_Dc.2 ⟨hx, h⟩
    exact Or.inr (Or.inr ⟨by omega, hxD, idx_D hxD, rk_lt_card hxD⟩)

theorem idx_lt {X : Finset ℕ} {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hC : Finset.Ico p r ⊆ X) {x : ℕ} (hx : x ∈ X) : idx X p q r x < X.card := by
  have hc := card_eq hC
  rcases idx_spec X p q r hx with h | h | h <;> omega

theorem idx_inj {X : Finset ℕ} {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) {x y : ℕ}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : idx X p q r x = idx X p q r y) : x = y := by
  rcases idx_spec X p q r hx with h | h | h <;> rcases idx_spec X p q r hy with h' | h' | h'
  all_goals first | omega | exact rk_inj h.2.1 h'.2.1 (by omega)

theorem cross {X : Finset ℕ} {p q r : ℕ} (hr : r ∉ X) (hp : ∀ x ∈ X, x + 1 ≠ p)
    {x : ℕ} (hx : x ∈ X) (hx1 : x + 1 ∈ X) (hq : x + 1 ≠ q) :
    idx X p q r (x + 1) = idx X p q r x + 1 ∧
      (idx X p q r x + 1 < q - p ∨
       (q - p ≤ idx X p q r x ∧ idx X p q r x + 1 < (q - p) + (Dc X p r).card) ∨
       (q - p) + (Dc X p r).card ≤ idx X p q r x) := by
  have h1 : x + 1 ≠ r := fun h => hr (h ▸ hx1)
  have h2 := hp x hx
  rcases idx_spec X p q r hx with h | h | h <;> rcases idx_spec X p q r hx1 with h' | h' | h'
  all_goals first | omega | (have := rk_succ h.2.1; omega)

theorem split_case' (X : Finset ℕ) (m : ℕ) (hN : X.card = 2 * m + 1)
    (hRE : (RE X).card ≤ 64) (p r g q : ℕ)
    (hr1 : p + m + 3 ≤ r) (hp1 : ∀ y, p ≤ y → y < r → y ∈ X) (hr2 : r ∉ X)
    (hpX : ∀ x ∈ X, x + 1 ≠ p)
    (hgRE : g ∈ RE (Dc X p r)) (hgex : ∃ y ∈ Dc X p r, g < y)
    (hq : q = p + (m + 1 - rk (Dc X p r) g)) (s : ℕ) (hs : s < X.card) :
    (RE (arcS X (idx X p q r) X.card s m)).card ≤ 64 := by
  classical
  have hC : Finset.Ico p r ⊆ X := fun y hy => by
    rw [Finset.mem_Ico] at hy; exact hp1 y hy.1 hy.2
  have hcard := card_eq hC
  have hREDX : RE (Dc X p r) ⊆ RE X := by
    intro x hx
    rw [mem_RE] at hx ⊢
    have hxD := mem_Dc.1 hx.1
    refine ⟨hxD.1, fun h1 => ?_⟩
    have hx1C : p ≤ x + 1 ∧ x + 1 < r := by
      by_contra hcon
      exact hx.2 (mem_Dc.2 ⟨h1, hcon⟩)
    have hxnC := hxD.2
    exact hpX x hxD.1 (by omega)
  have hDne : (Dc X p r).Nonempty := ⟨g, (mem_RE.1 hgRE).1⟩
  obtain ⟨M, hMD, hMmax⟩ : ∃ M, M ∈ Dc X p r ∧ ∀ y ∈ Dc X p r, y ≤ M :=
    ⟨(Dc X p r).max' hDne, Finset.max'_mem _ _, fun y hy => Finset.le_max' _ _ hy⟩
  have hMRE : M ∈ RE (Dc X p r) :=
    mem_RE.2 ⟨hMD, fun h => by have := hMmax _ h; omega⟩
  have hgD : g ∈ Dc X p r := (mem_RE.1 hgRE).1
  have hgltM : g < M := by
    obtain ⟨y, hy, hgy⟩ := hgex
    exact lt_of_lt_of_le hgy (hMmax y hy)
  have hgM : g ≠ M := ne_of_lt hgltM
  have hrkgM : rk (Dc X p r) g < rk (Dc X p r) M := rk_lt_rk hgD hgltM
  have hrkM : rk (Dc X p r) M + 1 = (Dc X p r).card := rk_max hMD hMmax
  have hpq : p ≤ q := by omega
  have hqr : q ≤ r := by omega
  have hAX := arcS_subset X (idx X p q r) X.card s m
  -- special elements and their positions
  have hqX : q ∈ X := hC (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have hr1X : r - 1 ∈ X := hC (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have hr1RE : r - 1 ∈ RE X :=
    mem_RE.2 ⟨hr1X, by rw [show r - 1 + 1 = r by omega]; exact hr2⟩
  have hMREX := hREDX hMRE
  have hgREX := hREDX hgRE
  have hMr : M ≠ r - 1 := by
    intro h; have := (mem_Dc.1 hMD).2; omega
  have iM : idx X p q r M = (q - p) + (Dc X p r).card - 1 := by
    rw [idx_D hMD]; omega
  have ig : idx X p q r g = m + 1 := by
    rw [idx_D hgD]; omega
  have ir : idx X p q r (r - 1) = 2 * m := by
    rw [idx_C2 (by omega) (by omega) (by omega)]; omega
  have iq1 : idx X p q r (q - 1) = (q - p) - 1 := by
    rw [idx_C1 (by omega) (by omega) (by omega)]; omega
  have iq : idx X p q r q = (q - p) + (Dc X p r).card := by
    rw [idx_C2 (by omega) le_rfl (by omega)]; omega
  have sa : 1 ≤ q - p := by omega
  have sb : m + 3 ≤ (q - p) + (Dc X p r).card := by omega
  have sc : (q - p) + (Dc X p r).card ≤ 2 * m := by omega
  have nA : ∀ t, ¬ Win X.card s m (idx X p q r t) → t ∉ arcS X (idx X p q r) X.card s m :=
    fun t hw ht => hw (mem_arcS.1 ht).2
  -- crossings of type L
  have hcr : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
      x + 1 ∉ arcS X (idx X p q r) X.card s m → x + 1 ≠ q →
      Win X.card s m (idx X p q r x) ∧ ¬ Win X.card s m (idx X p q r x + 1) ∧
      idx X p q r x + 1 < X.card ∧
      (idx X p q r x + 1 < q - p ∨
       (q - p ≤ idx X p q r x ∧ idx X p q r x + 1 < (q - p) + (Dc X p r).card) ∨
       (q - p) + (Dc X p r).card ≤ idx X p q r x) := by
    intro x hxA hx1 hx1A hxq
    have hx := mem_arcS.1 hxA
    obtain ⟨e1, e2⟩ := cross hr2 hpX hx.1 hx1 hxq
    have hlt := idx_lt hpq hqr hC hx1
    refine ⟨hx.2, ?_, by omega, e2⟩
    rw [← e1]; exact fun hw => hx1A (mem_arcS.2 ⟨hx1, hw⟩)
  by_cases hL : ∃ x0 ∈ arcS X (idx X p q r) X.card s m, x0 + 1 ∈ X ∧
      x0 + 1 ∉ arcS X (idx X p q r) X.card s m ∧ x0 + 1 ≠ q
  · obtain ⟨x0, hx0A, hx0X, hx0nA, hx0q⟩ := hL
    obtain ⟨hW0, hW1, hlt0, hblk⟩ := hcr x0 hx0A hx0X hx0nA hx0q
    have hsame : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
        x + 1 ∉ arcS X (idx X p q r) X.card s m → x + 1 ≠ q → x = x0 := by
      intro x hxA hx1 hx1A hxq
      obtain ⟨hW, hW', hlt, _⟩ := hcr x hxA hx1 hx1A hxq
      exact idx_inj hpq hqr (hAX hxA) (hAX hx0A) (arith_same hN hs hW hW' hlt hW0 hW1 hlt0)
    by_cases hQ : q - 1 ∈ arcS X (idx X p q r) X.card s m ∧
        q ∉ arcS X (idx X p q r) X.card s m
    · -- both crossings
      have hWq1 : Win X.card s m ((q - p) - 1) := by
        rw [← iq1]; exact (mem_arcS.1 hQ.1).2
      have hWq : ¬ Win X.card s m ((q - p) + (Dc X p r).card) := by
        rw [← iq]; exact fun hw => hQ.2 (mem_arcS.2 ⟨hqX, hw⟩)
      have hK : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
          x + 1 ∉ arcS X (idx X p q r) X.card s m → x ∈ ({x0, q - 1} : Finset ℕ) := by
        intro x hxA hx1 hx1A
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxq : x + 1 = q
        · right; omega
        · left; exact hsame x hxA hx1 hx1A hxq
      obtain ⟨hMw, hsel⟩ := arith_LQ hN hs sa sb sc hW0 hW1 hlt0 hblk hWq1 hWq
      rw [← iM] at hMw
      rcases hsel with hgw | hrw
      · rw [← ig] at hgw
        have := card_RE_le_exchange (T := {M, g}) (K := {x0, q - 1}) (c := 0) hAX
          (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            exacts [hMREX, hgREX])
          (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            exacts [nA _ hMw, nA _ hgw])
          hK
          (by rw [Finset.card_pair (Ne.symm hgM)]; exact Finset.card_le_two)
        omega
      · rw [← ir] at hrw
        have := card_RE_le_exchange (T := {M, r - 1}) (K := {x0, q - 1}) (c := 0) hAX
          (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            exacts [hMREX, hr1RE])
          (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            exacts [nA _ hMw, nA _ hrw])
          hK
          (by rw [Finset.card_pair hMr]; exact Finset.card_le_two)
        omega
    · -- only an L crossing
      have hK : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
          x + 1 ∉ arcS X (idx X p q r) X.card s m → x ∈ ({x0} : Finset ℕ) := by
        intro x hxA hx1 hx1A
        rw [Finset.mem_singleton]
        by_cases hxq : x + 1 = q
        · exfalso
          apply hQ
          have hx : x = q - 1 := by omega
          subst hx
          exact ⟨hxA, by rwa [hxq] at hx1A⟩
        · exact hsame x hxA hx1 hx1A hxq
      rcases arith_L hN hs hW0 hW1 hlt0 with hgw | hrw
      · rw [← ig] at hgw
        have := card_RE_le_exchange (T := {g}) (K := {x0}) (c := 0) hAX
          (by simpa using hgREX) (by simpa using nA _ hgw) hK (by simp)
        omega
      · rw [← ir] at hrw
        have := card_RE_le_exchange (T := {r - 1}) (K := {x0}) (c := 0) hAX
          (by simpa using hr1RE) (by simpa using nA _ hrw) hK (by simp)
        omega
  · by_cases hQ : q - 1 ∈ arcS X (idx X p q r) X.card s m ∧
        q ∉ arcS X (idx X p q r) X.card s m
    · -- only the Q crossing
      have hWq1 : Win X.card s m ((q - p) - 1) := by
        rw [← iq1]; exact (mem_arcS.1 hQ.1).2
      have hWq : ¬ Win X.card s m ((q - p) + (Dc X p r).card) := by
        rw [← iq]; exact fun hw => hQ.2 (mem_arcS.2 ⟨hqX, hw⟩)
      have hK : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
          x + 1 ∉ arcS X (idx X p q r) X.card s m → x ∈ ({q - 1} : Finset ℕ) := by
        intro x hxA hx1 hx1A
        rw [Finset.mem_singleton]
        by_cases hxq : x + 1 = q
        · omega
        · exact absurd ⟨x, hxA, hx1, hx1A, hxq⟩ hL
      rcases arith_Q hN hs sa sb sc hWq1 hWq with hrw | hMw
      · rw [← ir] at hrw
        have := card_RE_le_exchange (T := {r - 1}) (K := {q - 1}) (c := 0) hAX
          (by simpa using hr1RE) (by simpa using nA _ hrw) hK (by simp)
        omega
      · rw [← iM] at hMw
        have := card_RE_le_exchange (T := {M}) (K := {q - 1}) (c := 0) hAX
          (by simpa using hMREX) (by simpa using nA _ hMw) hK (by simp)
        omega
    · -- no crossing
      have hK : ∀ x ∈ arcS X (idx X p q r) X.card s m, x + 1 ∈ X →
          x + 1 ∉ arcS X (idx X p q r) X.card s m → x ∈ (∅ : Finset ℕ) := by
        intro x hxA hx1 hx1A
        exfalso
        by_cases hxq : x + 1 = q
        · apply hQ
          have hx : x = q - 1 := by omega
          subst hx
          exact ⟨hxA, by rwa [hxq] at hx1A⟩
        · exact hL ⟨x, hxA, hx1, hx1A, hxq⟩
      have := card_RE_le_exchange (T := ∅) (c := 0) hAX (Finset.empty_subset _) (by simp) hK
        (by simp)
      omega


/-! ### The concrete position function `rankN` -/

theorem rankN_split (S : Finset ℕ) (h : useSplit S) :
    rankN S = idx S (splitP S) (splitQ S) (splitR S) := by
  funext x
  unfold rankN
  rw [if_pos h]
  unfold splitRank idx Dc splitD splitQ rk rankIn
  simp only [Nat.add_sub_cancel_left]

theorem rankN_sorted (S : Finset ℕ) (h : ¬ useSplit S) : rankN S = rk S := by
  funext x
  unfold rankN
  rw [if_neg h]
  rfl

/-- Every arc of the concrete listing has at most 64 right ends. -/
theorem keyN (S : Finset ℕ) (m : ℕ) (hN : S.card = 2 * m + 1) (hRE : (RE S).card ≤ 64)
    (s : ℕ) (hs : s < S.card) : (RE (arcS S (rankN S) S.card s m)).card ≤ 64 := by
  have hm : halfCard S = m := by unfold halfCard; omega
  by_cases h : useSplit S
  · obtain ⟨h1, h2, h3, h4, -, h6, -, h8⟩ := splitC_spec S h
    rw [hm] at h1
    rw [rankN_split S h]
    exact split_case' S m hN hRE (splitP S) (splitR S) (splitG S) (splitQ S) h1 h2 h3 h4 h6 h8
      (by unfold splitQ splitN1; rw [hm]; rfl) s hs
  · rw [rankN_sorted S h]
    refine sorted_case S m hN hRE ?_ s hs
    by_cases h63 : (RE S).card ≤ 63
    · exact Or.inl h63
    · right
      intro a ha
      apply h
      refine ⟨?_, ⟨a, ?_⟩⟩
      · show (RE S).card = 64
        omega
      · unfold longStarts
        rw [Finset.mem_filter, hm]
        exact ⟨ha (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), ha⟩

theorem win_iff {N s k r : ℕ} (hs : s < N) (hr : r < N) (hk : k ≤ N) :
    Win N s k r ↔ (r + N - s) % N < k := by
  unfold Win
  by_cases h : s ≤ r
  · rw [show r + N - s = (r - s) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show r - s < N by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show r + N - s < N by omega)]
    omega

theorem pow_facts (j : ℕ) : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) ∧ 1 ≤ 2 ^ (j + 1) :=
  ⟨by rw [pow_succ 2 (j + 1)]; ring, Nat.one_le_two_pow⟩

end CatalyticNC2.Sol_ordC_balanced

open CatalyticNC2.Sol_ordC_balanced in
theorem solution (w : ℕ) (hw : 0 < w) : IsBalancedSystem (ordC w hw) := by
  intro j X hX
  obtain ⟨hp, hp1⟩ := pow_facts j
  have hc := hX.1
  have hN : 0 < X.card := by omega
  have hbij : Set.BijOn (ordC w hw X) (Finset.range X.card) X := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact Finset.mem_coe.2
        (rankC_ordC w hw j X hX i (Finset.mem_range.1 (Finset.mem_coe.1 hi))).1
    · intro i hi i' hi' he
      have h1 := (rankC_ordC w hw j X hX i (Finset.mem_range.1 (Finset.mem_coe.1 hi))).2
      have h2 := (rankC_ordC w hw j X hX i' (Finset.mem_range.1 (Finset.mem_coe.1 hi'))).2
      rw [← h1, ← h2, he]
    · intro x hx
      obtain ⟨h1, h2, -⟩ := ordC_rankC w hw j X hX x (Finset.mem_coe.1 hx)
      exact ⟨rankC X x, Finset.mem_coe.2 (Finset.mem_range.2 h1), h2⟩
  refine ⟨hbij, fun q => ⟨?_, ?_⟩⟩
  · unfold childArc
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' he
    have h1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have h2 := Finset.mem_range.1 (Finset.mem_coe.1 hi')
    have hm := hbij.injOn
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (q + 1 + i) hN)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (q + 1 + i') hN))) he
    have hm' : i ≡ i' [MOD X.card] := Nat.ModEq.add_left_cancel' (q + 1) hm
    unfold Nat.ModEq at hm'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm'
  · have hScard : (X.map Fin.valEmbedding).card = X.card := Finset.card_map _
    have hREle : (RE (X.map Fin.valEmbedding)).card ≤ 64 := card_RE_le_of_isUnion hX.2
    have hs : (q + 1) % X.card < X.card := Nat.mod_lt _ hN
    have he : (childArc (ordC w hw X) X.card (2 ^ (j + 1) - 1) q).map Fin.valEmbedding =
        arcS (X.map Fin.valEmbedding) (rankN (X.map Fin.valEmbedding))
          (X.map Fin.valEmbedding).card ((q + 1) % X.card) (2 ^ (j + 1) - 1) := by
      ext y
      rw [Finset.mem_map, mem_arcS, hScard]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_childArc_ordC w hw j X hX q x] at hx
        exact ⟨Finset.mem_map_of_mem _ hx.1,
          (win_iff hs (ordC_rankC w hw j X hX x hx.1).1 (by omega)).2 hx.2⟩
      · rintro ⟨hy, hwin⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
        refine ⟨x, ?_, rfl⟩
        rw [mem_childArc_ordC w hw j X hX q x]
        exact ⟨hx, (win_iff hs (ordC_rankC w hw j X hX x hx).1 (by omega)).1 hwin⟩
    rw [he]
    apply isUnion_of_card_RE_le
    exact keyN _ (2 ^ (j + 1) - 1) (by omega) hREle _ (by omega)
