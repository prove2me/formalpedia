-- Prove2me | solution 2 for CirclePackingConstants.thirty_six_unit_square_close_pair
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:34:08.119127+00:00
-- url     : https://prove2.me/submissions/ac10816b-7335-4656-8d7f-11251bfe2433
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Definitions.hex_6c.hex_b6.Def_CirclePacking36CenteredStripes
import Theorems.hex_0b.hex_b2.Thm_CirclePackingConstants_thirty_six_centered_stripe_certificate


set_option autoImplicit false

namespace CirclePackingConstants

private theorem expand_coordinate {ι : Type} [Fintype ι]
    (i0 i1 : ι) (hne : i1 ≠ i0) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∃ v : ι → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
      ∀ i j, (u i - u j) ^ 2 ≤ (v i - v j) ^ 2 := by
  classical
  obtain ⟨lo, -, hlo⟩ := Finset.exists_min_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  obtain ⟨hi, -, hhi⟩ := Finset.exists_max_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  have lower (i : ι) : u lo ≤ u i := hlo i (Finset.mem_univ _)
  have upper (i : ι) : u i ≤ u hi := hhi i (Finset.mem_univ _)
  by_cases heq : u hi = u lo
  · let v (i : ι) : ℝ := if i = i0 then 0 else 1
    refine ⟨v, fun i => ?_, ⟨i0, by simp [v]⟩, ⟨i1, by simp [v, hne]⟩, fun i j => ?_⟩
    · by_cases h : i = i0 <;> simp [v, h]
    · have hu_i : u i = u lo := le_antisymm (heq ▸ upper i) (lower i)
      have hu_j : u j = u lo := le_antisymm (heq ▸ upper j) (lower j)
      rw [hu_i, hu_j, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  · let width := u hi - u lo
    have hwidth : 0 < width := sub_pos.mpr (lt_of_le_of_ne (upper lo) (Ne.symm heq))
    have hwidth' : width ≤ 1 := by dsimp [width]; linarith [(hu hi).2, (hu lo).1]
    let v (i : ι) : ℝ := (u i - u lo) / width
    refine ⟨v, fun i => ⟨div_nonneg (sub_nonneg.mpr (lower i)) hwidth.le, ?_⟩,
      ⟨lo, by simp [v]⟩, ⟨hi, div_self (ne_of_gt hwidth)⟩, fun i j => ?_⟩
    · exact (div_le_one hwidth).mpr (sub_le_sub_right (upper i) _)
    · have habs : |u i - u j| ≤ |v i - v j| := by
        dsimp [v]
        rw [← sub_div]
        have hs : u i - u lo - (u j - u lo) = u i - u j := by ring
        rw [hs, abs_div, abs_of_pos hwidth, le_div_iff₀ hwidth]
        exact mul_le_of_le_one_right (abs_nonneg _) hwidth'
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - u j), abs_nonneg (v i - v j)]) habs

/-- Independent coordinate expansions produce a configuration touching all four sides. -/
theorem touch_four_sides (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  obtain ⟨x, hx, hx0, hx1, hd_x⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).1) (fun i => ⟨(hp i).1, (hp i).2.1⟩)
  obtain ⟨y, hy, hy0, hy1, hd_y⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).2) (fun i => (hp i).2.2)
  exact ⟨fun i => (x i, y i), fun i => ⟨(hx i).1, (hx i).2, hy i⟩,
    hx0, hx1, hy0, hy1, fun i j => add_le_add (hd_x i j) (hd_y i j)⟩

theorem thirty_six_touch_four_sides
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin 36 → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) :=
  touch_four_sides 36 (by decide) p hp

end CirclePackingConstants



set_option autoImplicit false

namespace CirclePackingConstants

private theorem split_gap {g v d : ℝ}
    (hg : 0 ≤ g) (hd : 0 ≤ d) (hsmall : d ≤ 1 / 13) (hv : |v| ≤ d)
    (hsep : 1 / 25 < g ^ 2 + v ^ 2) : 1 / 5 - d / 5 < g := by
  by_contra! h
  have hg2 : g ^ 2 ≤ (1 / 5 - d / 5) ^ 2 := sq_le_sq' (by linarith) h
  have hv2 : v ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
  nlinarith only [hg2, hv2, hsep, mul_nonneg hd (sub_nonneg.mpr hsmall), hd]

private theorem same_height_shear (u v : Fin 6 → ℝ) (L : ℝ)
    (hu0 : 0 ≤ u 0) (hu5 : u 5 ≤ 1) (hv0 : 0 ≤ v 0) (hv5 : v 5 ≤ 1)
    (hu : ∀ i : Fin 5, L < u i.succ - u i.castSucc)
    (hv : ∀ i : Fin 5, L < v i.succ - v i.castSucc) :
    ∀ j : Fin 6, |u j - v j| < 1 - 5 * L := by
  have hu0' : L < u 1 - u 0 := hu 0
  have hu1 : L < u 2 - u 1 := hu 1
  have hu2 : L < u 3 - u 2 := hu 2
  have hu3 : L < u 4 - u 3 := hu 3
  have hu4 : L < u 5 - u 4 := hu 4
  have hv0' : L < v 1 - v 0 := hv 0
  have hv1 : L < v 2 - v 1 := hv 1
  have hv2 : L < v 3 - v 2 := hv 2
  have hv3 : L < v 4 - v 3 := hv 3
  have hv4 : L < v 5 - v 4 := hv 4
  intro j
  fin_cases j
  all_goals
    first
    | change |u 0 - v 0| < 1 - 5 * L
    | change |u 1 - v 1| < 1 - 5 * L
    | change |u 2 - v 2| < 1 - 5 * L
    | change |u 3 - v 3| < 1 - 5 * L
    | change |u 4 - v 4| < 1 - 5 * L
    | change |u 5 - v 5| < 1 - 5 * L
    rw [abs_lt]
    constructor <;> linarith

/-- The local rigidity argument from ordered rows and columns with small vertical shear. -/
theorem thirty_six_close_pair_of_vertical_shear
    (p : Fin 6 → Fin 6 → Point)
    (hbox : ∀ a b, 0 ≤ (p a b).1 ∧ (p a b).1 ≤ 1 ∧ 0 ≤ (p a b).2 ∧ (p a b).2 ≤ 1)
    (hx : ∀ (i : Fin 5) (b : Fin 6), (p i.castSucc b).1 ≤ (p i.succ b).1)
    (hy : ∀ (a : Fin 6) (i : Fin 5), (p a i.castSucc).2 ≤ (p a i.succ).2)
    (hshear : ∀ (a : Fin 6) (i : Fin 5), |(p a i.succ).1 - (p a i.castSucc).1| ≤ 1 / 13) :
    ∃ a b c d : Fin 6, (a, b) ≠ (c, d) ∧ sqDist (p a b) (p c d) ≤ (1 : ℝ) / 25 := by
  by_contra! hsep
  let v (e : Fin 6 × Fin 5) : ℝ := |(p e.1 e.2.succ).1 - (p e.1 e.2.castSucc).1|
  let h (e : Fin 5 × Fin 6) : ℝ := |(p e.1.succ e.2).2 - (p e.1.castSucc e.2).2|
  obtain ⟨eV, -, hv⟩ := Finset.exists_max_image Finset.univ v ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨eH, -, hh⟩ := Finset.exists_max_image Finset.univ h ⟨(0, 0), Finset.mem_univ _⟩
  let Dv := v eV
  let Dh := h eH
  have hV0 : 0 ≤ Dv := abs_nonneg _
  have hH0 : 0 ≤ Dh := abs_nonneg _
  have hVsmall : Dv ≤ 1 / 13 := hshear eV.1 eV.2
  have ne_step (i : Fin 5) : i.succ ≠ i.castSucc := by
    intro ht
    have hv := congrArg Fin.val ht
    simp [Fin.val_succ] at hv
  have ygap (a : Fin 6) (i : Fin 5) :
      1 / 5 - Dv / 5 < (p a i.succ).2 - (p a i.castSucc).2 := by
    have hs := hsep a i.succ a i.castSucc (fun ht => ne_step i (congrArg Prod.snd ht))
    unfold sqDist at hs
    exact split_gap (v := (p a i.succ).1 - (p a i.castSucc).1)
      (sub_nonneg.mpr (hy a i)) hV0 hVsmall (hv (a, i) (Finset.mem_univ _))
      (by simpa only [add_comm] using hs)
  have hcut : Dh < Dv := by
    have ht := same_height_shear (fun j => (p eH.1.succ j).2)
      (fun j => (p eH.1.castSucc j).2) (1 / 5 - Dv / 5)
      (hbox _ _).2.2.1 (hbox _ _).2.2.2 (hbox _ _).2.2.1 (hbox _ _).2.2.2
      (ygap _) (ygap _) eH.2
    exact lt_of_lt_of_le ht (by linarith)
  have hHsmall : Dh ≤ 1 / 13 := hcut.le.trans hVsmall
  have xgap (b : Fin 6) (i : Fin 5) :
      1 / 5 - Dh / 5 < (p i.succ b).1 - (p i.castSucc b).1 := by
    exact split_gap (sub_nonneg.mpr (hx i b)) hH0 hHsmall (hh (i, b) (Finset.mem_univ _))
      (hsep i.succ b i.castSucc b (fun ht => ne_step i (congrArg Prod.fst ht)))
  have vcut : Dv < Dh := by
    have ht := same_height_shear (fun j => (p j eV.2.succ).1)
      (fun j => (p j eV.2.castSucc).1) (1 / 5 - Dh / 5)
      (hbox _ _).1 (hbox _ _).2.1 (hbox _ _).1 (hbox _ _).2.1
      (xgap _) (xgap _) eV.1
    exact lt_of_lt_of_le ht (by linarith)
  exact (lt_irrefl _ (vcut.trans hcut))

/-- An asymmetric neighborhood of the square grid suffices for local optimality. -/
theorem thirty_six_close_pair_of_grid_rectangles
    (p : Fin 36 → Point)
    (hbox : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ 1 ∧ 0 ≤ (p j).2 ∧ (p j).2 ≤ 1)
    (f : Fin 6 × Fin 6 ↪ Fin 36)
    (hnear : ∀ a b : Fin 6,
      |(p (f (a, b))).1 - (a.val : ℝ) / 5| ≤ 1 / 26 ∧
      |(p (f (a, b))).2 - (b.val : ℝ) / 5| ≤ 1 / 10) :
    ∃ j k : Fin 36, j ≠ k ∧ sqDist (p j) (p k) ≤ (1 : ℝ) / 25 := by
  have hstep (i : Fin 5) : (i.succ.val : ℝ) = (i.castSucc.val : ℝ) + 1 := by
    simp [Fin.val_succ]
  have hx (i : Fin 5) (b : Fin 6) : (p (f (i.castSucc, b))).1 ≤ (p (f (i.succ, b))).1 := by
    linarith [hstep i, (abs_le.mp (hnear i.castSucc b).1).2, (abs_le.mp (hnear i.succ b).1).1]
  have hy (a : Fin 6) (i : Fin 5) : (p (f (a, i.castSucc))).2 ≤ (p (f (a, i.succ))).2 := by
    linarith [hstep i, (abs_le.mp (hnear a i.castSucc).2).2, (abs_le.mp (hnear a i.succ).2).1]
  have hv (a : Fin 6) (i : Fin 5) :
      |(p (f (a, i.succ))).1 - (p (f (a, i.castSucc))).1| ≤ 1 / 13 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hnear a i.castSucc).1
    obtain ⟨hl', hu'⟩ := abs_le.mp (hnear a i.succ).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨a, b, c, d, hne, hdist⟩ :=
    thirty_six_close_pair_of_vertical_shear (fun a b => p (f (a, b)))
      (fun a b => hbox (f (a, b))) hx hy hv
  exact ⟨f (a, b), f (c, d), fun h => hne (f.injective h), hdist⟩

/-- Six points in each of six disjoint, ordered vertical strips of width at most
    one thirteenth already force a close pair. No prior ordering in height is needed. -/
theorem thirty_six_close_pair_of_stripes
    (p : Fin 36 → Point) (lower upper : Fin 6 → ℝ)
    (hbox : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ 1 ∧ 0 ≤ (p j).2 ∧ (p j).2 ≤ 1)
    (hwidth : ∀ a, upper a - lower a ≤ 1 / 13)
    (horder : ∀ a b, a < b → upper a < lower b)
    (hcount : ∀ a, 6 ≤
      (Finset.univ.filter fun j => lower a ≤ (p j).1 ∧ (p j).1 ≤ upper a).card) :
    ∃ j k : Fin 36, j ≠ k ∧ sqDist (p j) (p k) ≤ (1 : ℝ) / 25 := by
  classical
  by_contra! hsep
  choose labels hsub hcard using fun a => Finset.exists_subset_card_eq (hcount a)
  have hbounds (a : Fin 6) (j : Fin 36) (hj : j ∈ labels a) :
      lower a ≤ (p j).1 ∧ (p j).1 ≤ upper a :=
    (Finset.mem_filter.mp (hsub a hj)).2
  have hshear (a : Fin 6) (j k : Fin 36) (hj : j ∈ labels a) (hk : k ∈ labels a) :
      |(p j).1 - (p k).1| ≤ 1 / 13 := by
    obtain ⟨hj₁, hj₂⟩ := hbounds a j hj
    obtain ⟨hk₁, hk₂⟩ := hbounds a k hk
    exact abs_le.mpr ⟨by linarith [hwidth a], by linarith [hwidth a]⟩
  let height (j : Fin 36) := (p j).2
  have hheight (a : Fin 6) : Set.InjOn height (labels a : Set (Fin 36)) := by
    intro j hj k hk heq
    by_contra hne
    have hs := hsep j k hne
    have h := abs_le.mp (hshear a j k hj hk)
    have hsq : ((p j).1 - (p k).1) ^ 2 ≤ ((1 : ℝ) / 13) ^ 2 :=
      sq_le_sq' h.1 h.2
    change (p j).2 = (p k).2 at heq
    unfold sqDist at hs
    rw [heq, sub_self] at hs
    nlinarith only [hs, hsq]
  let heights (a : Fin 6) := (labels a).image height
  have hsize (a : Fin 6) : (heights a).card = 6 :=
    (Finset.card_image_of_injOn (hheight a)).trans (hcard a)
  let sorted (a : Fin 6) := (heights a).orderEmbOfFin (hsize a)
  have hsorted (a b : Fin 6) : ∃ j ∈ labels a, height j = sorted a b :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem (heights a) (hsize a) b)
  choose label hlabel hsorted_val using hsorted
  have hsame_strip {a b c : Fin 6} (h : label a b = label a c) : b = c := by
    apply (sorted a).injective
    rw [← hsorted_val, ← hsorted_val, h]
  have hdiff_strips {a b c d : Fin 6} (h : label a b = label c d) : a = c := by
    obtain ⟨hab, hba⟩ := hbounds a _ (hlabel a b)
    obtain ⟨hcd, hdc⟩ := hbounds c _ (hlabel c d)
    rw [h] at hab hba
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · linarith [horder a c hlt]
    · rfl
    · linarith [horder c a hgt]
  obtain ⟨a, b, c, d, hne, hclose⟩ :=
    thirty_six_close_pair_of_vertical_shear (fun a b => p (label a b))
      (fun a b => hbox (label a b))
      (by
        intro i b
        have hlt : i.castSucc < i.succ := by simp [Fin.lt_def, Fin.val_succ]
        exact (hbounds _ _ (hlabel _ _)).2.trans
          ((horder _ _ hlt).le.trans (hbounds _ _ (hlabel _ _)).1))
      (by
        intro a i
        change height (label a i.castSucc) ≤ height (label a i.succ)
        rw [hsorted_val, hsorted_val]
        exact (sorted a).monotone (by simp [Fin.le_def, Fin.val_succ]))
      (fun a i => hshear a _ _ (hlabel _ _) (hlabel _ _))
  refine hsep _ _ ?_ |>.not_ge hclose
  intro h
  have hac := hdiff_strips h
  subst c
  have hbd := hsame_strip h
  exact hne (by simp [hbd])

end CirclePackingConstants



set_option autoImplicit false

namespace CirclePackingConstants

/-- A centered rounding interval, in units of half a grid step. -/
def centeredBoxLower (a : ℕ) : ℝ := max 0 (2 * (a : ℝ) - 1)

def centeredBoxUpper (N a : ℕ) : ℝ := min (2 * (N : ℝ)) (2 * (a : ℝ) + 1)

def centeredBoxGap (N a b : ℕ) : ℝ :=
  centeredBoxUpper N (max a b) - centeredBoxLower (min a b)

def centeredIntGap (N a b : ℕ) : ℤ :=
  2 * |(a : ℤ) - (b : ℤ)| + 2 -
    (if min a b = 0 then 1 else 0) - (if max a b = N then 1 else 0)

/-- Reflection of both labels across the midpoint does not change the clipped gap. -/
theorem centered_int_gap_reflect (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    centeredIntGap N (N - a) (N - b) = centeredIntGap N a b := by
  have hgap : |((N - a : ℕ) : ℤ) - ((N - b : ℕ) : ℤ)| = |(a : ℤ) - b| := by
    rw [show ((N - a : ℕ) : ℤ) - ((N - b : ℕ) : ℤ) = (b : ℤ) - a by omega, abs_sub_comm]
  have hmin : min (N - a) (N - b) = 0 ↔ max a b = N := by
    rcases le_total a b with h | h
    · rw [min_eq_right (by omega), max_eq_right h]
      omega
    · rw [min_eq_left (by omega), max_eq_left h]
      omega
  have hmax : max (N - a) (N - b) = N ↔ min a b = 0 := by
    rcases le_total a b with h | h
    · rw [max_eq_left (by omega), min_eq_left h]
      omega
    · rw [max_eq_right (by omega), min_eq_right h]
      omega
  unfold centeredIntGap
  simp only [hgap, hmin, hmax]
  ring

/-- Under the same reflection, deviations from the reflected grid vertex are preserved. -/
theorem centered_grid_deviation_reflect (m a : ℕ) (j : Fin 6) (ha : a ≤ 60 * m) :
    |((60 * m - a : ℕ) : ℤ) - 12 * (m : ℤ) * ((5 - j.val : ℕ) : ℤ)| =
      |(a : ℤ) - 12 * (m : ℤ) * j.val| := by
  have hj : j.val ≤ 5 := by have := j.isLt; omega
  rw [Nat.cast_sub ha, Nat.cast_sub hj]
  push_cast
  rw [show 60 * (m : ℤ) - a - 12 * (m : ℤ) * (5 - j.val) =
      12 * (m : ℤ) * j.val - a by ring, abs_sub_comm]

/-- The nearest grid label has a centered rounding interval containing the coordinate. -/
theorem centered_box_label (N : ℕ) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ q : Fin (N + 1),
      (x = 0 → q.val = 0) ∧ (x = 1 → q.val = N) ∧
      centeredBoxLower q.val ≤ 2 * (N : ℝ) * x ∧
      2 * (N : ℝ) * x ≤ centeredBoxUpper N q.val := by
  let y := (N : ℝ) * x + 1 / 2
  have hy : 0 ≤ y := add_nonneg (mul_nonneg (Nat.cast_nonneg N) hx.1) (by norm_num)
  have hupper : y < (N + 1 : ℕ) := by
    have h := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg N)
    push_cast
    dsimp [y]
    linarith
  let q : Fin (N + 1) := ⟨⌊y⌋₊, (Nat.floor_lt hy).mpr hupper⟩
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro h
    have hy' : y = 1 / 2 := by simp [y, h]
    change ⌊y⌋₊ = 0
    rw [hy']
    exact Nat.floor_eq_zero.mpr (by norm_num)
  · intro h
    have hy' : y = (N : ℝ) + 1 / 2 := by simp [y, h]
    have hn : N ≤ ⌊y⌋₊ := Nat.le_floor (by rw [hy']; linarith)
    exact le_antisymm (Nat.le_of_lt_succ q.isLt) hn
  · refine max_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) hx.1) ?_
    have h := Nat.floor_le hy
    change 2 * (⌊y⌋₊ : ℝ) - 1 ≤ _
    dsimp [y] at h
    linarith
  · refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg N)
      linarith
    · have h := Nat.lt_floor_add_one y
      change _ ≤ 2 * (⌊y⌋₊ : ℝ) + 1
      dsimp [y] at h
      linarith

/-- The maximum coordinate gap between centered boxes uses their clipped endpoints. -/
theorem centered_box_abs_gap (N a b : ℕ) (x y : ℝ)
    (hx₁ : centeredBoxLower a ≤ x) (hx₂ : x ≤ centeredBoxUpper N a)
    (hy₁ : centeredBoxLower b ≤ y) (hy₂ : y ≤ centeredBoxUpper N b) :
    |x - y| ≤ centeredBoxGap N a b := by
  have hlo : Monotone centeredBoxLower := by
    intro s t h
    apply max_le_max le_rfl
    gcongr
  have hhi : Monotone (centeredBoxUpper N) := by
    intro s t h
    apply min_le_min le_rfl
    gcongr
  have ha_lo := hlo (min_le_left a b)
  have hb_lo := hlo (min_le_right a b)
  have ha_hi := hhi (le_max_left a b)
  have hb_hi := hhi (le_max_right a b)
  unfold centeredBoxGap
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem centered_box_gap_formula (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    centeredBoxGap N a b =
      2 * |(a : ℝ) - (b : ℝ)| + 2 -
        (if min a b = 0 then 1 else 0) - (if max a b = N then 1 else 0) := by
  have hmax : max a b ≤ N := max_le ha hb
  have hdiff : ((max a b : ℕ) : ℝ) - ((min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
      ring
    · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
  have hlo : centeredBoxLower (min a b) =
      2 * ((min a b : ℕ) : ℝ) - 1 + (if min a b = 0 then 1 else 0) := by
    unfold centeredBoxLower
    split
    next h => simp [h]
    next h =>
      have ht : (1 : ℝ) ≤ ((min a b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      rw [max_eq_right (by linarith)]
      ring
  have hhi : centeredBoxUpper N (max a b) =
      2 * ((max a b : ℕ) : ℝ) + 1 - (if max a b = N then 1 else 0) := by
    unfold centeredBoxUpper
    split
    next h => rw [h, min_eq_left (by linarith)]; ring
    next h =>
      have ht : ((max a b : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hmax h)
      rw [min_eq_right (by linarith)]
      ring
  rw [centeredBoxGap, hlo, hhi]
  linarith

theorem centered_box_gap_cast (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    (centeredIntGap N a b : ℝ) = centeredBoxGap N a b := by
  rw [centered_box_gap_formula N a b ha hb]
  unfold centeredIntGap
  push_cast
  split_ifs <;> rfl

/-- The whole clipped interval lies within a permitted deviation from a grid vertex. -/
theorem centered_box_near (N a : ℕ) (hN : 0 < N) (x t r : ℝ)
    (hlo : centeredBoxLower a ≤ 2 * (N : ℝ) * x)
    (hhi : 2 * (N : ℝ) * x ≤ centeredBoxUpper N a)
    (hc : |(a : ℝ) - (N : ℝ) * t| + 1 / 2 ≤ (N : ℝ) * r) : |x - t| ≤ r := by
  have hlow := (le_max_right 0 (2 * (a : ℝ) - 1)).trans hlo
  have hhigh := hhi.trans (min_le_right (2 * (N : ℝ)) (2 * (a : ℝ) + 1))
  have hdx : |(N : ℝ) * x - (a : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hscaled : |(N : ℝ) * x - (N : ℝ) * t| ≤ (N : ℝ) * r := by
    calc
      _ = |((N : ℝ) * x - a) + (a - (N : ℝ) * t)| := by congr 1 <;> ring
      _ ≤ |(N : ℝ) * x - a| + |(a : ℝ) - (N : ℝ) * t| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at hscaled
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mp hscaled

/-- Relaxing the true separation to the two clipped boxes preserves strict separation. -/
theorem centered_box_pair_test (N : ℕ) (hN : 0 < N) (p q : Point)
    (a b c d : ℕ)
    (ha₀ : centeredBoxLower a ≤ 2 * (N : ℝ) * p.1)
    (ha₁ : 2 * (N : ℝ) * p.1 ≤ centeredBoxUpper N a)
    (hb₀ : centeredBoxLower b ≤ 2 * (N : ℝ) * p.2)
    (hb₁ : 2 * (N : ℝ) * p.2 ≤ centeredBoxUpper N b)
    (hc₀ : centeredBoxLower c ≤ 2 * (N : ℝ) * q.1)
    (hc₁ : 2 * (N : ℝ) * q.1 ≤ centeredBoxUpper N c)
    (hd₀ : centeredBoxLower d ≤ 2 * (N : ℝ) * q.2)
    (hd₁ : 2 * (N : ℝ) * q.2 ≤ centeredBoxUpper N d)
    (hsep : (1 : ℝ) / 25 < sqDist p q) :
    (2 * (N : ℝ) / 5) ^ 2 < centeredBoxGap N a c ^ 2 + centeredBoxGap N b d ^ 2 := by
  have hx := centered_box_abs_gap N a c _ _ ha₀ ha₁ hc₀ hc₁
  have hy := centered_box_abs_gap N b d _ _ hb₀ hb₁ hd₀ hd₁
  have hx' := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hy' := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfactor : (0 : ℝ) < (2 * (N : ℝ)) ^ 2 := pow_pos (mul_pos (by norm_num) hN') 2
  unfold sqDist at hsep
  have hstrong := mul_pos hfactor (sub_pos.mpr hsep)
  nlinarith only [hx', hy', hstrong]

/-- The centered separation test implies the uncentered separation test. -/
theorem centered_pair_ordinary_bound (N a b c d : ℕ) (D : ℤ)
    (h : (2 * D) ^ 2 < centeredIntGap N a c ^ 2 + centeredIntGap N b d ^ 2) :
    D ^ 2 < (|(a : ℤ) - c| + 1) ^ 2 + (|(b : ℤ) - d| + 1) ^ 2 := by
  have bound (x y : ℕ) : 0 ≤ centeredIntGap N x y ∧
      centeredIntGap N x y ≤ 2 * (|(x : ℤ) - y| + 1) := by
    have hp := abs_nonneg ((x : ℤ) - y)
    unfold centeredIntGap
    split_ifs <;> omega
  have hx := sq_le_sq' (by linarith only [(bound a c).1, (bound a c).2]) (bound a c).2
  have hy := sq_le_sq' (by linarith only [(bound b d).1, (bound b d).2]) (bound b d).2
  nlinarith only [h, hx, hy]

/-- A macrocell split into two equal-height rectangles has at most one separated label
    in each half, for any resolution at least two. -/
theorem centered_half_cell_no_pair {m N a b c d : ℕ} (hm : 2 ≤ m)
    (hx : |(a : ℤ) - c| ≤ 10 * (m : ℤ)) (hy : |(b : ℤ) - d| ≤ 5 * (m : ℤ)) :
    ¬ (24 * (m : ℤ)) ^ 2 < centeredIntGap N a c ^ 2 + centeredIntGap N b d ^ 2 := by
  intro h
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hs := centered_pair_ordinary_bound N a b c d (12 * (m : ℤ))
    (by simpa only [← mul_assoc, show (2 : ℤ) * 12 = 24 by decide] using h)
  have hx' : (|(a : ℤ) - c| + 1) ^ 2 ≤ (10 * (m : ℤ) + 1) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg ((a : ℤ) - c)]) (by linarith)
  have hy' : (|(b : ℤ) - d| + 1) ^ 2 ≤ (5 * (m : ℤ) + 1) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg ((b : ℤ) - d)]) (by linarith)
  have hpoly : 0 ≤ ((m : ℤ) - 2) * (19 * (m : ℤ) + 8) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hx', hy', hs, hpoly]

/-- Two separated labels in a square of side w have both coordinate gaps at least s
    whenever the opposite-coordinate bound and s are insufficient for separation. -/
theorem centered_double_cell_gap {N a b c d : ℕ} {D w s : ℤ}
    (hD : 0 ≤ w)
    (hx : |(a : ℤ) - c| ≤ w) (hy : |(b : ℤ) - d| ≤ w)
    (hcut : s ^ 2 + (w + 1) ^ 2 ≤ D ^ 2)
    (h : (2 * D) ^ 2 < centeredIntGap N a c ^ 2 + centeredIntGap N b d ^ 2) :
    s ≤ |(a : ℤ) - c| ∧ s ≤ |(b : ℤ) - d| := by
  have hsep := centered_pair_ordinary_bound N a b c d D h
  have one_gap (q r : ℤ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hw : r ≤ w)
      (hfar : D ^ 2 < (q + 1) ^ 2 + (r + 1) ^ 2) : s ≤ q := by
    by_contra! hq'
    have hlin : q + 1 ≤ s := by omega
    have hqs : (q + 1) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hlin
    have hrs : (r + 1) ^ 2 ≤ (w + 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith only [hcut, hfar, hqs, hrs]
  exact ⟨one_gap _ _ (abs_nonneg _) (abs_nonneg _) hy hsep,
    one_gap _ _ (abs_nonneg _) (abs_nonneg _) hx (by simpa only [add_comm] using hsep)⟩

end CirclePackingConstants



set_option autoImplicit false

namespace CirclePackingConstants

private def CenteredLocalizationAt (m : ℕ)
    (localizes : (Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1)) → Prop) : Prop :=
  ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
    (∃ i, (q i).1.val = 0) →
    (∃ i, (q i).1.val = 60 * m) →
    (∃ i, (q i).2.val = 0) →
    (∃ i, (q i).2.val = 60 * m) →
    (∀ i j, i ≠ j →
      (24 * (m : ℤ)) ^ 2 <
        centeredIntGap (60 * m) (q i).1.val (q j).1.val ^ 2 +
        centeredIntGap (60 * m) (q i).2.val (q j).2.val ^ 2) →
    localizes q

private def StripeCount (m : ℕ) (u : Fin 36 → Fin (60 * m + 1)) : Prop :=
  ∀ a : Fin 6, 6 ≤ (Finset.univ.filter fun i =>
    (26 : ℤ) * (2 * |((u i).val : ℤ) - 12 * (m : ℤ) * a.val| + 1) ≤
      120 * (m : ℤ)).card

/-- A finite localization certificate requiring six labels in each of six strips
    in one of the two axis orientations. -/
noncomputable def CenteredStripesAt (m : ℕ) : Prop :=
  CenteredLocalizationAt m fun q =>
    StripeCount m (fun i => (q i).1) ∨ StripeCount m (fun i => (q i).2)

private theorem near_from_match (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (a : ℕ) (j : Fin 6) (x : ℝ)
    (hlo : centeredBoxLower a ≤ 2 * ((60 * m : ℕ) : ℝ) * x)
    (hhi : 2 * ((60 * m : ℕ) : ℝ) * x ≤ centeredBoxUpper (60 * m) a)
    (hmatch : (k : ℤ) * (2 * |(a : ℤ) - 12 * (m : ℤ) * j.val| + 1) ≤ 120 * (m : ℤ)) :
    |x - (j.val : ℝ) / 5| ≤ 1 / (k : ℝ) := by
  apply centered_box_near (60 * m) a (Nat.mul_pos (by decide) hm) _ _ _ hlo hhi
  have hscale : ((60 * m : ℕ) : ℝ) * ((j.val : ℝ) / 5) = 12 * (m : ℝ) * j.val := by
    push_cast
    ring
  have hq : (k : ℝ) * (2 * |(a : ℝ) - 12 * (m : ℝ) * j.val| + 1) ≤ 120 * (m : ℝ) := by
    exact_mod_cast hmatch
  rw [hscale, mul_one_div, le_div_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk)]
  push_cast
  nlinarith only [hq]

private theorem close_pair_of_centered_localization
    (localizes : ∀ m, (Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1)) → Prop)
    (hcert : ∃ m : ℕ, 0 < m ∧ CenteredLocalizationAt m (localizes m))
    (hlocal : ∀ m : ℕ, 0 < m → ∀ (r : Fin 36 → Point)
      (q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1)),
      (∀ i, 0 ≤ (r i).1 ∧ (r i).1 ≤ 1 ∧ 0 ≤ (r i).2 ∧ (r i).2 ≤ 1) →
      (∀ i, centeredBoxLower (q i).1.val ≤ 2 * ((60 * m : ℕ) : ℝ) * (r i).1) →
      (∀ i, 2 * ((60 * m : ℕ) : ℝ) * (r i).1 ≤ centeredBoxUpper (60 * m) (q i).1.val) →
      (∀ i, centeredBoxLower (q i).2.val ≤ 2 * ((60 * m : ℕ) : ℝ) * (r i).2) →
      (∀ i, 2 * ((60 * m : ℕ) : ℝ) * (r i).2 ≤ centeredBoxUpper (60 * m) (q i).2.val) →
      localizes m q → ∃ i j, i ≠ j ∧ sqDist (r i) (r j) ≤ (1 : ℝ) / 25)
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by
  obtain ⟨m, hm, hcert⟩ := hcert
  by_contra! hsep
  obtain ⟨r, hbox, hrx0, hrx1, hry0, hry1, hdist⟩ := thirty_six_touch_four_sides p hp
  have hN : 0 < 60 * m := Nat.mul_pos (by decide) hm
  choose x hx0 hx1 hxlo hxhi using fun i =>
    centered_box_label (60 * m) (r i).1 ⟨(hbox i).1, (hbox i).2.1⟩
  choose y hy0 hy1 hylo hyhi using fun i =>
    centered_box_label (60 * m) (r i).2 (hbox i).2.2
  let q (i : Fin 36) := (x i, y i)
  have hfinite (i j : Fin 36) (hij : i ≠ j) :
      (24 * (m : ℤ)) ^ 2 <
        centeredIntGap (60 * m) (q i).1.val (q j).1.val ^ 2 +
        centeredIntGap (60 * m) (q i).2.val (q j).2.val ^ 2 := by
    have hS := centered_box_pair_test (60 * m) hN (r i) (r j)
      (x i).val (y i).val (x j).val (y j).val
      (hxlo i) (hxhi i) (hylo i) (hyhi i) (hxlo j) (hxhi j) (hylo j) (hyhi j)
      ((hsep i j hij).trans_le (hdist i j))
    have hcast (z : Fin (60 * m + 1)) : z.val ≤ 60 * m := Nat.le_of_lt_succ z.isLt
    rw [show 2 * ((60 * m : ℕ) : ℝ) / 5 = 24 * (m : ℝ) by push_cast; ring,
      ← centered_box_gap_cast _ _ _ (hcast (x i)) (hcast (x j)),
      ← centered_box_gap_cast _ _ _ (hcast (y i)) (hcast (y j))] at hS
    exact_mod_cast hS
  obtain ⟨ix0, hix0⟩ := hrx0
  obtain ⟨ix1, hix1⟩ := hrx1
  obtain ⟨iy0, hiy0⟩ := hry0
  obtain ⟨iy1, hiy1⟩ := hry1
  have hl := hcert q ⟨ix0, hx0 _ hix0⟩ ⟨ix1, hx1 _ hix1⟩
    ⟨iy0, hy0 _ hiy0⟩ ⟨iy1, hy1 _ hiy1⟩ hfinite
  obtain ⟨i, j, hij, hclose⟩ := hlocal m hm r q hbox hxlo hxhi hylo hyhi hl
  exact (hsep i j hij).not_ge ((hdist i j).trans hclose)

private theorem close_pair_of_x_stripe_count
    (m : ℕ) (hm : 0 < m) (r : Fin 36 → Point) (u : Fin 36 → Fin (60 * m + 1))
    (hbox : ∀ i, 0 ≤ (r i).1 ∧ (r i).1 ≤ 1 ∧ 0 ≤ (r i).2 ∧ (r i).2 ≤ 1)
    (hlo : ∀ i, centeredBoxLower (u i).val ≤ 2 * ((60 * m : ℕ) : ℝ) * (r i).1)
    (hhi : ∀ i, 2 * ((60 * m : ℕ) : ℝ) * (r i).1 ≤ centeredBoxUpper (60 * m) (u i).val)
    (hcount : StripeCount m u) :
    ∃ i j, i ≠ j ∧ sqDist (r i) (r j) ≤ (1 : ℝ) / 25 := by
  classical
  let lower (a : Fin 6) : ℝ := (a.val : ℝ) / 5 - 1 / 26
  let upper (a : Fin 6) : ℝ := (a.val : ℝ) / 5 + 1 / 26
  apply thirty_six_close_pair_of_stripes r lower upper hbox
  · intro a
    dsimp [lower, upper]
    ring_nf
    norm_num
  · intro a b hab
    have hstep : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      exact_mod_cast (Fin.lt_def.mp hab : a.val + 1 ≤ b.val)
    dsimp [lower, upper]
    linarith
  · intro a
    refine (hcount a).trans (Finset.card_le_card ?_)
    intro i hi
    have hnear := near_from_match m 26 hm (by decide) (u i).val a (r i).1
      (hlo i) (hhi i) (Finset.mem_filter.mp hi).2
    obtain ⟨hleft, hright⟩ := abs_le.mp hnear
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [lower, upper]
    constructor <;> linarith

/-- A count certificate on clipped, centered boxes implies the global close-pair bound. -/
theorem thirty_six_close_pair_of_centered_stripe_certificate
    (hcert : ∃ m : ℕ, 0 < m ∧ CenteredStripesAt m)
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by
  refine close_pair_of_centered_localization _ hcert ?_ p hp
  intro m hm r q hbox hxlo hxhi hylo hyhi hl
  rcases hl with hs | hs
  · exact close_pair_of_x_stripe_count m hm r (fun i => (q i).1) hbox hxlo hxhi hs
  · let swapped (i : Fin 36) : Point := ((r i).2, (r i).1)
    have hsbox (i : Fin 36) :
        0 ≤ (swapped i).1 ∧ (swapped i).1 ≤ 1 ∧ 0 ≤ (swapped i).2 ∧ (swapped i).2 ≤ 1 :=
      ⟨(hbox i).2.2.1, (hbox i).2.2.2, (hbox i).1, (hbox i).2.1⟩
    obtain ⟨i, j, hij, hclose⟩ :=
      close_pair_of_x_stripe_count m hm swapped (fun i => (q i).2) hsbox hylo hyhi hs
    exact ⟨i, j, hij, by simpa only [sqDist, swapped, add_comm] using hclose⟩

end CirclePackingConstants


open CirclePackingConstants

theorem solution :
    ∀ p : Fin 36 → Point,
      (∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) →
      ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by
  intro p hp
  exact thirty_six_close_pair_of_centered_stripe_certificate
    CirclePackingConstants.thirty_six_centered_stripe_certificate p hp