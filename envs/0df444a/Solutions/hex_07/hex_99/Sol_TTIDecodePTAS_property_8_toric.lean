-- Prove2me | solution 1 for TTIDecodePTAS.property_8_toric
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:41:11.071573+00:00
-- url     : https://prove2.me/submissions/512619b0-c51c-4003-924a-f3249e8213d3

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

open TTIDecodePTAS Finset
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L11

variable {C : TTICode} {L : ℕ} [NeZero L]

lemma zmod2_aux (x y : ZMod 2) : x + (y + x) = y := by
  revert x y; decide

lemma zmod2_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma symp_add_right (u v w : Err L C.q) : symp u (v + w) = symp u v + symp u w := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

lemma syndrome_add (e₁ e₂ : Err L C.q) :
    syndrome C (e₁ + e₂) = syndrome C e₁ + syndrome C e₂ := by
  funext g
  simp only [syndrome, Pi.add_apply]
  exact symp_add_right _ _ _

lemma syndrome_zero : syndrome C (0 : Err L C.q) = 0 := by
  funext g
  simp [syndrome, symp]

lemma gen_eq_zero_of_not_mem (k : Fin C.nGen) (p : Site L) (i : Qubit L C.q)
    (h : i.1 ∉ plaquetteCorners p) : gen C L (k, p) i = 0 := by
  unfold gen
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg]
  intro heq
  apply h
  unfold plaquetteCorners
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq.symm⟩

lemma syndrome_eq_of_agree (e₁ e₂ : Err L C.q) (k : Fin C.nGen) (p : Site L)
    (h : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p → e₁ i = e₂ i) :
    syndrome C e₁ (k, p) = syndrome C e₂ (k, p) := by
  unfold syndrome symp
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1 ∈ plaquetteCorners p
  · rw [h i hi]
  · rw [gen_eq_zero_of_not_mem k p i hi]; simp

/-- Iterated transport along a path of plaquettes `P k, …, P N`. -/
lemma iter_transport (hS : HasStringOperators C) (P : ℕ → Site L) (N : ℕ)
    (hadj : ∀ n < N, DualAdj (P n) (P (n+1))) :
    ∀ j k, k + j = N → ∀ f : Err L C.q,
      (∀ g : Gen C L, syndrome C f g ≠ 0 → ∃ n, k ≤ n ∧ n ≤ N ∧ g.2 = P n) →
      ∃ o : Err L C.q, (∀ i, o i ≠ 0 → ∃ n, k ≤ n ∧ n ≤ N ∧ i.1 ∈ plaquetteCorners (P n)) ∧
        syndrome C o = syndrome C f := by
  intro j
  induction j with
  | zero =>
    intro k hk f hf
    simp only [add_zero] at hk
    subst hk
    obtain ⟨o, ho1, ho2⟩ := hS.local_neutral L f (P k) (by
      intro g hg
      obtain ⟨n, h1, h2, h3⟩ := hf g hg
      have : n = k := le_antisymm h2 h1
      subst this; exact h3)
    refine ⟨o, ?_, ho2⟩
    intro i hi
    exact ⟨k, le_refl _, le_refl _, ho1 i hi⟩
  | succ j ih =>
    intro k hk f hf
    have hkN : k < N := by omega
    obtain ⟨o₁, ho₁s, ho₁g, ho₁p⟩ := hS.transport L f (P k) (P (k+1)) (hadj k hkN)
    obtain ⟨o', ho's, ho'g⟩ := ih (k+1) (by omega) (f + o₁) (by
      intro g hg
      rw [syndrome_add] at hg
      simp only [Pi.add_apply] at hg
      by_cases h1 : g.2 = P k
      · exfalso; apply hg
        obtain ⟨kk, pp⟩ := g
        simp only at h1; subst h1
        rw [ho₁p kk]; exact zmod2_self _
      · by_cases h2 : g.2 = P (k+1)
        · exact ⟨k+1, le_refl _, by omega, h2⟩
        · have h3 : syndrome C o₁ g = 0 := by
            by_contra hne
            rcases ho₁g g hne with h | h
            · exact h1 h
            · exact h2 h
          rw [h3, add_zero] at hg
          obtain ⟨n, hn1, hn2, hn3⟩ := hf g hg
          have : n ≠ k := by rintro rfl; exact h1 hn3
          exact ⟨n, by omega, hn2, hn3⟩)
    refine ⟨o₁ + o', ?_, ?_⟩
    · intro i hi
      simp only [Pi.add_apply] at hi
      by_cases h : o₁ i = 0
      · rw [h, zero_add] at hi
        obtain ⟨n, hn1, hn2, hn3⟩ := ho's i hi
        exact ⟨n, by omega, hn2, hn3⟩
      · have := ho₁s i h
        rw [Finset.mem_union] at this
        rcases this with h' | h'
        · exact ⟨k, le_refl _, by omega, h'⟩
        · exact ⟨k+1, by omega, by omega, h'⟩
    · rw [syndrome_add, ho'g, syndrome_add]
      funext g; simp only [Pi.add_apply]
      exact zmod2_aux _ _


/-! ### Integer coordinates -/

/-- The site at integer offset `(X, Y)` from the base point `o`. -/
def Φ (o : Site L) (X Y : ℤ) : Site L := (o.1 + (X : ZMod L), o.2 + (Y : ZMod L))

/-- The site at position `t` along and offset `δ` across a segment based at `o + (A, B)`. -/
def pt (o : Site L) (vert : Bool) (A B t δ : ℤ) : Site L :=
  if vert then Φ o (A + δ) (B + t) else Φ o (A + t) (B + δ)

omit [NeZero L] in
lemma Φ_eq_iff (o : Site L) (X Y X' Y' : ℤ) :
    Φ o X Y = Φ o X' Y' ↔ (L:ℤ) ∣ X' - X ∧ (L:ℤ) ∣ Y' - Y := by
  unfold Φ
  rw [Prod.mk.injEq, add_right_inj, add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]

omit [NeZero L] in
lemma pt_eq_iff (o : Site L) (vert : Bool) (A B t δ t' δ' : ℤ) :
    pt o vert A B t δ = pt o vert A B t' δ' ↔ (L:ℤ) ∣ t' - t ∧ (L:ℤ) ∣ δ' - δ := by
  unfold pt
  have e1 : (A + t') - (A + t) = t' - t := by ring
  have e2 : (B + δ') - (B + δ) = δ' - δ := by ring
  have e3 : (A + δ') - (A + δ) = δ' - δ := by ring
  have e4 : (B + t') - (B + t) = t' - t := by ring
  cases vert
  · simp only [Bool.false_eq_true, if_false, Φ_eq_iff, e1, e2]
  · simp only [if_true, Φ_eq_iff, e3, e4]; exact and_comm

lemma eq_of_dvd_of_bound {L : ℕ} {x y : ℤ} (h : (L:ℤ) ∣ y - x) (h1 : y - x < L) (h2 : x - y < L) :
    x = y := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
  linarith

omit [NeZero L] in
lemma corner_pt (o : Site L) (vert : Bool) (A B t δ : ℤ) (dx dy : Fin 2) :
    corner (pt o vert A B t δ) dx dy =
      pt o vert A B (t + if vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ))
        (δ + if vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ)) := by
  unfold corner pt Φ
  cases vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]
    constructor <;> push_cast <;> ring

omit [NeZero L] in
lemma corner_inj (p p' : Site L) (dx dy : Fin 2) (h : corner p dx dy = corner p' dx dy) :
    p = p' := by
  unfold corner at h
  rw [Prod.mk.injEq, add_left_inj, add_left_inj] at h
  exact Prod.ext h.1 h.2

omit [NeZero L] in
lemma dualAdj_pt (o : Site L) (vert : Bool) (A B t δ t' δ' : ℤ)
    (h : (t' = t + 1 ∧ δ' = δ) ∨ (t' = t - 1 ∧ δ' = δ) ∨ (t' = t ∧ δ' = δ + 1) ∨
      (t' = t ∧ δ' = δ - 1)) :
    DualAdj (pt o vert A B t δ) (pt o vert A B t' δ') := by
  unfold DualAdj pt Φ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases vert <;>
    simp only [Bool.false_eq_true, if_false, if_true]
  · left; ext <;> simp only <;> push_cast <;> ring
  · right; right; left; ext <;> simp only <;> push_cast <;> ring
  · right; left; ext <;> simp only <;> push_cast <;> ring
  · right; right; right; ext <;> simp only <;> push_cast <;> ring
  · right; right; left; ext <;> simp only <;> push_cast <;> ring
  · left; ext <;> simp only <;> push_cast <;> ring
  · right; right; right; ext <;> simp only <;> push_cast <;> ring
  · right; left; ext <;> simp only <;> push_cast <;> ring

/-! ### Coordinates along a segment -/

section Seg
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

/-- The site at position `t` along `T` and offset `δ` perpendicular to it. -/
def Pt (t δ : ℤ) : Site L :=
  pt (origin s0 D) T.vert ((T.kx * sideLen s0 i0 T.lev : ℕ) : ℤ)
    ((T.ky * sideLen s0 i0 T.lev : ℕ) : ℤ) t δ

omit [NeZero L] in
lemma segPt_eq_Pt (t : ℕ) : segPt (L := L) s0 i0 D T t = Pt s0 i0 D T t 0 := by
  unfold segPt Pt pt Φ
  cases T.vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]
    constructor <;> push_cast <;> ring

omit [NeZero L] in
lemma mem_segVerts (v : Site L) :
    v ∈ segVerts s0 i0 D T ↔ ∃ u : ℤ, 0 ≤ u ∧ u ≤ sideLen s0 i0 T.lev ∧ v = Pt s0 i0 D T u 0 := by
  unfold segVerts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact ⟨u, by omega, by omega, segPt_eq_Pt s0 i0 D T u⟩
  · rintro ⟨u, h0, h1, rfl⟩
    refine ⟨u.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [segPt_eq_Pt]; congr 1; omega

omit [NeZero L] in
lemma mem_segInterior (v : Site L) :
    v ∈ segInterior s0 i0 D T ↔
      ∃ u : ℤ, 1 ≤ u ∧ u ≤ (sideLen s0 i0 T.lev : ℤ) - 1 ∧ v = Pt s0 i0 D T u 0 := by
  unfold segInterior
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Finset.mem_Ioo] at hu
    exact ⟨u, by omega, by omega, segPt_eq_Pt s0 i0 D T u⟩
  · rintro ⟨u, h0, h1, rfl⟩
    refine ⟨u.toNat, ?_, ?_⟩
    · rw [Finset.mem_Ioo]; omega
    · rw [segPt_eq_Pt]; congr 1; omega

omit [NeZero L] in
lemma mem_buffer (w : ℕ) (v : Site L) :
    v ∈ buffer w s0 i0 D T ↔
      ∃ u δ : ℤ, 1 ≤ u ∧ u ≤ (sideLen s0 i0 T.lev : ℤ) - 1 ∧ -(w:ℤ) ≤ δ ∧ δ ≤ w ∧
        v = Pt s0 i0 D T u δ := by
  unfold buffer
  rw [Finset.mem_image]
  have key : ∀ (u δ : ℤ), (if T.vert then ((Pt (L := L) s0 i0 D T u 0).1 + ((δ : ℤ) : ZMod L),
      (Pt (L := L) s0 i0 D T u 0).2) else ((Pt (L := L) s0 i0 D T u 0).1,
      (Pt (L := L) s0 i0 D T u 0).2 + ((δ : ℤ) : ZMod L))) = Pt s0 i0 D T u δ := by
    intro u δ
    unfold Pt pt Φ
    cases T.vert
    · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
    · simp only [if_true, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
  constructor
  · rintro ⟨⟨x, δ⟩, hx, rfl⟩
    rw [Finset.mem_product] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_segInterior] at hx1
    obtain ⟨u, hu1, hu2, rfl⟩ := hx1
    rw [Finset.mem_Icc] at hx2
    exact ⟨u, δ, hu1, hu2, hx2.1, hx2.2, key u δ⟩
  · rintro ⟨u, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨Pt s0 i0 D T u 0, δ⟩, ?_, key u δ⟩
    rw [Finset.mem_product, mem_segInterior, Finset.mem_Icc]
    exact ⟨⟨u, h1, h2, rfl⟩, h3, h4⟩

end Seg

def ringPath (s : ℤ) (n : ℕ) : ℤ × ℤ :=
  if (n : ℤ) = 0 then (1, -1)
  else if (n : ℤ) ≤ s - 2 then ((n : ℤ), -2)
  else if (n : ℤ) = s - 1 then (s - 2, -1)
  else if (n : ℤ) = s then (s - 2, 0)
  else if (n : ℤ) ≤ 2 * s - 2 then (2 * s - 1 - n, 1)
  else (1, 0)

lemma ringPath_adj (s : ℤ) (hs : 3 ≤ s) (n : ℕ) (hn : (n : ℤ) < 2 * s - 1) :
    ((ringPath s (n+1)).1 = (ringPath s n).1 + 1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 - 1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2 + 1) ∨
    ((ringPath s (n+1)).1 = (ringPath s n).1 ∧ (ringPath s (n+1)).2 = (ringPath s n).2 - 1) := by
  unfold ringPath
  push_cast
  split_ifs <;> dsimp only <;> omega

lemma ringPath_bounds (s : ℤ) (hs : 3 ≤ s) (n : ℕ) (hn : (n : ℤ) ≤ 2 * s - 1) :
    1 ≤ (ringPath s n).1 ∧ (ringPath s n).1 ≤ s - 2 ∧ -2 ≤ (ringPath s n).2 ∧ (ringPath s n).2 ≤ 1 ∧
    ((ringPath s n).2 = -1 ∨ (ringPath s n).2 = 0 → (ringPath s n).1 = 1 ∨ (ringPath s n).1 = s - 2) := by
  unfold ringPath
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, fun h => by rcases h with h | h <;> (try simp at h) <;> omega⟩

lemma ringPath_cover (s : ℤ) (hs : 3 ≤ s) (t δ : ℤ) (h1 : 1 ≤ t) (h2 : t ≤ s - 2) (h3 : -2 ≤ δ)
    (h4 : δ ≤ 1) (h5 : ¬ (2 ≤ t ∧ t ≤ s - 3 ∧ -1 ≤ δ ∧ δ ≤ 0)) :
    ∃ n : ℕ, (n : ℤ) ≤ 2 * s - 1 ∧ ringPath s n = (t, δ) := by
  by_cases hδ2 : δ = -2
  · refine ⟨t.toNat, by omega, ?_⟩
    unfold ringPath
    rw [if_neg (by omega), if_pos (by omega)]
    ext <;> simp <;> omega
  by_cases hδ1 : δ = 1
  · refine ⟨(2 * s - 1 - t).toNat, by omega, ?_⟩
    unfold ringPath
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    ext <;> simp <;> omega
  have ht : t = 1 ∨ t = s - 2 := by omega
  have hδ : δ = -1 ∨ δ = 0 := by omega
  rcases hδ with rfl | rfl
  · rcases ht with rfl | rfl
    · exact ⟨0, by omega, by simp [ringPath]⟩
    · refine ⟨(s - 1).toNat, by omega, ?_⟩
      unfold ringPath
      by_cases hs3 : s = 3
      · subst hs3
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rcases ht with rfl | rfl
    · refine ⟨(2 * s - 1).toNat, by omega, ?_⟩
      unfold ringPath
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · refine ⟨s.toNat, by omega, ?_⟩
      unfold ringPath
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma zmod2_aux2 (x y : ZMod 2) : x + y + x = y := by
  revert x y; decide

lemma pauli_self (x : Pauli1) : x + x = 0 := by
  revert x; decide

lemma side_facts (s0 i0 : ℕ) (T : Seg) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (hT : T.Valid i0) :
    3 ≤ sideLen s0 i0 T.lev ∧ sideLen s0 i0 T.lev * 2 ^ T.lev = L ∧
      2 * sideLen s0 i0 T.lev ≤ L := by
  obtain ⟨h1, h2, _, _⟩ := hT
  unfold sideLen
  have hp : 1 ≤ 2 ^ (i0 - T.lev) := Nat.one_le_two_pow
  have e : s0 * 2 ^ (i0 - T.lev) * 2 ^ T.lev = L := by
    rw [mul_assoc, Nat.pow_sub_mul_pow 2 h2, hL]
  refine ⟨by nlinarith, e, ?_⟩
  have h2' : 2 ≤ 2 ^ T.lev := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2 ^ T.lev := Nat.pow_le_pow_right (by norm_num) h1
  rw [← e]; nlinarith

section Seg2
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

lemma corner_Pt (t δ : ℤ) (dx dy : Fin 2) :
    corner (Pt (L := L) s0 i0 D T t δ) dx dy =
      Pt s0 i0 D T (t + if T.vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ))
        (δ + if T.vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ)) := corner_pt _ _ _ _ _ _ _ _

lemma mem_corners_Pt (t δ : ℤ) (v : Site L) (hv : v ∈ plaquetteCorners (Pt s0 i0 D T t δ)) :
    ∃ α β : ℤ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ v = Pt s0 i0 D T (t + α) (δ + β) := by
  unfold plaquetteCorners at hv
  rw [Finset.mem_image] at hv
  obtain ⟨⟨dx, dy⟩, _, rfl⟩ := hv
  rw [corner_Pt]
  have hx : ((dx : ℕ) : ℤ) ≤ 1 := by have := dx.isLt; omega
  have hy : ((dy : ℕ) : ℤ) ≤ 1 := by have := dy.isLt; omega
  refine ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩ <;> split_ifs <;> omega

lemma corner_exists (t δ α β : ℤ) (hα : α = 0 ∨ α = 1) (hβ : β = 0 ∨ β = 1) :
    ∃ dx dy : Fin 2, corner (Pt (L := L) s0 i0 D T t δ) dx dy = Pt s0 i0 D T (t + α) (δ + β) := by
  have key : ∀ x : ℤ, x = 0 ∨ x = 1 → ∃ i : Fin 2, ((i : ℕ) : ℤ) = x := by
    rintro x (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := key α hα
  obtain ⟨j, hj⟩ := key β hβ
  cases hv : T.vert
  · exact ⟨i, j, by rw [corner_Pt, hv]; simp [hi, hj]⟩
  · exact ⟨j, i, by rw [corner_Pt, hv]; simp [hi, hj]⟩

lemma plaq_of_corner (p : Site L) (dx dy : Fin 2) (t δ : ℤ)
    (h : corner p dx dy = Pt s0 i0 D T t δ) :
    ∃ α β : ℤ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ p = Pt s0 i0 D T (t - α) (δ - β) := by
  have hx := dx.isLt
  have hy := dy.isLt
  refine ⟨if T.vert then ((dy : ℕ) : ℤ) else ((dx : ℕ) : ℤ),
    if T.vert then ((dx : ℕ) : ℤ) else ((dy : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · apply corner_inj p _ dx dy
    rw [h, corner_Pt]
    congr 1 <;> ring

/-- `T̃⁺`: positions `2, …, s - 2` along `T`, offsets `-1, 0, 1`. -/
noncomputable def Ttp : Finset (Site L) :=
  ((Icc (2:ℤ) ((sideLen s0 i0 T.lev : ℤ) - 2)) ×ˢ (Icc (-1:ℤ) 1)).image
    (fun x => Pt s0 i0 D T x.1 x.2)

lemma mem_Ttp (v : Site L) : v ∈ Ttp s0 i0 D T ↔
    ∃ t δ : ℤ, 2 ≤ t ∧ t ≤ (sideLen s0 i0 T.lev : ℤ) - 2 ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
      v = Pt s0 i0 D T t δ := by
  unfold Ttp; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, δ⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
    exact ⟨t, δ, h.1.1, h.1.2, h.2.1, h.2.2, rfl⟩
  · rintro ⟨t, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨t, δ⟩, ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, h4⟩

end Seg2

lemma onLines_Pt (s0 i0 : ℕ) (T : Seg) (hL : L = s0 * 2^i0) (a b c d : ℕ) (u : ℤ) :
    OnLines (L := L) s0 c d (Pt s0 i0 ⟨a, b, c, d⟩ T u 0) := by
  have hdvd : ∀ n : ℕ, s0 ∣ n → ((n : ZMod L)).val % s0 = 0 := by
    intro n hn
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [hL]; exact dvd_mul_right _ _)]
    exact Nat.mod_eq_zero_of_dvd hn
  have hs : s0 ∣ sideLen s0 i0 T.lev := dvd_mul_right _ _
  unfold OnLines
  cases hv : T.vert
  · right
    have : (Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0).2 - ((d : ℕ) : ZMod L) =
        ((b * s0 + T.ky * sideLen s0 i0 T.lev : ℕ) : ZMod L) := by
      simp only [Pt, pt, Φ, origin, hv, Bool.false_eq_true, if_false]
      push_cast; ring
    rw [this]
    exact hdvd _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hs _))
  · left
    have : (Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0).1 - ((c : ℕ) : ZMod L) =
        ((a * s0 + T.kx * sideLen s0 i0 T.lev : ℕ) : ZMod L) := by
      simp only [Pt, pt, Φ, origin, hv, if_true]
      push_cast; ring
    rw [this]
    exact hdvd _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hs _))


lemma synd_f_support (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (hT : T.Valid i0) :
    ∀ g : Gen C L, syndrome C (restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀) g ≠ 0 →
      ∃ n : ℕ, (n:ℤ) ≤ 2 * (sideLen s0 i0 T.lev : ℤ) - 1 ∧
        g.2 = Pt s0 i0 ⟨a, b, c, d⟩ T (ringPath (sideLen s0 i0 T.lev) n).1
          (ringPath (sideLen s0 i0 T.lev) n).2 := by
  obtain ⟨hs3, _, _⟩ := side_facts s0 i0 T hL hs0 hT
  have hsZ : (3:ℤ) ≤ (sideLen s0 i0 T.lev : ℤ) := by exact_mod_cast hs3
  rintro ⟨k, p⟩ hg
  have hex : ∃ i : Qubit L C.q, i.1 ∈ plaquetteCorners p ∧ i.1 ∈ Ttp s0 i0 ⟨a, b, c, d⟩ T := by
    by_contra hne'
    have hne : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p → i.1 ∉ Ttp s0 i0 ⟨a, b, c, d⟩ T :=
      fun i h1 h2 => hne' ⟨i, h1, h2⟩
    apply hg
    rw [syndrome_eq_of_agree _ 0 k p, syndrome_zero]
    · rfl
    · intro i hi
      simp only [restrictTo, if_neg (hne i hi), Pi.zero_apply]
  obtain ⟨i, hic, hiT⟩ := hex
  unfold plaquetteCorners at hic
  rw [Finset.mem_image] at hic
  obtain ⟨⟨dx, dy⟩, _, hcorner⟩ := hic
  rw [mem_Ttp] at hiT
  obtain ⟨t, δ, ht1, ht2, hδ1, hδ2, hv⟩ := hiT
  obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
    plaq_of_corner s0 i0 _ T p dx dy t δ (hcorner.trans hv)
  show ∃ n : ℕ, (n:ℤ) ≤ 2 * (sideLen s0 i0 T.lev : ℤ) - 1 ∧
        p = Pt s0 i0 ⟨a, b, c, d⟩ T (ringPath (sideLen s0 i0 T.lev) n).1
          (ringPath (sideLen s0 i0 T.lev) n).2
  by_cases hin : 2 ≤ t - α ∧ t - α ≤ (sideLen s0 i0 T.lev : ℤ) - 3 ∧ -1 ≤ δ - β ∧ δ - β ≤ 0
  · exfalso
    have h1 : syndrome C (restrictTo (Ttp s0 i0 ⟨a, b, c, d⟩ T) e₀) (k, p) = σ (k, p) := by
      rw [← he₀]
      apply syndrome_eq_of_agree
      intro j hj
      rw [hp] at hj
      obtain ⟨α', β', h1, h2, h3, h4, hj'⟩ := mem_corners_Pt s0 i0 _ T _ _ j.1 hj
      have : j.1 ∈ Ttp s0 i0 ⟨a, b, c, d⟩ T := by
        rw [mem_Ttp]; exact ⟨_, _, by omega, by omega, by omega, by omega, hj'⟩
      simp only [restrictTo, if_pos this]
    rw [h1] at hg
    obtain ⟨dx', dy', hc'⟩ := corner_exists (L := L) s0 i0 ⟨a, b, c, d⟩ T (t - α) (δ - β) 0 (-(δ - β))
      (Or.inl rfl) (by omega)
    apply hσ (k, p) hg dx' dy'
    show OnLines (L := L) s0 c d (corner p dx' dy')
    rw [hp, hc']
    have : δ - β + -(δ - β) = 0 := by ring
    rw [this]
    exact onLines_Pt s0 i0 T hL a b c d _
  · obtain ⟨n, hn, hn'⟩ := ringPath_cover _ hsZ (t - α) (δ - β) (by omega) (by omega) (by omega)
      (by omega) hin
    exact ⟨n, hn, by rw [hp, hn']⟩

lemma not_on_other (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (D : Shift) (T T' : Seg)
    (hT : T.Valid i0) (hlev : T'.lev ≤ T.lev)
    (t δ : ℤ) (ht1 : 1 ≤ t) (ht2 : t ≤ (sideLen s0 i0 T.lev : ℤ) - 1) (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 2)
    (hv : Pt (L := L) s0 i0 D T t δ ∈ segVerts s0 i0 D T') : δ = 0 := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  have hsZ : (3:ℤ) ≤ (sideLen s0 i0 T.lev : ℤ) := by exact_mod_cast hs3
  rw [mem_segVerts] at hv
  obtain ⟨u, hu1, hu2, hu⟩ := hv
  have hss' : sideLen s0 i0 T.lev ∣ sideLen s0 i0 T'.lev := by
    unfold sideLen
    exact mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
  have hsL' : (sideLen s0 i0 T.lev : ℤ) ∣ (L : ℤ) := by
    rw [← hsL]; push_cast; exact dvd_mul_right _ _
  have hss'' : (sideLen s0 i0 T.lev : ℤ) ∣ (sideLen s0 i0 T'.lev : ℤ) :=
    Int.natCast_dvd_natCast.mpr hss'
  set s : ℤ := (sideLen s0 i0 T.lev : ℤ) with hs
  set s' : ℤ := (sideLen s0 i0 T'.lev : ℤ) with hs'
  have kill : ∀ x : ℤ, s ∣ x → -s < x → x < s → x = 0 := fun x hx h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd hx (by rw [abs_lt]; exact ⟨h1, h2⟩)
  unfold Pt pt at hu
  cases hv1 : T.vert <;> cases hv2 : T'.vert <;>
    simp only [hv1, hv2, Bool.false_eq_true, if_false, if_true, Φ_eq_iff] at hu <;>
    push_cast at hu <;> obtain ⟨h1, h2⟩ := hu
  · -- both horizontal
    have h3 : s ∣ (T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + δ) := dvd_trans hsL' h2
    have h4 : s ∣ (T'.ky : ℤ) * s' - (T.ky : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ δ := by
      have e : δ = ((T'.ky : ℤ) * s' - (T.ky : ℤ) * s) - ((T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + δ)) := by ring
      rw [e]; exact dvd_sub h4 h3
    exact kill δ h5 (by omega) (by omega)
  · -- T horizontal, T' vertical
    exfalso
    have h3 : s ∣ (T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + t) := dvd_trans hsL' h1
    have h4 : s ∣ (T'.kx : ℤ) * s' - (T.kx : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ t := by
      have e : t = ((T'.kx : ℤ) * s' - (T.kx : ℤ) * s) - ((T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + t)) := by ring
      rw [e]; exact dvd_sub h4 h3
    have := kill t h5 (by omega) (by omega)
    omega
  · -- T vertical, T' horizontal
    exfalso
    have h3 : s ∣ (T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + t) := dvd_trans hsL' h2
    have h4 : s ∣ (T'.ky : ℤ) * s' - (T.ky : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ t := by
      have e : t = ((T'.ky : ℤ) * s' - (T.ky : ℤ) * s) - ((T'.ky : ℤ) * s' + 0 - ((T.ky : ℤ) * s + t)) := by ring
      rw [e]; exact dvd_sub h4 h3
    have := kill t h5 (by omega) (by omega)
    omega
  · -- both vertical
    have h3 : s ∣ (T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + δ) := dvd_trans hsL' h1
    have h4 : s ∣ (T'.kx : ℤ) * s' - (T.kx : ℤ) * s :=
      dvd_sub (dvd_mul_of_dvd_right hss'' _) (dvd_mul_left _ _)
    have h5 : s ∣ δ := by
      have e : δ = ((T'.kx : ℤ) * s' - (T.kx : ℤ) * s) - ((T'.kx : ℤ) * s' + 0 - ((T.kx : ℤ) * s + δ)) := by ring
      rw [e]; exact dvd_sub h4 h3
    exact kill δ h5 (by omega) (by omega)

lemma weight_le_of_supported {q : ℕ} (e : Err L q) (V : Finset (Site L)) (h : SupportedOn e V) :
    weight e ≤ V.card * q := by
  unfold weight supp
  calc (univ.filter (fun i => e i ≠ 0)).card ≤ (V ×ˢ (univ : Finset (Fin q))).card := by
        apply card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi
        exact mem_product.mpr ⟨h i hi.2, mem_univ _⟩
    _ = V.card * q := by rw [card_product, card_univ, Fintype.card_fin]

lemma card_buffer (w s0 i0 : ℕ) (D : Shift) (T : Seg) :
    (buffer (L := L) w s0 i0 D T).card ≤ (sideLen s0 i0 T.lev - 1) * (2 * w + 1) := by
  unfold buffer
  refine card_image_le.trans ?_
  rw [card_product]
  apply Nat.mul_le_mul
  · unfold segInterior
    refine card_image_le.trans ?_
    simp
  · rw [Int.card_Icc]; omega



section Gen
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

/-- `[lo, hi] × [-1, 1]` in the coordinates of `T`. -/
noncomputable def Ttp2 (lo hi : ℤ) : Finset (Site L) :=
  ((Icc lo hi) ×ˢ (Icc (-1:ℤ) 1)).image (fun x => Pt s0 i0 D T x.1 x.2)

lemma mem_Ttp2 (lo hi : ℤ) (v : Site L) : v ∈ Ttp2 s0 i0 D T lo hi ↔
    ∃ t δ : ℤ, lo ≤ t ∧ t ≤ hi ∧ -1 ≤ δ ∧ δ ≤ 1 ∧ v = Pt s0 i0 D T t δ := by
  unfold Ttp2; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, δ⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
    exact ⟨t, δ, h.1.1, h.1.2, h.2.1, h.2.2, rfl⟩
  · rintro ⟨t, δ, h1, h2, h3, h4, rfl⟩
    refine ⟨⟨t, δ⟩, ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, h3, h4⟩

end Gen

lemma synd_f_support2 (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (lo hi : ℤ) (hlh : lo ≤ hi + 1) :
    ∀ g : Gen C L, syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) g ≠ 0 →
      ∃ n : ℕ, (n:ℤ) ≤ 2 * (hi - lo + 4) - 1 ∧
        g.2 = Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
          (ringPath (hi - lo + 4) n).2 := by
  have hsZ : (3:ℤ) ≤ hi - lo + 4 := by omega
  rintro ⟨k, p⟩ hg
  have hex : ∃ i : Qubit L C.q, i.1 ∈ plaquetteCorners p ∧
      i.1 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi := by
    by_contra hne'
    have hne : ∀ i : Qubit L C.q, i.1 ∈ plaquetteCorners p →
        i.1 ∉ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi :=
      fun i h1 h2 => hne' ⟨i, h1, h2⟩
    apply hg
    rw [syndrome_eq_of_agree _ 0 k p, syndrome_zero]
    · rfl
    · intro i hi
      simp only [restrictTo, if_neg (hne i hi), Pi.zero_apply]
  obtain ⟨i, hic, hiT⟩ := hex
  unfold plaquetteCorners at hic
  rw [Finset.mem_image] at hic
  obtain ⟨⟨dx, dy⟩, _, hcorner⟩ := hic
  rw [mem_Ttp2] at hiT
  obtain ⟨t, δ, ht1, ht2, hδ1, hδ2, hv⟩ := hiT
  obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
    plaq_of_corner s0 i0 _ T p dx dy t δ (hcorner.trans hv)
  show ∃ n : ℕ, (n:ℤ) ≤ 2 * (hi - lo + 4) - 1 ∧
        p = Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
          (ringPath (hi - lo + 4) n).2
  by_cases hin : lo ≤ t - α ∧ t - α ≤ hi - 1 ∧ -1 ≤ δ - β ∧ δ - β ≤ 0
  · exfalso
    have h1 : syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) (k, p) = σ (k, p) := by
      rw [← he₀]
      apply syndrome_eq_of_agree
      intro j hj
      rw [hp] at hj
      obtain ⟨α', β', h1, h2, h3, h4, hj'⟩ := mem_corners_Pt s0 i0 _ T _ _ j.1 hj
      have : j.1 ∈ Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi := by
        rw [mem_Ttp2]; exact ⟨_, _, by omega, by omega, by omega, by omega, hj'⟩
      simp only [restrictTo, if_pos this]
    rw [h1] at hg
    obtain ⟨dx', dy', hc'⟩ := corner_exists (L := L) s0 i0 ⟨a, b, c, d⟩ T (t - α) (δ - β) 0
      (-(δ - β)) (Or.inl rfl) (by omega)
    apply hσ (k, p) hg dx' dy'
    show OnLines (L := L) s0 c d (corner p dx' dy')
    rw [hp, hc']
    have : δ - β + -(δ - β) = 0 := by ring
    rw [this]
    exact onLines_Pt s0 i0 T hL a b c d _
  · obtain ⟨n, hn, hn'⟩ := ringPath_cover _ hsZ (t - α - (lo - 2)) (δ - β) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨n, hn, ?_⟩
    rw [hp, hn']
    congr 1; ring

/-- Clearing a block `[lo, hi] × [-1, 1]`: an operator with the syndrome of `e₀` restricted to the
block, supported on the ring around it. -/
lemma patch_interval (hS : HasStringOperators C) (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (a b c d : ℕ)
    (σ : Gen C L → ZMod 2) (hσ : ClearOfLines C s0 c d σ)
    (e₀ : Err L C.q) (he₀ : syndrome C e₀ = σ) (T : Seg) (lo hi : ℤ) (hlh : lo ≤ hi + 1) :
    ∃ o : Err L C.q,
      syndrome C o = syndrome C (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀) ∧
      ∀ i, o i ≠ 0 → ∃ t δ : ℤ, lo - 1 ≤ t ∧ t ≤ hi + 1 ∧ -2 ≤ δ ∧ δ ≤ 2 ∧
        i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧
        (δ = 0 → t = lo - 1 ∨ t = lo ∨ t = hi ∨ t = hi + 1) := by
  have hsZ : (3:ℤ) ≤ hi - lo + 4 := by omega
  obtain ⟨o, ho_supp, ho_synd⟩ := iter_transport hS
    (fun n => Pt s0 i0 ⟨a, b, c, d⟩ T ((ringPath (hi - lo + 4) n).1 + (lo - 2))
      (ringPath (hi - lo + 4) n).2)
    (2 * (hi - lo + 4) - 1).toNat
    (by
      intro n hn
      apply dualAdj_pt
      have := ringPath_adj _ hsZ n (by omega)
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [h1]; ring, h2⟩
      · right; left; exact ⟨by rw [h1]; ring, h2⟩
      · right; right; left; exact ⟨by rw [h1], h2⟩
      · right; right; right; exact ⟨by rw [h1], h2⟩)
    (2 * (hi - lo + 4) - 1).toNat 0 (by omega)
    (restrictTo (Ttp2 s0 i0 ⟨a, b, c, d⟩ T lo hi) e₀)
    (by
      intro g hg
      obtain ⟨n, hn, hn'⟩ := synd_f_support2 s0 i0 hL a b c d σ hσ e₀ he₀ T lo hi hlh g hg
      exact ⟨n, Nat.zero_le _, by omega, hn'⟩)
  refine ⟨o, ho_synd, ?_⟩
  intro i hoi
  obtain ⟨n, _, hn, hcorner⟩ := ho_supp i hoi
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := ringPath_bounds _ hsZ n (by omega)
  obtain ⟨α, β, h1, h2, h3, h4, hv⟩ := mem_corners_Pt s0 i0 _ T _ _ i.1 hcorner
  refine ⟨_, _, by omega, by omega, by omega, by omega, hv, fun h0 => ?_⟩
  have := hb5 (by omega)
  omega


lemma syndrome_sum (K : Finset ℕ) (x : ℕ → Err L C.q) :
    syndrome C (∑ k ∈ K, x k) = ∑ k ∈ K, syndrome C (x k) := by
  refine Finset.induction_on K ?_ ?_
  · simp [syndrome_zero]
  · intro k K hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk, syndrome_add, ih]

lemma weight_add_le {q : ℕ} (x y : Err L q) : weight (x + y) ≤ weight x + weight y := by
  unfold weight supp
  calc (univ.filter (fun i => (x + y) i ≠ 0)).card ≤
        (univ.filter (fun i => x i ≠ 0) ∪ univ.filter (fun i => y i ≠ 0)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
        by_contra h
        rw [not_or, not_not, not_not] at h
        rw [h.1, h.2, add_zero] at hi
        exact hi rfl
    _ ≤ _ := card_union_le _ _

lemma weight_sum_le {q : ℕ} (K : Finset ℕ) (x : ℕ → Err L q) :
    weight (∑ k ∈ K, x k) ≤ ∑ k ∈ K, weight (x k) := by
  refine Finset.induction_on K ?_ ?_
  · simp [weight, supp]
  · intro k K hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (weight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma weight_restrict_le {q : ℕ} (V : Finset (Site L)) (x : Err L q) :
    weight (restrictTo V x) ≤ weight x := by
  unfold weight supp
  apply card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h2 := hi.2
  unfold restrictTo at h2
  split_ifs at h2
  · exact h2
  · exact absurd rfl h2

lemma card_block (s0 i0 : ℕ) (D : Shift) (T : Seg) (x y u v : ℤ) :
    (((Icc x y) ×ˢ (Icc u v)).image (fun z => Pt (L := L) s0 i0 D T z.1 z.2)).card ≤
      (y + 1 - x).toNat * (v + 1 - u).toNat := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc, Int.card_Icc]

end L11

namespace TC
variable {L : ℕ} [NeZero L]

def single (i : Qubit L toricCode.q) (P : Pauli1) : Err L toricCode.q :=
  fun i' => if i' = i then P else 0

def g0 : Fin toricCode.nGen := ⟨0, by decide⟩
def g1 : Fin toricCode.nGen := ⟨1, by decide⟩
def q0 : Fin toricCode.q := ⟨0, by decide⟩
def q1 : Fin toricCode.q := ⟨1, by decide⟩
def X : Pauli1 := (1, 0)
def Z : Pauli1 := (0, 1)

lemma synd_single (v : Site L) (j : Fin toricCode.q) (P : Pauli1) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (single (v, j) P) (k, p) =
      ∑ t : Fin 2 × Fin 2, if p = (v.1 - ((t.1 : ℕ) : ZMod L), v.2 - ((t.2 : ℕ) : ZMod L)) then
        ((toricCode.template k t.1 t.2 j).1 * P.2 + (toricCode.template k t.1 t.2 j).2 * P.1) else 0 := by
  unfold syndrome symp
  rw [Finset.sum_eq_single (v, j)]
  · simp only [single, if_true, gen]
    rw [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have : (v = corner p t.1 t.2) ↔ (p = (v.1 - ((t.1 : ℕ) : ZMod L), v.2 - ((t.2 : ℕ) : ZMod L))) := by
      unfold corner
      constructor
      · rintro rfl; ext <;> simp
      · rintro rfl; ext <;> simp
    by_cases h : v = corner p t.1 t.2
    · rw [if_pos h, if_pos (this.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; simp
  · intro b _ hb; simp [single, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kcases (k : Fin toricCode.nGen) : k = g0 ∨ k = g1 := by
  rcases k with ⟨k, hk⟩
  have : k < 2 := hk
  interval_cases k
  · left; rfl
  · right; rfl

lemma sX0 (v : Site L) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (single (v, q0) X) (k, p) =
      if k = g1 then ((if p = v then 1 else 0) + (if p = (v.1, v.2 - 1) then 1 else 0)) else 0 := by
  rw [synd_single, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rcases kcases k with rfl | rfl <;> simp [toricCode, g0, g1, q0, X]


lemma sX1 (v : Site L) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (single (v, q1) X) (k, p) =
      if k = g1 then ((if p = v then 1 else 0) + (if p = (v.1 - 1, v.2) then 1 else 0)) else 0 := by
  rw [synd_single, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rcases kcases k with rfl | rfl <;> simp [toricCode, g0, g1, q1, X]

lemma sZ0 (v : Site L) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (single (v, q0) Z) (k, p) =
      if k = g0 then ((if p = (v.1 - 1, v.2 - 1) then 1 else 0) +
        (if p = (v.1, v.2 - 1) then 1 else 0)) else 0 := by
  rw [synd_single, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rcases kcases k with rfl | rfl <;> simp [toricCode, g0, g1, q0, Z] <;> ring

lemma sZ1 (v : Site L) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (single (v, q1) Z) (k, p) =
      if k = g0 then ((if p = (v.1 - 1, v.2 - 1) then 1 else 0) +
        (if p = (v.1 - 1, v.2) then 1 else 0)) else 0 := by
  rw [synd_single, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rcases kcases k with rfl | rfl <;> simp [toricCode, g0, g1, q1, Z] <;> ring

lemma jcases (j : Fin toricCode.q) : j = q0 ∨ j = q1 := by
  rcases j with ⟨j, hj⟩
  have : j < 2 := hj
  interval_cases j
  · left; rfl
  · right; rfl

lemma sum_gen (k : Fin toricCode.nGen) (i : Qubit L toricCode.q) :
    ∑ p : Site L, gen toricCode L (k, p) i = 0 := by
  obtain ⟨v, j⟩ := i
  simp only [gen]
  rw [Finset.sum_comm]
  have h1 : ∀ t : Fin 2 × Fin 2, (∑ p : Site L, if v = corner p t.1 t.2 then
      toricCode.template k t.1 t.2 j else 0) = toricCode.template k t.1 t.2 j := by
    intro t
    have : ∀ p : Site L, (v = corner p t.1 t.2) ↔
        (p = (v.1 - ((t.1 : ℕ) : ZMod L), v.2 - ((t.2 : ℕ) : ZMod L))) := by
      intro p
      unfold corner
      constructor
      · rintro rfl; ext <;> simp
      · rintro rfl; ext <;> simp
    simp only [this]
    rw [Finset.sum_ite_eq']
    simp
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rcases kcases k with rfl | rfl <;> rcases jcases j with rfl | rfl <;>
    simp [toricCode, g0, g1, q0, q1] <;> decide

lemma parity (e : Err L toricCode.q) (k : Fin toricCode.nGen) :
    ∑ p : Site L, syndrome toricCode e (k, p) = 0 := by
  simp only [syndrome, symp]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Prod.fst_sum, ← Prod.snd_sum,
    sum_gen]
  simp

end TC


namespace TC
open L11
variable {L : ℕ} [NeZero L]

/-- Greedy routing along a list of moves `src n → tgt n` by the operators `op n`. -/
lemma route {C : TTICode} (N : ℕ) (src tgt : ℕ → Gen C L) (op : ℕ → Err L C.q)
    (Sink : Gen C L → Prop)
    (hop1 : ∀ n < N, syndrome C (op n) (src n) = 1)
    (hop2 : ∀ n < N, ∀ g, syndrome C (op n) g ≠ 0 → g = src n ∨ g = tgt n)
    (htgt : ∀ n < N, Sink (tgt n) ∨ ∃ m, n < m ∧ m < N ∧ tgt n = src m) :
    ∀ j k, k + j = N → ∀ f : Err L C.q,
      (∀ g, syndrome C f g ≠ 0 → Sink g ∨ ∃ m, k ≤ m ∧ m < N ∧ g = src m) →
      ∃ o : Err L C.q, (∀ i, o i ≠ 0 → ∃ m, k ≤ m ∧ m < N ∧ op m i ≠ 0) ∧
        (∀ g, syndrome C (f + o) g ≠ 0 → Sink g) := by
  intro j
  induction j with
  | zero =>
    intro k hk f hf
    refine ⟨0, fun i hi => absurd rfl hi, ?_⟩
    intro g hg
    rw [add_zero] at hg
    rcases hf g hg with h | ⟨m, h1, h2, _⟩
    · exact h
    · omega
  | succ j ih =>
    intro k hk f hf
    have hkN : k < N := by omega
    set c := syndrome C f (src k) with hc
    set o₁ : Err L C.q := if c = 0 then 0 else op k with ho₁
    obtain ⟨o', ho's, ho'g⟩ := ih (k+1) (by omega) (f + o₁) (by
      intro g hg
      rw [syndrome_add] at hg
      simp only [Pi.add_apply] at hg
      by_cases hgs : g = src k
      · exfalso; apply hg
        rw [hgs, ← hc, ho₁]
        by_cases hc0 : c = 0
        · rw [if_pos hc0, hc0, syndrome_zero]; rfl
        · rw [if_neg hc0, hop1 k hkN]
          have : c = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this c hc0
          rw [this]; rfl
      · by_cases ho : syndrome C o₁ g = 0
        · rw [ho, add_zero] at hg
          rcases hf g hg with h | ⟨m, h1, h2, h3⟩
          · exact Or.inl h
          · have : m ≠ k := by rintro rfl; exact hgs h3
            exact Or.inr ⟨m, by omega, h2, h3⟩
        · have ho' : syndrome C (op k) g ≠ 0 := by
            intro h; apply ho
            rw [ho₁]; split_ifs
            · rw [syndrome_zero]; rfl
            · exact h
          rcases hop2 k hkN g ho' with h | h
          · exact absurd h hgs
          · rcases htgt k hkN with h' | ⟨m, h1, h2, h3⟩
            · exact Or.inl (h ▸ h')
            · exact Or.inr ⟨m, by omega, h2, h ▸ h3⟩)
    refine ⟨o₁ + o', ?_, ?_⟩
    · intro i hi
      simp only [Pi.add_apply] at hi
      by_cases h : o₁ i = 0
      · rw [h, zero_add] at hi
        obtain ⟨m, h1, h2, h3⟩ := ho's i hi
        exact ⟨m, by omega, h2, h3⟩
      · refine ⟨k, le_refl _, hkN, ?_⟩
        intro h'
        apply h
        rw [ho₁]; split_ifs
        · rfl
        · exact h'
    · intro g hg
      apply ho'g g
      rw [add_assoc]; exact hg

section Frame
variable (s0 i0 : ℕ) (D : Shift) (T : Seg)

def jA : Fin toricCode.q := if T.vert then q1 else q0
def jP : Fin toricCode.q := if T.vert then q0 else q1

lemma h10 (t δ : ℤ) : ((Pt (L := L) s0 i0 D T t δ).1 - 1, (Pt (L := L) s0 i0 D T t δ).2) =
    if T.vert then Pt s0 i0 D T t (δ - 1) else Pt s0 i0 D T (t - 1) δ := by
  unfold Pt pt Φ
  cases T.vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]; constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]; constructor <;> push_cast <;> ring

lemma h01 (t δ : ℤ) : ((Pt (L := L) s0 i0 D T t δ).1, (Pt (L := L) s0 i0 D T t δ).2 - 1) =
    if T.vert then Pt s0 i0 D T (t - 1) δ else Pt s0 i0 D T t (δ - 1) := by
  unfold Pt pt Φ
  cases T.vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]; constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]; constructor <;> push_cast <;> ring

lemma h11 (t δ : ℤ) : ((Pt (L := L) s0 i0 D T t δ).1 - 1, (Pt (L := L) s0 i0 D T t δ).2 - 1) =
    Pt s0 i0 D T (t - 1) (δ - 1) := by
  unfold Pt pt Φ
  cases T.vert
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]; constructor <;> push_cast <;> ring
  · simp only [if_true, Prod.mk.injEq]; constructor <;> push_cast <;> ring

/-- The operator of a move: `X` (type-1 moves) or `Z` (type-0 moves) on the along (`A`) or
across (`B`) edge at `Pt t δ`. -/
def opOf (isX isA : Bool) (t δ : ℤ) : Err L toricCode.q :=
  single (Pt s0 i0 D T t δ, if isA then jA T else jP T) (if isX then X else Z)

/-- The two plaquettes whose syndrome bits the operator flips. -/
def fl1 (isX isA : Bool) (t δ : ℤ) : ℤ × ℤ :=
  if isX then (t, δ) else (t - 1, δ - 1)
def fl2 (isX isA : Bool) (t δ : ℤ) : ℤ × ℤ :=
  if isX then (if isA then (t, δ - 1) else (t - 1, δ)) else (if isA then (t, δ - 1) else (t - 1, δ))

lemma synd_opOf (isX isA : Bool) (t δ : ℤ) (k : Fin toricCode.nGen) (p : Site L) :
    syndrome toricCode (opOf s0 i0 D T isX isA t δ) (k, p) =
      if k = (if isX then g1 else g0) then
        ((if p = Pt s0 i0 D T (fl1 isX isA t δ).1 (fl1 isX isA t δ).2 then 1 else 0) +
          (if p = Pt s0 i0 D T (fl2 isX isA t δ).1 (fl2 isX isA t δ).2 then 1 else 0)) else 0 := by
  unfold opOf fl1 fl2 jA jP
  cases isX <;> cases isA <;> cases hv : T.vert <;>
    simp only [hv, Bool.false_eq_true, if_false, if_true, sX0, sX1, sZ0, sZ1, h10, h01, h11]

end Frame
end TC

namespace TCT
open TC

structure Mv where
  isX : Bool
  isA : Bool
  t : ℤ
  δ : ℤ
  src : ℤ × ℤ
  tgt : ℤ × ℤ

def mv1 (s : ℤ) (n : ℤ) : Mv :=
  if n = 0 then ⟨true, false, 1, 0, (0, 0), (1, 0)⟩
  else if n = 1 then ⟨true, false, 1, -1, (0, -1), (1, -1)⟩
  else if n ≤ s - 1 then ⟨true, true, n, 1, (n, 0), (n, 1)⟩
  else if n ≤ 2 * s - 3 then ⟨true, false, 2 * s - 1 - n, 1, (2 * s - 1 - n, 1), (2 * s - 2 - n, 1)⟩
  else if n = 2 * s - 2 then ⟨true, true, 1, 1, (1, 1), (1, 0)⟩
  else if n = 2 * s - 1 then ⟨true, true, 1, 0, (1, 0), (1, -1)⟩
  else ⟨true, false, 3 * s - 1 - n, -1, (3 * s - 1 - n, -1), (3 * s - 2 - n, -1)⟩

def mv0 (s : ℤ) (n : ℤ) : Mv :=
  if n = 0 then ⟨false, true, s - 1, 0, (s - 1, -1), (s - 2, -1)⟩
  else if n ≤ s - 2 then ⟨false, false, n, -1, (n - 1, -1), (n - 1, -2)⟩
  else if n ≤ 2 * s - 4 then ⟨false, true, n - s + 2, -1, (n - s + 1, -2), (n - s + 2, -2)⟩
  else if n = 2 * s - 3 then ⟨false, false, s - 1, -1, (s - 2, -2), (s - 2, -1)⟩
  else if n = 2 * s - 2 then ⟨false, false, s - 1, 0, (s - 2, -1), (s - 2, 0)⟩
  else if n = 2 * s - 1 then ⟨false, true, s - 1, 1, (s - 1, 0), (s - 2, 0)⟩
  else ⟨false, true, n - 2 * s + 1, 1, (n - 2 * s, 0), (n - 2 * s + 1, 0)⟩

def mv (s : ℤ) (n : ℕ) : Mv := if (n : ℤ) < 3 * s - 2 then mv1 s n else mv0 s (n - (3 * s - 2))

lemma mv1_isX (s n : ℤ) : (mv1 s n).isX = true := by
  unfold mv1; split_ifs <;> rfl

lemma mv0_isX (s n : ℤ) : (mv0 s n).isX = false := by
  unfold mv0; split_ifs <;> rfl

lemma mv1_valid (s n : ℤ) :
    ((mv1 s n).src = fl1 true (mv1 s n).isA (mv1 s n).t (mv1 s n).δ ∧
      (mv1 s n).tgt = fl2 true (mv1 s n).isA (mv1 s n).t (mv1 s n).δ) ∨
    ((mv1 s n).src = fl2 true (mv1 s n).isA (mv1 s n).t (mv1 s n).δ ∧
      (mv1 s n).tgt = fl1 true (mv1 s n).isA (mv1 s n).t (mv1 s n).δ) := by
  unfold mv1
  split_ifs <;> simp [fl1, fl2] <;> omega

lemma mv0_valid (s n : ℤ) :
    ((mv0 s n).src = fl1 false (mv0 s n).isA (mv0 s n).t (mv0 s n).δ ∧
      (mv0 s n).tgt = fl2 false (mv0 s n).isA (mv0 s n).t (mv0 s n).δ) ∨
    ((mv0 s n).src = fl2 false (mv0 s n).isA (mv0 s n).t (mv0 s n).δ ∧
      (mv0 s n).tgt = fl1 false (mv0 s n).isA (mv0 s n).t (mv0 s n).δ) := by
  unfold mv0
  split_ifs <;> simp [fl1, fl2] <;> omega

lemma mv1_bounds (s : ℤ) (hs : 3 ≤ s) (n : ℤ) (h0 : 0 ≤ n) (hn : n ≤ 3 * s - 3) :
    1 ≤ (mv1 s n).t ∧ (mv1 s n).t ≤ s - 1 ∧ -1 ≤ (mv1 s n).δ ∧ (mv1 s n).δ ≤ 1 ∧
    ((mv1 s n).δ = 0 → (mv1 s n).t = 1) ∧
    -1 ≤ (mv1 s n).src.1 ∧ (mv1 s n).src.1 ≤ s ∧ -2 ≤ (mv1 s n).src.2 ∧ (mv1 s n).src.2 ≤ 1 ∧
    -1 ≤ (mv1 s n).tgt.1 ∧ (mv1 s n).tgt.1 ≤ s ∧ -2 ≤ (mv1 s n).tgt.2 ∧ (mv1 s n).tgt.2 ≤ 1 := by
  unfold mv1
  split_ifs <;> dsimp only <;> omega

lemma mv0_bounds (s : ℤ) (hs : 3 ≤ s) (n : ℤ) (h0 : 0 ≤ n) (hn : n ≤ 3 * s - 3) :
    1 ≤ (mv0 s n).t ∧ (mv0 s n).t ≤ s - 1 ∧ -1 ≤ (mv0 s n).δ ∧ (mv0 s n).δ ≤ 1 ∧
    ((mv0 s n).δ = 0 → (mv0 s n).t = s - 1) ∧
    -1 ≤ (mv0 s n).src.1 ∧ (mv0 s n).src.1 ≤ s ∧ -2 ≤ (mv0 s n).src.2 ∧ (mv0 s n).src.2 ≤ 1 ∧
    -1 ≤ (mv0 s n).tgt.1 ∧ (mv0 s n).tgt.1 ≤ s ∧ -2 ≤ (mv0 s n).tgt.2 ∧ (mv0 s n).tgt.2 ≤ 1 := by
  unfold mv0
  split_ifs <;> dsimp only <;> omega



lemma a1 (s n : ℤ) (h : n = 0) : mv1 s n = ⟨true, false, 1, 0, (0, 0), (1, 0)⟩ := by
  unfold mv1; rw [if_pos h]
lemma a2 (s n : ℤ) (h : n = 1) : mv1 s n = ⟨true, false, 1, -1, (0, -1), (1, -1)⟩ := by
  unfold mv1; rw [if_neg (by omega), if_pos h]
lemma a3 (s n : ℤ) (h1 : 2 ≤ n) (h2 : n ≤ s - 1) : mv1 s n = ⟨true, true, n, 1, (n, 0), (n, 1)⟩ := by
  unfold mv1; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
lemma a4 (s n : ℤ) (h1 : s ≤ n) (h2 : n ≤ 2 * s - 3) :
    mv1 s n = ⟨true, false, 2 * s - 1 - n, 1, (2 * s - 1 - n, 1), (2 * s - 2 - n, 1)⟩ := by
  have : 0 < s := by omega
  unfold mv1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
lemma a5 (s n : ℤ) (hs : 3 ≤ s) (h : n = 2 * s - 2) : mv1 s n = ⟨true, true, 1, 1, (1, 1), (1, 0)⟩ := by
  unfold mv1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
lemma a6 (s n : ℤ) (hs : 3 ≤ s) (h : n = 2 * s - 1) : mv1 s n = ⟨true, true, 1, 0, (1, 0), (1, -1)⟩ := by
  unfold mv1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h]
lemma a7 (s n : ℤ) (hs : 3 ≤ s) (h : 2 * s ≤ n) :
    mv1 s n = ⟨true, false, 3 * s - 1 - n, -1, (3 * s - 1 - n, -1), (3 * s - 2 - n, -1)⟩ := by
  unfold mv1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

lemma b1 (s n : ℤ) (h : n = 0) : mv0 s n = ⟨false, true, s - 1, 0, (s - 1, -1), (s - 2, -1)⟩ := by
  unfold mv0; rw [if_pos h]
lemma b2 (s n : ℤ) (h1 : 1 ≤ n) (h2 : n ≤ s - 2) :
    mv0 s n = ⟨false, false, n, -1, (n - 1, -1), (n - 1, -2)⟩ := by
  unfold mv0; rw [if_neg (by omega), if_pos h2]
lemma b3 (s n : ℤ) (h1 : s - 1 ≤ n) (h2 : n ≤ 2 * s - 4) :
    mv0 s n = ⟨false, true, n - s + 2, -1, (n - s + 1, -2), (n - s + 2, -2)⟩ := by
  unfold mv0; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
lemma b4 (s n : ℤ) (hs : 3 ≤ s) (h : n = 2 * s - 3) :
    mv0 s n = ⟨false, false, s - 1, -1, (s - 2, -2), (s - 2, -1)⟩ := by
  unfold mv0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
lemma b5 (s n : ℤ) (hs : 3 ≤ s) (h : n = 2 * s - 2) :
    mv0 s n = ⟨false, false, s - 1, 0, (s - 2, -1), (s - 2, 0)⟩ := by
  unfold mv0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
lemma b6 (s n : ℤ) (hs : 3 ≤ s) (h : n = 2 * s - 1) :
    mv0 s n = ⟨false, true, s - 1, 1, (s - 1, 0), (s - 2, 0)⟩ := by
  unfold mv0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h]
lemma b7 (s n : ℤ) (hs : 3 ≤ s) (h : 2 * s ≤ n) :
    mv0 s n = ⟨false, true, n - 2 * s + 1, 1, (n - 2 * s, 0), (n - 2 * s + 1, 0)⟩ := by
  unfold mv0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

lemma mv1_tgt (s : ℤ) (hs : 3 ≤ s) (n : ℤ) (h0 : 0 ≤ n) (hn : n ≤ 3 * s - 3) :
    (mv1 s n).tgt = (1, -1) ∨ ∃ m, n < m ∧ m ≤ 3 * s - 3 ∧ (mv1 s m).src = (mv1 s n).tgt := by
  rcases (show n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ s - 1) ∨ (s ≤ n ∧ n ≤ 2 * s - 4) ∨ n = 2 * s - 3 ∨
      n = 2 * s - 2 ∨ n = 2 * s - 1 ∨ (2 * s ≤ n ∧ n ≤ 3 * s - 4) ∨ n = 3 * s - 3 by omega)
    with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h | h | ⟨h, h'⟩ | h
  · right; refine ⟨2 * s - 1, by omega, by omega, ?_⟩
    rw [a1 s n h, a6 s _ hs rfl]
  · left; rw [a2 s n h]
  · right; refine ⟨2 * s - 1 - n, by omega, by omega, ?_⟩
    rw [a3 s n h h', a4 s _ (by omega) (by omega)]; simp
  · right; refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [a4 s n h (by omega), a4 s _ (by omega) (by omega)]; simp; ring
  · right; refine ⟨2 * s - 2, by omega, by omega, ?_⟩
    rw [a4 s n (by omega) (by omega), a5 s _ hs rfl]; simp; omega
  · right; refine ⟨2 * s - 1, by omega, by omega, ?_⟩
    rw [a5 s n hs h, a6 s _ hs rfl]
  · left; rw [a6 s n hs h]
  · right; refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [a7 s n hs h, a7 s _ hs (by omega)]; simp; ring
  · left; rw [a7 s n hs (by omega)]; simp; omega

lemma mv0_tgt (s : ℤ) (hs : 3 ≤ s) (n : ℤ) (h0 : 0 ≤ n) (hn : n ≤ 3 * s - 3) :
    (mv0 s n).tgt = (s - 2, 0) ∨ ∃ m, n < m ∧ m ≤ 3 * s - 3 ∧ (mv0 s m).src = (mv0 s n).tgt := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n ≤ s - 2) ∨ (s - 1 ≤ n ∧ n ≤ 2 * s - 5) ∨ n = 2 * s - 4 ∨
      n = 2 * s - 3 ∨ n = 2 * s - 2 ∨ n = 2 * s - 1 ∨ (2 * s ≤ n ∧ n ≤ 3 * s - 4) ∨ n = 3 * s - 3 by omega)
    with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h | h | h | ⟨h, h'⟩ | h
  · right; refine ⟨2 * s - 2, by omega, by omega, ?_⟩
    rw [b1 s n h, b5 s _ hs rfl]
  · right; refine ⟨n + s - 2, by omega, by omega, ?_⟩
    rw [b2 s n h h', b3 s _ (by omega) (by omega)]; simp; ring
  · right; refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [b3 s n h (by omega), b3 s _ (by omega) (by omega)]; simp; ring
  · right; refine ⟨2 * s - 3, by omega, by omega, ?_⟩
    rw [b3 s n (by omega) (by omega), b4 s _ hs rfl]; simp; omega
  · right; refine ⟨2 * s - 2, by omega, by omega, ?_⟩
    rw [b4 s n hs h, b5 s _ hs rfl]
  · left; rw [b5 s n hs h]
  · left; rw [b6 s n hs h]
  · right; refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [b7 s n hs h, b7 s _ hs (by omega)]; simp; ring
  · left; rw [b7 s n hs (by omega)]; simp; omega

lemma mv1_cover (s : ℤ) (hs : 3 ≤ s) (t δ : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ s - 1) (hδ : δ = -1 ∨ δ = 0) :
    (t, δ) = (1, -1) ∨ ∃ n, 0 ≤ n ∧ n ≤ 3 * s - 3 ∧ (mv1 s n).src = (t, δ) := by
  rcases hδ with rfl | rfl
  · rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h | h | h
    · right; refine ⟨1, by omega, by omega, ?_⟩
      rw [a2 s 1 rfl, h]
    · left; rw [h]
    · right; refine ⟨3 * s - 1 - t, by omega, by omega, ?_⟩
      rw [a7 s _ hs (by omega)]; simp
  · rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h | h | h
    · right; refine ⟨0, by omega, by omega, ?_⟩
      rw [a1 s 0 rfl, h]
    · right; refine ⟨2 * s - 1, by omega, by omega, ?_⟩
      rw [a6 s _ hs rfl, h]
    · right; refine ⟨t, by omega, by omega, ?_⟩
      rw [a3 s t h h1]

lemma mv0_cover (s : ℤ) (hs : 3 ≤ s) (t δ : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ s - 1) (hδ : δ = -1 ∨ δ = 0) :
    (t, δ) = (s - 2, 0) ∨ ∃ n, 0 ≤ n ∧ n ≤ 3 * s - 3 ∧ (mv0 s n).src = (t, δ) := by
  rcases hδ with rfl | rfl
  · rcases (show t ≤ s - 3 ∨ t = s - 2 ∨ t = s - 1 by omega) with h | h | h
    · right; refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [b2 s _ (by omega) (by omega)]; simp
    · right; refine ⟨2 * s - 2, by omega, by omega, ?_⟩
      rw [b5 s _ hs rfl, h]
    · right; refine ⟨0, by omega, by omega, ?_⟩
      rw [b1 s 0 rfl, h]
  · rcases (show t ≤ s - 3 ∨ t = s - 2 ∨ t = s - 1 by omega) with h | h | h
    · right; refine ⟨t + 2 * s, by omega, by omega, ?_⟩
      rw [b7 s _ hs (by omega)]; simp
    · left; rw [h]
    · right; refine ⟨2 * s - 1, by omega, by omega, ?_⟩
      rw [b6 s _ hs rfl, h]

end TCT

namespace P7
open L11 TC TCT

variable {L : ℕ} [NeZero L]

/-- The combined move table: type-1 moves, then type-0 moves. -/
def M (s : ℤ) (n : ℕ) : Mv := if (n : ℤ) < 3 * s - 2 then mv1 s n else mv0 s (n - (3 * s - 2))

lemma M_facts (s : ℤ) (hs : 3 ≤ s) (n : ℕ) (hn : (n : ℤ) < 6 * s - 4) :
    (((M s n).src = fl1 (M s n).isX (M s n).isA (M s n).t (M s n).δ ∧
        (M s n).tgt = fl2 (M s n).isX (M s n).isA (M s n).t (M s n).δ) ∨
      ((M s n).src = fl2 (M s n).isX (M s n).isA (M s n).t (M s n).δ ∧
        (M s n).tgt = fl1 (M s n).isX (M s n).isA (M s n).t (M s n).δ)) ∧
    1 ≤ (M s n).t ∧ (M s n).t ≤ s - 1 ∧ -1 ≤ (M s n).δ ∧ (M s n).δ ≤ 1 ∧
    ((M s n).δ = 0 → (M s n).t = 1 ∨ (M s n).t = s - 1) ∧
    -1 ≤ (M s n).src.1 ∧ (M s n).src.1 ≤ s ∧ -2 ≤ (M s n).src.2 ∧ (M s n).src.2 ≤ 1 ∧
    -1 ≤ (M s n).tgt.1 ∧ (M s n).tgt.1 ≤ s ∧ -2 ≤ (M s n).tgt.2 ∧ (M s n).tgt.2 ≤ 1 := by
  unfold M
  split_ifs with h
  · have hv := mv1_valid s n
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := mv1_bounds s hs n (by omega) (by omega)
    rw [mv1_isX]
    exact ⟨hv, b1, b2, b3, b4, fun h0 => Or.inl (b5 h0), b6, b7, b8, b9, b10, b11, b12, b13⟩
  · have hv := mv0_valid s (n - (3 * s - 2))
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ :=
      mv0_bounds s hs (n - (3 * s - 2)) (by omega) (by omega)
    rw [mv0_isX]
    exact ⟨hv, b1, b2, b3, b4, fun h0 => Or.inr (b5 h0), b6, b7, b8, b9, b10, b11, b12, b13⟩

lemma fl_ne (isX isA : Bool) (t δ : ℤ) : fl1 isX isA t δ ≠ fl2 isX isA t δ := by
  unfold fl1 fl2
  cases isX <;> cases isA <;> simp <;> omega

lemma fl_bounds (isX isA : Bool) (t δ : ℤ) :
    t - 1 ≤ (fl1 isX isA t δ).1 ∧ (fl1 isX isA t δ).1 ≤ t ∧ δ - 1 ≤ (fl1 isX isA t δ).2 ∧
      (fl1 isX isA t δ).2 ≤ δ ∧
    t - 1 ≤ (fl2 isX isA t δ).1 ∧ (fl2 isX isA t δ).1 ≤ t ∧ δ - 1 ≤ (fl2 isX isA t δ).2 ∧
      (fl2 isX isA t δ).2 ≤ δ := by
  unfold fl1 fl2
  cases isX <;> cases isA <;> simp

end P7

namespace P7
open L11 TC TCT
variable {L : ℕ} [NeZero L]

lemma ite_sum_one (x y : Prop) [Decidable x] [Decidable y] (h : x ∧ ¬ y ∨ ¬ x ∧ y) :
    ((if x then (1 : ZMod 2) else 0) + (if y then 1 else 0)) = 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma opOf_supp (s0 i0 : ℕ) (D : Shift) (T : Seg) (isX isA : Bool) (t δ : ℤ)
    (i : Qubit L toricCode.q) (h : opOf s0 i0 D T isX isA t δ i ≠ 0) : i.1 = Pt s0 i0 D T t δ := by
  unfold opOf single at h
  by_contra hne
  apply h
  apply if_neg
  intro heq; apply hne; rw [heq]

lemma M_lt (s : ℤ) (n : ℕ) (h : (n : ℤ) < 3 * s - 2) : M s n = mv1 s n := by
  unfold M; rw [if_pos h]

lemma M_ge (s : ℤ) (n : ℕ) (h : ¬ (n : ℤ) < 3 * s - 2) : M s n = mv0 s (n - (3 * s - 2)) := by
  unfold M; rw [if_neg h]

theorem main7 (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (a b c d : ℕ)
    (e₀ : Err L toricCode.q) (T : Seg) (hT : T.Valid i0) :
    ∃ e' : Err L toricCode.q,
        SupportedOn e' (buffer 1 s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome toricCode e' =
          syndrome toricCode (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤ (6 : ℝ) * (sideLen s0 i0 T.lev : ℝ) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤ 4 ∧
        ∀ T' : Seg, T'.Valid i0 → T' ≠ T → T'.lev ≤ T.lev →
          ∀ i : Qubit L toricCode.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T' →
            i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (sideLen s0 i0 T.lev : ℤ) = s := ⟨_, rfl⟩
  have hsZ : 3 ≤ s := by rw [← hs]; exact_mod_cast hs3
  have hLZ : 2 * s ≤ (L : ℤ) := by rw [← hs]; exact_mod_cast h2s
  have inj : ∀ x y : ℤ × ℤ, -1 ≤ x.1 → x.1 ≤ s → -2 ≤ x.2 → x.2 ≤ 2 → -1 ≤ y.1 → y.1 ≤ s →
      -2 ≤ y.2 → y.2 ≤ 2 →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T x.1 x.2 = Pt s0 i0 ⟨a, b, c, d⟩ T y.1 y.2 → x = y := by
    intro x y h1 h2 h3 h4 h5 h6 h7 h8 h
    unfold Pt at h
    rw [pt_eq_iff] at h
    exact Prod.ext (eq_of_dvd_of_bound h.1 (by omega) (by omega))
      (eq_of_dvd_of_bound h.2 (by omega) (by omega))
  obtain ⟨src, hsrc⟩ : ∃ f : ℕ → Gen toricCode L, ∀ n, f n = (if (M s n).isX then g1 else g0,
      Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).src.1 (M s n).src.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨tgt, htgt⟩ : ∃ f : ℕ → Gen toricCode L, ∀ n, f n = (if (M s n).isX then g1 else g0,
      Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).tgt.1 (M s n).tgt.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨op, hop⟩ : ∃ f : ℕ → Err L toricCode.q, ∀ n, f n =
      opOf s0 i0 ⟨a, b, c, d⟩ T (M s n).isX (M s n).isA (M s n).t (M s n).δ := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 6 * s - 4 := ⟨(6 * s - 4).toNat, by omega⟩
  -- the operator of move `n` flips exactly `src n` and `tgt n`
  have hsyn : ∀ n < N, ∀ k p, syndrome toricCode (op n) (k, p) =
      if k = (if (M s n).isX then g1 else g0) then
        ((if p = Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).src.1 (M s n).src.2 then 1 else 0) +
          (if p = Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).tgt.1 (M s n).tgt.2 then 1 else 0)) else 0 := by
    intro n hn k p
    rw [hop, synd_opOf]
    obtain ⟨hv, -⟩ := M_facts s hsZ n (by omega)
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  have hne : ∀ n < N, Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T (M s n).src.1 (M s n).src.2 ≠
      Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).tgt.1 (M s n).tgt.2 := by
    intro n hn h
    obtain ⟨hv, -, -, -, -, -, b6, b7, b8, b9, b10, b11, b12, b13⟩ := M_facts s hsZ n (by omega)
    have := inj _ _ b6 b7 b8 (by omega) b10 b11 b12 (by omega) h
    have hfl := fl_ne (M s n).isX (M s n).isA (M s n).t (M s n).δ
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfl (h1 ▸ h2 ▸ this)
    · exact hfl (h1 ▸ h2 ▸ this.symm)
  have hop1 : ∀ n < N, syndrome toricCode (op n) (src n) = 1 := by
    intro n hn
    rw [hsrc, hsyn n hn, if_pos rfl]
    exact ite_sum_one _ _ (Or.inl ⟨rfl, hne n hn⟩)
  have hop2 : ∀ n < N, ∀ g, syndrome toricCode (op n) g ≠ 0 → g = src n ∨ g = tgt n := by
    rintro n hn ⟨k, p⟩ hg
    rw [hsyn n hn] at hg
    by_cases hk : k = (if (M s n).isX then g1 else g0)
    · rw [if_pos hk] at hg
      by_cases h1 : p = Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).src.1 (M s n).src.2
      · left; rw [hsrc, hk, h1]
      · by_cases h2 : p = Pt s0 i0 ⟨a, b, c, d⟩ T (M s n).tgt.1 (M s n).tgt.2
        · right; rw [htgt, hk, h2]
        · exfalso; apply hg; rw [if_neg h1, if_neg h2]; rfl
    · rw [if_neg hk] at hg; exact absurd rfl hg

  have hSink : ∀ n < N, (∀ g, g = tgt n → g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T 1 (-1)) ∨
      g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (s - 2) 0)) ∨ ∃ m, n < m ∧ m < N ∧ tgt n = src m := by
    intro n hn
    by_cases h : (n : ℤ) < 3 * s - 2
    · rcases mv1_tgt s hsZ n (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; intro g hg; left
        rw [hg, htgt, M_lt s n h, mv1_isX, h1]; rfl
      · right
        refine ⟨m.toNat, by omega, by omega, ?_⟩
        rw [htgt, hsrc, M_lt s n h, M_lt s m.toNat (by omega), mv1_isX, mv1_isX,
          show ((m.toNat : ℕ) : ℤ) = m by omega, h3]
    · rcases mv0_tgt s hsZ (n - (3 * s - 2)) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; intro g hg; right
        rw [hg, htgt, M_ge s n h, mv0_isX, h1]; rfl
      · right
        refine ⟨(m + (3 * s - 2)).toNat, by omega, by omega, ?_⟩
        rw [htgt, hsrc, M_ge s n h, M_ge s _ (by omega), mv0_isX, mv0_isX,
          show (((m + (3 * s - 2)).toNat : ℕ) : ℤ) - (3 * s - 2) = m by omega, h3]
  set e := restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀ with he
  have hinit : ∀ g, syndrome toricCode e g ≠ 0 →
      (g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T 1 (-1)) ∨ g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (s - 2) 0)) ∨
      ∃ m, 0 ≤ m ∧ m < N ∧ g = src m := by
    rintro ⟨k, p⟩ hg
    have hex : ∃ i : Qubit L toricCode.q, i.1 ∈ plaquetteCorners p ∧
        i.1 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T := by
      by_contra hne'
      apply hg
      rw [syndrome_eq_of_agree _ 0 k p, syndrome_zero]
      · rfl
      · intro i hi
        simp only [he, restrictTo, Pi.zero_apply]
        rw [if_neg (fun h2 => hne' ⟨i, hi, h2⟩)]
    obtain ⟨i, hic, hiT⟩ := hex
    unfold plaquetteCorners at hic
    rw [Finset.mem_image] at hic
    obtain ⟨⟨dx, dy⟩, _, hcorner⟩ := hic
    obtain ⟨u, hu1, hu2, hv⟩ := (mem_segInterior _ _ _ _ _).mp hiT
    obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
      plaq_of_corner s0 i0 _ T p dx dy u 0 (hcorner.trans hv)
    rw [hs] at hu2
    rcases kcases k with rfl | rfl
    · rcases mv0_cover s hsZ (u - α) (0 - β) (by omega) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; right
        rw [hp]
        simp only [Prod.mk.injEq] at h1
        rw [h1.1, h1.2]
      · right
        refine ⟨(m + (3 * s - 2)).toNat, by omega, by omega, ?_⟩
        have hM : M s (m + (3 * s - 2)).toNat = mv0 s m := by
          rw [M_ge s _ (by omega)]; congr 1; omega
        rw [hsrc, hM, mv0_isX, h3, hp]
        rfl
    · rcases mv1_cover s hsZ (u - α) (0 - β) (by omega) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; left
        rw [hp]
        simp only [Prod.mk.injEq] at h1
        rw [h1.1, h1.2]
      · right
        refine ⟨m.toNat, by omega, by omega, ?_⟩
        have hM : M s m.toNat = mv1 s m := by
          rw [M_lt s _ (by omega)]; congr 1; omega
        rw [hsrc, hM, mv1_isX, h3, hp]
        rfl

  obtain ⟨o, ho_supp, ho_synd⟩ := route N src tgt op
    (fun g => g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T 1 (-1)) ∨ g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (s - 2) 0))
    hop1 hop2 (by
      intro n hn
      rcases hSink n hn with h | h
      · left; exact h _ rfl
      · right; exact h)
    N 0 (by omega) e (by
      intro g hg
      rcases hinit g hg with h | ⟨m, h1, h2, h3⟩
      · left; exact h
      · right; exact ⟨m, h1, h2, h3⟩)
  have g10 : g1 ≠ g0 := by simp [g0, g1, Fin.ext_iff]
  have hzero : ∀ g, syndrome toricCode (e + o) g = 0 := by
    rintro ⟨k, p⟩
    by_contra hne
    rcases ho_synd (k, p) hne with h | h
    · have hk : k = g1 := congrArg Prod.fst h
      have hpp : p = Pt s0 i0 ⟨a, b, c, d⟩ T 1 (-1) := congrArg Prod.snd h
      have := parity (e + o) g1
      rw [Finset.sum_eq_single (Pt s0 i0 ⟨a, b, c, d⟩ T 1 (-1))] at this
      · rw [hk, hpp] at hne; exact hne this
      · intro p' _ hp'
        by_contra h'
        rcases ho_synd (g1, p') h' with h'' | h''
        · exact hp' (congrArg Prod.snd h'')
        · exact g10 (congrArg Prod.fst h'')
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hk : k = g0 := congrArg Prod.fst h
      have hpp : p = Pt s0 i0 ⟨a, b, c, d⟩ T (s - 2) 0 := congrArg Prod.snd h
      have := parity (e + o) g0
      rw [Finset.sum_eq_single (Pt s0 i0 ⟨a, b, c, d⟩ T (s - 2) 0)] at this
      · rw [hk, hpp] at hne; exact hne this
      · intro p' _ hp'
        by_contra h'
        rcases ho_synd (g0, p') h' with h'' | h''
        · exact g10 (congrArg Prod.fst h'').symm
        · exact hp' (congrArg Prod.snd h'')
      · intro h'; exact absurd (Finset.mem_univ _) h'
  have hsyn_o : syndrome toricCode o = syndrome toricCode e := by
    funext g
    have := hzero g
    rw [syndrome_add] at this
    simp only [Pi.add_apply] at this
    have key : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
    exact key _ _ this
  have hA : ∀ i, o i ≠ 0 → ∃ t δ : ℤ, 1 ≤ t ∧ t ≤ s - 1 ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
      i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧ (δ = 0 → t = 1 ∨ t = s - 1) := by
    intro i hi
    obtain ⟨m, _, hm, hom⟩ := ho_supp i hi
    rw [hop] at hom
    have hv := opOf_supp s0 i0 _ T _ _ _ _ i hom
    obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := M_facts s hsZ m (by omega)
    exact ⟨_, _, b1, b2, b3, b4, hv, b5⟩
  refine ⟨o, ?_, hsyn_o, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
    rw [mem_buffer]
    exact ⟨t, δ, h1, by omega, by push_cast; omega, by push_cast; omega, hv⟩
  · have h1 := weight_le_of_supported o (buffer 1 s0 i0 ⟨a, b, c, d⟩ T) (by
      intro i hi
      obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
      rw [mem_buffer]
      exact ⟨t, δ, h1, by omega, by push_cast; omega, by push_cast; omega, hv⟩)
    have h2 := card_buffer (L := L) 1 s0 i0 ⟨a, b, c, d⟩ T
    have h3 : weight o ≤ 6 * sideLen s0 i0 T.lev := by
      calc weight o ≤ (buffer 1 s0 i0 ⟨a, b, c, d⟩ T).card * 2 := h1
        _ ≤ (sideLen s0 i0 T.lev - 1) * (2 * 1 + 1) * 2 := Nat.mul_le_mul_right _ h2
        _ ≤ 6 * sideLen s0 i0 T.lev := by
          have : sideLen s0 i0 T.lev - 1 ≤ sideLen s0 i0 T.lev := Nat.sub_le _ _
          nlinarith
    exact_mod_cast h3
  · obtain ⟨W, hW⟩ : ∃ W : Finset (Site L), W = ({Pt s0 i0 ⟨a, b, c, d⟩ T 1 0,
        Pt s0 i0 ⟨a, b, c, d⟩ T (s - 1) 0} : Finset (Site L)) := ⟨_, rfl⟩
    have hWc : W.card ≤ 2 := by rw [hW]; exact card_le_two
    have h1 := weight_le_of_supported (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) o) W (by
      intro i hi
      simp only [restrictTo] at hi
      split_ifs at hi with hiV
      · obtain ⟨t, δ, h1, h2, h3, h4, hv, h5⟩ := hA i hi
        obtain ⟨u, hu1, hu2, hu⟩ := (mem_segVerts _ _ _ _ _).mp hiV
        rw [hv] at hu
        have := inj (t, δ) (u, 0) (by simp; omega) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (by simp; omega) (by simp) (by simp) hu
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [hW, hv]
        rcases h5 rfl with h | h
        · rw [h]; simp
        · rw [h]; simp
      · exact absurd rfl hi)
    have h2 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) o) ≤ 4 := by
      calc _ ≤ W.card * 2 := h1
        _ ≤ 2 * 2 := Nat.mul_le_mul_right _ hWc
    exact_mod_cast h2
  · intro T' hT' _ hlev i hi hiV
    obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := hA i hi
    rw [hv] at hiV ⊢
    have hδ := not_on_other s0 i0 hL hs0 ⟨a, b, c, d⟩ T T' hT hlev t δ h1 (by omega) (by omega)
      (by omega) hiV
    rw [hδ, mem_segVerts]
    exact ⟨t, by omega, by omega, rfl⟩

end P7


namespace L12P

lemma mem_portalPos_of (m' ℓ : ℕ) (hℓ : 2 * m' ≤ ℓ) (x : ℕ) (hx : x ≤ ℓ)
    (h : (∃ k < m', k * ℓ / (m' - 1) = x ∨ k * ℓ / (m' - 1) + 1 = x ∨ k * ℓ / (m' - 1) - 1 = x) ∨
      x = 2 ∨ x = ℓ - 2) :
    x ∈ portalPos m' ℓ := by
  unfold portalPos
  rw [if_neg (by omega)]
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_range]
  refine ⟨?_, hx⟩
  rcases h with ⟨k, hk, h | h | h⟩ | h | h
  · left; left; left; right; right; exact ⟨k, hk, h⟩
  · left; left; right; exact ⟨k * ℓ / (m' - 1), Or.inr (Or.inr ⟨k, hk, rfl⟩), h⟩
  · left; right; exact ⟨k * ℓ / (m' - 1), Or.inr (Or.inr ⟨k, hk, rfl⟩), h⟩
  · right; left; exact h
  · right; right; exact h

lemma bp_le (m' ℓ k : ℕ) (hm : 2 ≤ m') (hk : k < m') : k * ℓ / (m' - 1) ≤ ℓ := by
  apply Nat.div_le_of_le_mul
  have : k ≤ m' - 1 := by omega
  calc k * ℓ ≤ (m' - 1) * ℓ := Nat.mul_le_mul_right _ this

lemma bp_last (m' ℓ : ℕ) (hm : 2 ≤ m') : (m' - 1) * ℓ / (m' - 1) = ℓ :=
  Nat.mul_div_cancel_left ℓ (by omega)

lemma bp_mono (m' ℓ : ℕ) {j k : ℕ} (h : j ≤ k) : j * ℓ / (m' - 1) ≤ k * ℓ / (m' - 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Positions of a non-portal vertex relative to the base points around it. -/
lemma nonportal (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 2 * m' ≤ ℓ) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ ℓ)
    (hnp : t ∉ portalPos m' ℓ) :
    t * (m' - 1) / ℓ + 1 < m' ∧ (t * (m' - 1) / ℓ) * ℓ / (m' - 1) + 1 < t ∧
      t + 1 < (t * (m' - 1) / ℓ + 1) * ℓ / (m' - 1) ∧ 2 < t ∧ t + 2 < ℓ := by
  have hℓpos : 0 < ℓ := by omega
  have hm1 : 0 < m' - 1 := by omega
  set k := t * (m' - 1) / ℓ with hk
  have h1 : k * ℓ ≤ t * (m' - 1) := Nat.div_mul_le_self _ _
  have h2 : t * (m' - 1) < k * ℓ + ℓ := Nat.lt_div_mul_add hℓpos
  have hk1 : k + 1 < m' := by
    have : k < m' - 1 := by
      rw [hk, Nat.div_lt_iff_lt_mul hℓpos]
      calc t * (m' - 1) < ℓ * (m' - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hm1
        _ = (m' - 1) * ℓ := Nat.mul_comm _ _
    omega
  have hb1 : k * ℓ / (m' - 1) ≤ t := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (m' - 1)]; exact h1)
  have hb2 : t ≤ (k + 1) * ℓ / (m' - 1) := by
    rw [Nat.le_div_iff_mul_le hm1]
    have : (k + 1) * ℓ = k * ℓ + ℓ := by ring
    omega
  have hp : ∀ x, x ≤ ℓ → ((∃ j < m', j * ℓ / (m' - 1) = x ∨ j * ℓ / (m' - 1) + 1 = x ∨
      j * ℓ / (m' - 1) - 1 = x) ∨ x = 2 ∨ x = ℓ - 2) → t ≠ x := by
    intro x hx hxp htx
    subst htx
    exact hnp (mem_portalPos_of m' ℓ hℓ t hx hxp)
  have hbk : k * ℓ / (m' - 1) ≤ ℓ := bp_le m' ℓ k hm (by omega)
  have hbk1 : (k + 1) * ℓ / (m' - 1) ≤ ℓ := bp_le m' ℓ (k + 1) hm hk1
  have n1 := hp (k * ℓ / (m' - 1)) hbk (Or.inl ⟨k, by omega, Or.inl rfl⟩)
  have n2 := hp (k * ℓ / (m' - 1) + 1) (by omega) (Or.inl ⟨k, by omega, Or.inr (Or.inl rfl)⟩)
  have n3 := hp ((k + 1) * ℓ / (m' - 1)) hbk1 (Or.inl ⟨k + 1, hk1, Or.inl rfl⟩)
  have n4 := hp ((k + 1) * ℓ / (m' - 1) - 1) (by omega) (Or.inl ⟨k + 1, hk1, Or.inr (Or.inr rfl)⟩)
  have n5 := hp 1 (by omega) (Or.inl ⟨0, by omega, Or.inr (Or.inl (by simp))⟩)
  have n6 := hp 2 (by omega) (Or.inr (Or.inl rfl))
  have n7 := hp (ℓ - 2) (by omega) (Or.inr (Or.inr rfl))
  have n8 := hp (ℓ - 1) (by omega) (Or.inl ⟨m' - 1, by omega, Or.inr (Or.inr (by rw [bp_last m' ℓ hm]))⟩)
  refine ⟨hk1, by omega, by omega, by omega, by omega⟩

/-- A vertex strictly between two consecutive base points determines their index. -/
lemma kof_eq (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 0 < ℓ) (k u : ℕ) (h1 : k * ℓ / (m' - 1) < u)
    (h2 : u < (k + 1) * ℓ / (m' - 1)) : u * (m' - 1) / ℓ = k := by
  have hm1 : 0 < m' - 1 := by omega
  rw [Nat.div_lt_iff_lt_mul hm1] at h1
  have h2' : (u + 1) * (m' - 1) ≤ (k + 1) * ℓ := (Nat.le_div_iff_mul_le hm1).mp h2
  apply le_antisymm
  · have : u * (m' - 1) / ℓ < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hℓ]
      have : (u + 1) * (m' - 1) = u * (m' - 1) + (m' - 1) := by ring
      omega
    omega
  · rw [Nat.le_div_iff_mul_le hℓ]; omega

/-- Consecutive base points are at most `ℓ/(m'-1) + 1` apart. -/
lemma bp_gap (m' ℓ k : ℕ) (hm : 2 ≤ m') :
    (k + 1) * ℓ / (m' - 1) ≤ k * ℓ / (m' - 1) + ℓ / (m' - 1) + 1 := by
  have hm1 : 0 < m' - 1 := by omega
  have h1 := Nat.lt_div_mul_add (a := k * ℓ) hm1
  have h2 := Nat.lt_div_mul_add (a := ℓ) hm1
  have : (k + 1) * ℓ / (m' - 1) < k * ℓ / (m' - 1) + ℓ / (m' - 1) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hm1]
    have e : (k + 1) * ℓ = k * ℓ + ℓ := by ring
    rw [e, add_mul, add_mul]
    omega
  omega

lemma gap_ge_two (m' ℓ : ℕ) (hm : 2 ≤ m') (hℓ : 2 * m' ≤ ℓ) : 2 ≤ ℓ / (m' - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : 2 * (m' - 1) ≤ 2 * m' := by omega
  omega

end L12P

namespace P8
open L11 TC TCT P7
variable {L : ℕ} [NeZero L]

lemma fl1_shift (isX isA : Bool) (t₀ t δ : ℤ) :
    fl1 isX isA (t₀ + t) δ = (t₀ + (fl1 isX isA t δ).1, (fl1 isX isA t δ).2) := by
  unfold fl1; cases isX <;> simp <;> ring

lemma fl2_shift (isX isA : Bool) (t₀ t δ : ℤ) :
    fl2 isX isA (t₀ + t) δ = (t₀ + (fl2 isX isA t δ).1, (fl2 isX isA t δ).2) := by
  unfold fl2; cases isX <;> cases isA <;> simp <;> ring

/-- The toric-code clearing of Property 7 in a window `t₀ + [0, S]` of `T`: an error on the
interior of the window (on `T`) is replaced by one with the same syndrome, supported on the
window's width-one buffer and meeting `T` only at the positions `t₀ + 1` and `t₀ + S - 1`. -/
theorem patch7 (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0) (a b c d : ℕ) (T : Seg)
    (hT : T.Valid i0) (t₀ S : ℤ) (hS : 3 ≤ S) (ht₀ : 0 ≤ t₀)
    (hts : t₀ + S ≤ (sideLen s0 i0 T.lev : ℤ)) (f : Err L toricCode.q)
    (hf : ∀ i, f i ≠ 0 → ∃ u, 1 ≤ u ∧ u ≤ S - 1 ∧ i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + u) 0) :
    ∃ o : Err L toricCode.q, syndrome toricCode o = syndrome toricCode f ∧
      ∀ i, o i ≠ 0 → ∃ t δ : ℤ, 1 ≤ t ∧ t ≤ S - 1 ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
        i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + t) δ ∧ (δ = 0 → t = 1 ∨ t = S - 1) := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (sideLen s0 i0 T.lev : ℤ) = s := ⟨_, rfl⟩
  rw [hs] at hts
  have hsZ : 3 ≤ s := by rw [← hs]; exact_mod_cast hs3
  have hLZ : 2 * s ≤ (L : ℤ) := by rw [← hs]; exact_mod_cast h2s
  have inj : ∀ x y : ℤ × ℤ, -1 ≤ x.1 → x.1 ≤ s → -2 ≤ x.2 → x.2 ≤ 2 → -1 ≤ y.1 → y.1 ≤ s →
      -2 ≤ y.2 → y.2 ≤ 2 →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T x.1 x.2 = Pt s0 i0 ⟨a, b, c, d⟩ T y.1 y.2 → x = y := by
    intro x y h1 h2 h3 h4 h5 h6 h7 h8 h
    unfold Pt at h
    rw [pt_eq_iff] at h
    exact Prod.ext (eq_of_dvd_of_bound h.1 (by omega) (by omega))
      (eq_of_dvd_of_bound h.2 (by omega) (by omega))
  obtain ⟨src, hsrc⟩ : ∃ f : ℕ → Gen toricCode L, ∀ n, f n = (if (M S n).isX then g1 else g0,
      Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).src.1) (M S n).src.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨tgt, htgt⟩ : ∃ f : ℕ → Gen toricCode L, ∀ n, f n = (if (M S n).isX then g1 else g0,
      Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).tgt.1) (M S n).tgt.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨op, hop⟩ : ∃ f : ℕ → Err L toricCode.q, ∀ n, f n =
      opOf s0 i0 ⟨a, b, c, d⟩ T (M S n).isX (M S n).isA (t₀ + (M S n).t) (M S n).δ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 6 * S - 4 := ⟨(6 * S - 4).toNat, by omega⟩
  have hsyn : ∀ n < N, ∀ k p, syndrome toricCode (op n) (k, p) =
      if k = (if (M S n).isX then g1 else g0) then
        ((if p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).src.1) (M S n).src.2 then 1 else 0) +
          (if p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).tgt.1) (M S n).tgt.2 then 1 else 0))
        else 0 := by
    intro n hn k p
    rw [hop, synd_opOf, fl1_shift, fl2_shift]
    obtain ⟨hv, -⟩ := M_facts S hS n (by omega)
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  have hne : ∀ n < N, Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).src.1) (M S n).src.2 ≠
      Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).tgt.1) (M S n).tgt.2 := by
    intro n hn h
    obtain ⟨hv, -, -, -, -, -, b6, b7, b8, b9, b10, b11, b12, b13⟩ := M_facts S hS n (by omega)
    have := inj (t₀ + (M S n).src.1, (M S n).src.2) (t₀ + (M S n).tgt.1, (M S n).tgt.2)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega) h
    simp only [Prod.mk.injEq, add_right_inj] at this
    have this' : (M S n).src = (M S n).tgt := Prod.ext this.1 this.2
    have hfl := fl_ne (M S n).isX (M S n).isA (M S n).t (M S n).δ
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfl (h1 ▸ h2 ▸ this')
    · exact hfl (h1 ▸ h2 ▸ this'.symm)
  have hop1 : ∀ n < N, syndrome toricCode (op n) (src n) = 1 := by
    intro n hn
    rw [hsrc, hsyn n hn, if_pos rfl]
    exact ite_sum_one _ _ (Or.inl ⟨rfl, hne n hn⟩)
  have hop2 : ∀ n < N, ∀ g, syndrome toricCode (op n) g ≠ 0 → g = src n ∨ g = tgt n := by
    rintro n hn ⟨k, p⟩ hg
    rw [hsyn n hn] at hg
    by_cases hk : k = (if (M S n).isX then g1 else g0)
    · rw [if_pos hk] at hg
      by_cases h1 : p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).src.1) (M S n).src.2
      · left; rw [hsrc, hk, h1]
      · by_cases h2 : p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (M S n).tgt.1) (M S n).tgt.2
        · right; rw [htgt, hk, h2]
        · exfalso; apply hg; rw [if_neg h1, if_neg h2]; rfl
    · rw [if_neg hk] at hg; exact absurd rfl hg

  have hSink : ∀ n < N, (∀ g, g = tgt n → g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + 1) (-1)) ∨
      g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (S - 2)) 0)) ∨ ∃ m, n < m ∧ m < N ∧ tgt n = src m := by
    intro n hn
    by_cases h : (n : ℤ) < 3 * S - 2
    · rcases mv1_tgt S hS n (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; intro g hg; left
        rw [hg, htgt, M_lt S n h, mv1_isX, h1]; rfl
      · right
        refine ⟨m.toNat, by omega, by omega, ?_⟩
        rw [htgt, hsrc, M_lt S n h, M_lt S m.toNat (by omega), mv1_isX, mv1_isX,
          show ((m.toNat : ℕ) : ℤ) = m by omega, h3]
    · rcases mv0_tgt S hS (n - (3 * S - 2)) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; intro g hg; right
        rw [hg, htgt, M_ge S n h, mv0_isX, h1]; rfl
      · right
        refine ⟨(m + (3 * S - 2)).toNat, by omega, by omega, ?_⟩
        rw [htgt, hsrc, M_ge S n h, M_ge S _ (by omega), mv0_isX, mv0_isX,
          show (((m + (3 * S - 2)).toNat : ℕ) : ℤ) - (3 * S - 2) = m by omega, h3]
  have hinit : ∀ g, syndrome toricCode f g ≠ 0 →
      (g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + 1) (-1)) ∨
        g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (S - 2)) 0)) ∨
      ∃ m, 0 ≤ m ∧ m < N ∧ g = src m := by
    rintro ⟨k, p⟩ hg
    have hex : ∃ i : Qubit L toricCode.q, i.1 ∈ plaquetteCorners p ∧ f i ≠ 0 := by
      by_contra hne'
      apply hg
      rw [syndrome_eq_of_agree _ 0 k p, syndrome_zero]
      · rfl
      · intro i hi
        by_contra h2
        exact hne' ⟨i, hi, h2⟩
    obtain ⟨i, hic, hfi⟩ := hex
    unfold plaquetteCorners at hic
    rw [Finset.mem_image] at hic
    obtain ⟨⟨dx, dy⟩, _, hcorner⟩ := hic
    obtain ⟨u, hu1, hu2, hv⟩ := hf i hfi
    obtain ⟨α, β, hα1, hα2, hβ1, hβ2, hp⟩ :=
      plaq_of_corner s0 i0 _ T p dx dy (t₀ + u) 0 (hcorner.trans hv)
    rcases kcases k with rfl | rfl
    · rcases mv0_cover S hS (u - α) (0 - β) (by omega) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; right
        rw [hp]
        simp only [Prod.mk.injEq] at h1
        rw [show t₀ + u - α = t₀ + (u - α) by ring, h1.1, h1.2]
      · right
        refine ⟨(m + (3 * S - 2)).toNat, by omega, by omega, ?_⟩
        have hM : M S (m + (3 * S - 2)).toNat = mv0 S m := by
          rw [M_ge S _ (by omega)]; congr 1; omega
        rw [hsrc, hM, mv0_isX, h3, hp, show t₀ + u - α = t₀ + (u - α) by ring]
        rfl
    · rcases mv1_cover S hS (u - α) (0 - β) (by omega) (by omega) (by omega) with h1 | ⟨m, h1, h2, h3⟩
      · left; left
        rw [hp]
        simp only [Prod.mk.injEq] at h1
        rw [show t₀ + u - α = t₀ + (u - α) by ring, h1.1, h1.2]
      · right
        refine ⟨m.toNat, by omega, by omega, ?_⟩
        have hM : M S m.toNat = mv1 S m := by
          rw [M_lt S _ (by omega)]; congr 1; omega
        rw [hsrc, hM, mv1_isX, h3, hp, show t₀ + u - α = t₀ + (u - α) by ring]
        rfl
  obtain ⟨o, ho_supp, ho_synd⟩ := route N src tgt op
    (fun g => g = (g1, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + 1) (-1)) ∨
      g = (g0, Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (S - 2)) 0))
    hop1 hop2 (by
      intro n hn
      rcases hSink n hn with h | h
      · left; exact h _ rfl
      · right; exact h)
    N 0 (by omega) f (by
      intro g hg
      rcases hinit g hg with h | ⟨m, h1, h2, h3⟩
      · left; exact h
      · right; exact ⟨m, h1, h2, h3⟩)
  have g10 : g1 ≠ g0 := by simp [g0, g1, Fin.ext_iff]
  have hzero : ∀ g, syndrome toricCode (f + o) g = 0 := by
    rintro ⟨k, p⟩
    by_contra hne
    rcases ho_synd (k, p) hne with h | h
    · have hk : k = g1 := congrArg Prod.fst h
      have hpp : p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + 1) (-1) := congrArg Prod.snd h
      have := parity (f + o) g1
      rw [Finset.sum_eq_single (Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + 1) (-1))] at this
      · rw [hk, hpp] at hne; exact hne this
      · intro p' _ hp'
        by_contra h'
        rcases ho_synd (g1, p') h' with h'' | h''
        · exact hp' (congrArg Prod.snd h'')
        · exact g10 (congrArg Prod.fst h'')
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hk : k = g0 := congrArg Prod.fst h
      have hpp : p = Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (S - 2)) 0 := congrArg Prod.snd h
      have := parity (f + o) g0
      rw [Finset.sum_eq_single (Pt s0 i0 ⟨a, b, c, d⟩ T (t₀ + (S - 2)) 0)] at this
      · rw [hk, hpp] at hne; exact hne this
      · intro p' _ hp'
        by_contra h'
        rcases ho_synd (g0, p') h' with h'' | h''
        · exact g10 (congrArg Prod.fst h'').symm
        · exact hp' (congrArg Prod.snd h'')
      · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨o, ?_, ?_⟩
  · funext g
    have := hzero g
    rw [syndrome_add] at this
    simp only [Pi.add_apply] at this
    have key : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
    exact key _ _ this
  · intro i hi
    obtain ⟨m, _, hm, hom⟩ := ho_supp i hi
    rw [hop] at hom
    have hv := opOf_supp s0 i0 _ T _ _ _ _ i hom
    obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := M_facts S hS m (by omega)
    exact ⟨_, _, b1, b2, b3, b4, hv, b5⟩

end P8

namespace P8
open L11 TC TCT P7 L12P
variable {L : ℕ} [NeZero L]

/-- Positions `[x, y]` on the line of `T`. -/
noncomputable def lineSet (s0 i0 : ℕ) (D : Shift) (T : Seg) (x y : ℤ) : Finset (Site L) :=
  (Icc x y).image (fun t => Pt s0 i0 D T t 0)

lemma mem_lineSet (s0 i0 : ℕ) (D : Shift) (T : Seg) (x y : ℤ) (v : Site L) :
    v ∈ lineSet s0 i0 D T x y ↔ ∃ t, x ≤ t ∧ t ≤ y ∧ v = Pt s0 i0 D T t 0 := by
  unfold lineSet; rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [Finset.mem_Icc] at ht; exact ⟨t, ht.1, ht.2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩

theorem main8 (s0 i0 : ℕ) (hL : L = s0 * 2^i0) (hs0 : 3 ≤ s0)
    (a b c d m' : ℕ) (hm : 2 ≤ m') (e₀ : Err L toricCode.q) (T : Seg) (hT : T.Valid i0) :
    ∃ e' : Err L toricCode.q,
        SupportedOn e' (buffer 1 s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome toricCode e' = syndrome toricCode (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (∀ i : Qubit L toricCode.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T →
          i.1 ∈ portalVerts s0 i0 ⟨a, b, c, d⟩ m' T) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤
          5 * weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤
          (1 + 100 * (sideLen s0 i0 T.lev : ℝ) / (portalBound toricCode.q m' : ℝ)) *
            weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) := by
  obtain ⟨hs3, hsL, h2s⟩ := side_facts s0 i0 T hL hs0 hT
  obtain ⟨s, hs⟩ : ∃ s, sideLen s0 i0 T.lev = s := ⟨_, rfl⟩
  have hsZ : (3:ℤ) ≤ (s : ℤ) := by rw [← hs]; exact_mod_cast hs3
  have hLZ : 2 * (s : ℤ) ≤ (L : ℤ) := by rw [← hs]; exact_mod_cast h2s
  have inj : ∀ t δ t' δ' : ℤ, -2 ≤ δ → δ ≤ 2 → -2 ≤ δ' → δ' ≤ 2 → -1 ≤ t → t ≤ s + 1 →
      -1 ≤ t' → t' ≤ s + 1 →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t δ = Pt s0 i0 ⟨a, b, c, d⟩ T t' δ' → t = t' ∧ δ = δ' := by
    intro t δ t' δ' h1 h2 h3 h4 h5 h6 h7 h8 h
    unfold Pt at h
    rw [pt_eq_iff] at h
    exact ⟨eq_of_dvd_of_bound h.1 (by omega) (by omega),
      eq_of_dvd_of_bound h.2 (by omega) (by omega)⟩
  set e := restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀ with he
  have he_supp : ∀ i : Qubit L toricCode.q, e i ≠ 0 →
      ∃ u : ℤ, 1 ≤ u ∧ u ≤ (s:ℤ) - 1 ∧ i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T u 0 := by
    intro i hi
    by_cases hI : i.1 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T
    · obtain ⟨u, h1, h2, h3⟩ := (mem_segInterior _ _ _ _ _).mp hI
      exact ⟨u, h1, by omega, h3⟩
    · exact absurd (by simp only [he, restrictTo, if_neg hI]) hi
  have he_int : ∀ (u : ℤ) (j : Fin toricCode.q), 1 ≤ u → u ≤ (s:ℤ) - 1 →
      e (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) := by
    intro u j h1 h2
    have : Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0 ∈ segInterior s0 i0 ⟨a, b, c, d⟩ T := by
      rw [mem_segInterior]; exact ⟨u, h1, by omega, rfl⟩
    simp only [he, restrictTo, if_pos this]
  have hportal : ∀ u : ℤ, 0 ≤ u → u ≤ s → u.toNat ∈ portalPos m' s →
      Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T u 0 ∈ portalVerts s0 i0 ⟨a, b, c, d⟩ m' T := by
    intro u h0 h1 hp
    unfold portalVerts
    rw [Finset.mem_image, hs]
    exact ⟨u.toNat, hp, by rw [segPt_eq_Pt]; congr 1; omega⟩
  have hseg : ∀ v : Site L, v ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T →
      ∃ u : ℤ, 0 ≤ u ∧ u ≤ s ∧ v = Pt s0 i0 ⟨a, b, c, d⟩ T u 0 := by
    intro v hv
    obtain ⟨u, h1, h2, h3⟩ := (mem_segVerts _ _ _ _ _).mp hv
    exact ⟨u, h1, by omega, h3⟩
  by_cases hsm : s < 2 * m'
  · refine ⟨e, ?_, rfl, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, h1, h2, hv⟩ := he_supp i hi
      rw [mem_buffer]; exact ⟨u, 0, h1, by omega, by norm_num, by norm_num, hv⟩
    · intro i hi _
      obtain ⟨u, h1, h2, hv⟩ := he_supp i hi
      rw [hv]
      apply hportal u (by omega) (by omega)
      unfold portalPos; rw [if_pos hsm, Finset.mem_range]; omega
    · have h1 := weight_restrict_le (segVerts s0 i0 ⟨a, b, c, d⟩ T) e
      have h1' : (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e) : ℝ) ≤ weight e := by
        exact_mod_cast h1
      have h3 : (0:ℝ) ≤ weight e := by positivity
      nlinarith
    · have h2 : (0:ℝ) ≤ 100 * (sideLen s0 i0 T.lev : ℝ) / (portalBound toricCode.q m' : ℝ) := by
        positivity
      have h3 : (0:ℝ) ≤ weight e := by positivity
      nlinarith

  have hsm' : 2 * m' ≤ s := by omega
  have hm1 : 0 < m' - 1 := by omega
  have hlast : (m' - 1) * s / (m' - 1) = s := bp_last m' s hm
  have hG2 : 2 ≤ s / (m' - 1) := gap_ge_two m' s hm hsm'
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℤ, ∀ k, lo k = max (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℤ,
      ∀ k, hi k = min ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Err L toricCode.q,
      ∀ k, F k = restrictTo (lineSet s0 i0 ⟨a, b, c, d⟩ T (lo k + 1) (hi k - 1)) e₀ :=
    ⟨_, fun _ => rfl⟩
  have hFsupp : ∀ k, ∀ i, F k i ≠ 0 → ∃ t : ℤ, lo k + 1 ≤ t ∧ t ≤ hi k - 1 ∧
      i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t 0 ∧ F k i = e₀ i := by
    intro k i hi'
    rw [hF] at hi' ⊢
    by_cases hI : i.1 ∈ lineSet s0 i0 ⟨a, b, c, d⟩ T (lo k + 1) (hi k - 1)
    · obtain ⟨t, h1, h2, hv⟩ := (mem_lineSet _ _ _ _ _ _ _).mp hI
      exact ⟨t, h1, h2, hv, by simp only [restrictTo, if_pos hI]⟩
    · exact absurd (by simp only [restrictTo, if_neg hI]) hi'
  have hF_at : ∀ k, ∀ (t : ℤ) (j : Fin toricCode.q), lo k + 1 ≤ t → t ≤ hi k - 1 →
      F k (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) = e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) := by
    intro k t j h1 h2
    rw [hF]
    have : Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t 0 ∈
        lineSet s0 i0 ⟨a, b, c, d⟩ T (lo k + 1) (hi k - 1) := by
      rw [mem_lineSet]; exact ⟨t, h1, h2, rfl⟩
    simp only [restrictTo, if_pos this]
  have hch : ∀ k : ℕ, ∃ o : Err L toricCode.q, (2 ≤ lo k ∧ hi k ≤ (s:ℤ) - 2 ∧ lo k + 1 ≤ hi k) →
      (syndrome toricCode o = syndrome toricCode (F k) ∧
        ∀ i, o i ≠ 0 → ∃ t δ : ℤ, lo k ≤ t ∧ t ≤ hi k ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
          i.1 = Pt s0 i0 ⟨a, b, c, d⟩ T t δ ∧ (δ = 0 → t = lo k ∨ t = hi k)) := by
    intro k
    by_cases h : 2 ≤ lo k ∧ hi k ≤ (s:ℤ) - 2 ∧ lo k + 1 ≤ hi k
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨o, ho1, ho2⟩ := patch7 s0 i0 hL hs0 a b c d T hT (lo k - 1) (hi k - lo k + 2)
        (by omega) (by omega) (by rw [hs]; omega) (F k) (by
          intro i hi'
          obtain ⟨t, ht1, ht2, hv, _⟩ := hFsupp k i hi'
          exact ⟨t - (lo k - 1), by omega, by omega, by rw [hv]; congr 1; ring⟩)
      refine ⟨o, fun _ => ⟨ho1, ?_⟩⟩
      intro i hoi
      obtain ⟨t, δ, h1', h2', h3', h4', hv, h5'⟩ := ho2 i hoi
      refine ⟨lo k - 1 + t, δ, by omega, by omega, h3', h4', hv, fun h0 => ?_⟩
      rcases h5' h0 with h | h
      · left; omega
      · right; omega
    · exact ⟨0, fun h' => absurd h' h⟩
  choose o ho using hch
  obtain ⟨Ne, hNe⟩ : ∃ Ne : Finset ℕ, Ne = (Finset.Icc 1 (s - 1)).filter
      (fun t => t ∉ portalPos m' s ∧ ∃ j : Fin toricCode.q, e₀ (Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j) ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset ℕ, K = Ne.image (fun t => t * (m' - 1) / s) := ⟨_, rfl⟩
  have hnp : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ s → t ∉ portalPos m' s →
      t * (m' - 1) / s + 1 < m' ∧ lo (t * (m' - 1) / s) < t ∧ (t : ℤ) < hi (t * (m' - 1) / s) ∧
      2 < t ∧ t + 2 < s := by
    intro t h1 h2 h3
    obtain ⟨n1, n2, n3, n4, n5⟩ := nonportal m' s hm hsm' t h1 h2 h3
    refine ⟨n1, ?_, ?_, n4, n5⟩
    · rw [hlo]; omega
    · rw [hhi]; omega
  have hKf : ∀ k ∈ K, ∃ t : ℕ, t ∈ Ne ∧ t * (m' - 1) / s = k ∧ k + 1 < m' ∧ lo k < t ∧
      (t : ℤ) < hi k ∧ 2 < t ∧ t + 2 < s := by
    intro k hk
    rw [hK, Finset.mem_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    have ht' := ht
    rw [hNe, Finset.mem_filter, Finset.mem_Icc] at ht'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnp t ht'.1.1 (by omega) ht'.2.1
    exact ⟨t, ht, rfl, h1, h2, h3, h4, h5⟩
  have hKb : ∀ k ∈ K, 2 ≤ lo k ∧ hi k ≤ (s : ℤ) - 2 ∧ lo k + 1 ≤ hi k ∧
      hi k - lo k + 1 ≤ ((s / (m' - 1) : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨t, _, _, hk1, hlt, hth, _, _⟩ := hKf k hk
    have hgap := bp_gap m' s k hm
    have e1 := hlo k
    have e2 := hhi k
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hKp : ∀ k ∈ K, ∀ u : ℤ, (u = lo k - 1 ∨ u = lo k ∨ u = hi k ∨ u = hi k + 1) →
      1 ≤ u ∧ u ≤ (s : ℤ) - 1 ∧ u.toNat ∈ portalPos m' s := by
    intro k hk u hu
    obtain ⟨t, _, _, hk1, hlt, hth, ht2, ht3⟩ := hKf k hk
    have hbk : k * s / (m' - 1) ≤ s := bp_le m' s k hm (by omega)
    have hbk1 : (k + 1) * s / (m' - 1) ≤ s := bp_le m' s (k + 1) hm hk1
    have e1 := hlo k
    have e2 := hhi k
    have P1 : 1 ∈ portalPos m' s := mem_portalPos_of m' s hsm' 1 (by omega)
      (Or.inl ⟨0, by omega, Or.inr (Or.inl (by simp))⟩)
    have P2 : 2 ∈ portalPos m' s := mem_portalPos_of m' s hsm' 2 (by omega) (Or.inr (Or.inl rfl))
    have P3 : s - 2 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' (s - 2) (by omega) (Or.inr (Or.inr rfl))
    have P4 : s - 1 ∈ portalPos m' s := mem_portalPos_of m' s hsm' (s - 1) (by omega)
      (Or.inl ⟨m' - 1, by omega, Or.inr (Or.inr (by rw [hlast]))⟩)
    have Q1 : k * s / (m' - 1) ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ hbk (Or.inl ⟨k, by omega, Or.inl rfl⟩)
    have Q2 : k * s / (m' - 1) + 1 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ (by omega) (Or.inl ⟨k, by omega, Or.inr (Or.inl rfl)⟩)
    have Q3 : (k + 1) * s / (m' - 1) ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ hbk1 (Or.inl ⟨k + 1, hk1, Or.inl rfl⟩)
    have Q4 : (k + 1) * s / (m' - 1) - 1 ∈ portalPos m' s :=
      mem_portalPos_of m' s hsm' _ (by omega) (Or.inl ⟨k + 1, hk1, Or.inr (Or.inr rfl)⟩)
    have key : ∀ n : ℕ, n ∈ portalPos m' s → u = (n : ℤ) → u.toNat ∈ portalPos m' s := by
      intro n hn hu'; rw [hu']; simpa using hn
    refine ⟨by omega, by omega, ?_⟩
    rcases hu with hu | hu | hu | hu
    · rcases le_total (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 with h | h
      · exact key 1 P1 (by omega)
      · exact key _ Q1 (by omega)
    · rcases le_total (((k * s / (m' - 1) : ℕ) : ℤ) + 1) 2 with h | h
      · exact key 2 P2 (by omega)
      · exact key _ Q2 (by omega)
    · rcases le_total ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) with h | h
      · exact key _ Q4 (by omega)
      · exact key _ P3 (by omega)
    · rcases le_total ((((k + 1) * s / (m' - 1) : ℕ) : ℤ) - 1) ((s : ℤ) - 2) with h | h
      · exact key _ Q3 (by omega)
      · exact key _ P4 (by omega)
  have hKcard : K.card ≤ weight e := by
    have h1 : K.card ≤ Ne.card := by rw [hK]; exact card_image_le
    have h2 : Ne.card ≤ ((supp e).image Prod.fst).card := by
      have : Ne.card = (Ne.image (fun t : ℕ => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T (t : ℤ) 0)).card := by
        rw [card_image_of_injOn]
        intro t₁ ht₁ t₂ ht₂ heq
        have h1' := ht₁
        have h2' := ht₂
        rw [Finset.mem_coe, hNe, Finset.mem_filter, Finset.mem_Icc] at h1' h2'
        have := inj _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by omega) (by omega) (by omega) heq
        exact_mod_cast this.1
      rw [this]
      apply card_le_card
      intro v hv
      rw [Finset.mem_image] at hv ⊢
      obtain ⟨t, ht, rfl⟩ := hv
      rw [hNe, Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨⟨h1, h2⟩, _, j, hj⟩ := ht
      refine ⟨(Pt s0 i0 ⟨a, b, c, d⟩ T t 0, j), ?_, rfl⟩
      rw [supp, Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [he_int t j (by omega) (by omega)]
      exact hj
    have h3 : ((supp e).image Prod.fst).card ≤ (supp e).card := card_image_le
    unfold weight
    omega

  have hlh : ∀ k ∈ K, 2 ≤ lo k ∧ hi k ≤ (s:ℤ) - 2 ∧ lo k + 1 ≤ hi k := by
    intro k hk
    obtain ⟨h1, h2, h3, _⟩ := hKb k hk
    exact ⟨h1, h2, h3⟩
  have ho_np : ∀ k ∈ K, ∀ (u : ℤ) (j : Fin toricCode.q), 0 ≤ u → u ≤ s →
      u.toNat ∉ portalPos m' s → o k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = 0 := by
    intro k hk u j h0 h1 hnpu
    by_contra hne
    obtain ⟨t, δ, h1', h2', h3', h4', hv, h5'⟩ := ((ho k) (hlh k hk)).2 _ hne
    obtain ⟨hlo2, hhi2, _, _⟩ := hKb k hk
    have := inj _ _ _ _ (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hv
    obtain ⟨rfl, hδ⟩ := this
    rcases h5' hδ.symm with h | h
    · exact hnpu (hKp k hk u (Or.inr (Or.inl h))).2.2
    · exact hnpu (hKp k hk u (Or.inr (Or.inr (Or.inl h)))).2.2
  have hF_np : ∀ k ∈ K, ∀ (u : ℤ) (j : Fin toricCode.q), 1 ≤ u → u ≤ (s : ℤ) - 1 →
      F k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) ≠ 0 → u.toNat * (m' - 1) / s = k := by
    intro k hk u j h0 h1 hne
    obtain ⟨t, h1', h2', hv, _⟩ := hFsupp k _ hne
    obtain ⟨hlo2, hhi2, _, _⟩ := hKb k hk
    have := inj _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
      (by omega) (by omega) (by omega) hv
    obtain ⟨rfl, _⟩ := this
    have e1 := hlo k
    have e2 := hhi k
    apply kof_eq m' s hm (by omega) k u.toNat
    · omega
    · omega
  refine ⟨e + ∑ k ∈ K, (o k + F k), ?_, ?_, ?_, ?_, ?_⟩
  · -- supported on the buffer
    intro i hi'
    rw [mem_buffer]
    by_cases hei : e i = 0
    · rw [Pi.add_apply, hei, zero_add, Finset.sum_apply] at hi'
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      obtain ⟨h2lo, hhis, _, _⟩ := hKb k hk
      rw [Pi.add_apply] at hk'
      by_cases hoi : o k i = 0
      · rw [hoi, zero_add] at hk'
        obtain ⟨t, h1, h2, hv, _⟩ := hFsupp k i hk'
        exact ⟨t, 0, by omega, by omega, by norm_num, by norm_num, hv⟩
      · obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := ((ho k) (hlh k hk)).2 i hoi
        exact ⟨t, δ, by omega, by omega, by push_cast; omega, by push_cast; omega, hv⟩
    · obtain ⟨u, h1, h2, hv⟩ := he_supp i hei
      exact ⟨u, 0, h1, by omega, by norm_num, by norm_num, hv⟩
  · -- the syndrome
    rw [syndrome_add, syndrome_sum]
    have : ∑ k ∈ K, syndrome toricCode (o k + F k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [syndrome_add, ((ho k) (hlh k hk)).1]
      funext g
      simp only [Pi.add_apply, Pi.zero_apply]
      exact zmod2_self _
    rw [this, add_zero]
  · -- support on `T` only at portals
    rintro ⟨v, j⟩ hi' hiV
    obtain ⟨u, hu0, hus, hv⟩ := hseg v hiV
    simp only at hv ⊢
    subst hv
    by_cases hp : u.toNat ∈ portalPos m' s
    · exact hportal u hu0 hus hp
    · exfalso
      apply hi'
      have P0 : 0 ∈ portalPos m' s :=
        mem_portalPos_of m' s hsm' 0 (by omega) (Or.inl ⟨0, by omega, Or.inl (by simp)⟩)
      have Ps : s ∈ portalPos m' s :=
        mem_portalPos_of m' s hsm' s le_rfl (Or.inl ⟨m' - 1, by omega, Or.inl hlast⟩)
      have hu1 : 1 ≤ u := by
        by_contra h
        apply hp
        have : u.toNat = 0 := by omega
        rw [this]; exact P0
      have hu2 : u ≤ (s:ℤ) - 1 := by
        by_contra h
        apply hp
        have : u.toNat = s := by omega
        rw [this]; exact Ps
      obtain ⟨n1, n2, n3, n4, n5⟩ := hnp u.toNat (by omega) (by omega) hp
      have hu' : ((u.toNat : ℕ) : ℤ) = u := by omega
      rw [hu'] at n2 n3
      rw [Pi.add_apply, Finset.sum_apply, he_int u j hu1 hu2]
      by_cases hk0 : u.toNat * (m' - 1) / s ∈ K
      · have hlok := hKp _ hk0 (lo (u.toNat * (m' - 1) / s)) (Or.inr (Or.inl rfl))
        have hhik := hKp _ hk0 (hi (u.toNat * (m' - 1) / s)) (Or.inr (Or.inr (Or.inl rfl)))
        have hne1 : u ≠ lo (u.toNat * (m' - 1) / s) := by
          intro h; apply hp; rw [h]; exact hlok.2.2
        have hne2 : u ≠ hi (u.toNat * (m' - 1) / s) := by
          intro h; apply hp; rw [h]; exact hhik.2.2
        rw [Finset.sum_eq_single_of_mem _ hk0]
        · rw [Pi.add_apply, ho_np _ hk0 u j hu0 hus hp, zero_add,
            hF_at _ u j (by omega) (by omega)]
          exact pauli_self _
        · intro k hk hne
          rw [Pi.add_apply, ho_np k hk u j hu0 hus hp, zero_add]
          by_contra hF0
          exact hne (hF_np k hk u j hu1 hu2 hF0).symm
      · rw [Finset.sum_eq_zero]
        · rw [add_zero]
          by_contra hne
          apply hk0
          rw [hK, Finset.mem_image]
          refine ⟨u.toNat, ?_, rfl⟩
          rw [hNe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, hp, j, ?_⟩
          rw [hu']
          exact hne
        · intro k hk
          rw [Pi.add_apply, ho_np k hk u j hu0 hus hp, zero_add]
          by_contra hF0
          exact hk0 ((hF_np k hk u j hu1 hu2 hF0) ▸ hk)
  · -- few qubits on `T`
    obtain ⟨W, hW⟩ : ∃ W : Finset (Site L), W = K.biUnion (fun k =>
        (({lo k, hi k} : Finset ℤ)).image (fun t => Pt s0 i0 ⟨a, b, c, d⟩ T t 0)) := ⟨_, rfl⟩
    have hWc : W.card ≤ K.card * 2 := by
      rw [hW]
      refine card_biUnion_le.trans ?_
      have := Finset.sum_le_card_nsmul K (fun k => ((({lo k, hi k} :
        Finset ℤ)).image (fun t => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T t 0)).card) 2 (by
          intro k _
          exact card_image_le.trans card_le_two)
      simpa using this
    have hsub : supp (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ⊆
        supp e ∪ (W ×ˢ (univ : Finset (Fin toricCode.q))) := by
      rintro ⟨v, j⟩ hvj
      rw [supp, Finset.mem_filter] at hvj
      obtain ⟨_, hvj⟩ := hvj
      unfold restrictTo at hvj
      split_ifs at hvj with hvV
      · rw [Finset.mem_union]
        by_cases hej : e (v, j) = 0
        · right
          rw [Pi.add_apply, hej, zero_add, Finset.sum_apply] at hvj
          obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvj
          obtain ⟨hlo2, hhi2, _, _⟩ := hKb k hk
          rw [Pi.add_apply] at hk'
          obtain ⟨u, hu0, hus, hv⟩ := hseg v hvV
          subst hv
          have hF0 : F k (Pt s0 i0 ⟨a, b, c, d⟩ T u 0, j) = 0 := by
            by_contra hne
            obtain ⟨t, h1, h2, hv', hval⟩ := hFsupp k _ hne
            have := inj _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) hv'
            obtain ⟨rfl, _⟩ := this
            apply hne
            rw [hval, ← he_int u j (by omega) (by omega)]
            exact hej
          rw [hF0, add_zero] at hk'
          obtain ⟨t, δ, h1, h2, h3, h4, hv', h5⟩ := ((ho k) (hlh k hk)).2 _ hk'
          have := inj _ _ _ _ (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hv'
          obtain ⟨rfl, hδ⟩ := this
          rw [Finset.mem_product]
          refine ⟨?_, mem_univ _⟩
          rw [hW, Finset.mem_biUnion]
          refine ⟨k, hk, ?_⟩
          rw [Finset.mem_image]
          refine ⟨u, ?_, rfl⟩
          have := h5 hδ.symm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this
        · left
          rw [supp, Finset.mem_filter]
          exact ⟨mem_univ _, hej⟩
      · exact absurd rfl hvj
    have h1 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ≤
        weight e + K.card * 2 * 2 := by
      unfold weight
      calc _ ≤ (supp e ∪ (W ×ˢ (univ : Finset (Fin toricCode.q)))).card := card_le_card hsub
        _ ≤ (supp e).card + (W ×ˢ (univ : Finset (Fin toricCode.q))).card := card_union_le _ _
        _ = (supp e).card + W.card * 2 := by rw [card_product, card_univ, Fintype.card_fin]; rfl
        _ ≤ (supp e).card + K.card * 2 * 2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hWc) _
    have h2 : weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) (e + ∑ k ∈ K, (o k + F k))) ≤
        5 * weight e := by
      have := Nat.mul_le_mul_right 4 hKcard
      omega
    exact_mod_cast h2
  · -- total weight
    have hw1 : weight (e + ∑ k ∈ K, (o k + F k)) ≤ weight e + ∑ k ∈ K, weight (o k + F k) :=
      (weight_add_le _ _).trans (Nat.add_le_add_left (weight_sum_le _ _) _)
    have hw2 : ∀ k ∈ K, weight (o k + F k) ≤ 8 * (s / (m' - 1)) := by
      intro k hk
      obtain ⟨h2lo, hhis, hlh', hlen⟩ := hKb k hk
      have ho' := ((ho k) (hlh k hk)).2
      have h1 : weight (o k) ≤ (((Icc (lo k) (hi k)) ×ˢ (Icc (-1:ℤ) 1)).image
          (fun z => Pt (L := L) s0 i0 ⟨a, b, c, d⟩ T z.1 z.2)).card * 2 := by
        apply weight_le_of_supported
        intro i hi'
        obtain ⟨t, δ, h1, h2, h3, h4, hv, _⟩ := ho' i hi'
        rw [Finset.mem_image]
        refine ⟨(t, δ), ?_, hv.symm⟩
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨h1, h2⟩, h3, h4⟩
      have h2 : weight (F k) ≤ (lineSet (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k + 1) (hi k - 1)).card * 2 := by
        apply weight_le_of_supported
        intro i hi'
        obtain ⟨t, h1, h2, hv, _⟩ := hFsupp k i hi'
        rw [mem_lineSet]
        exact ⟨t, h1, h2, hv⟩
      have h3 := card_block (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k) (hi k) (-1) 1
      have e4 : ((1:ℤ) + 1 - -1).toNat = 3 := by rfl
      rw [e4] at h3
      have h4 : (lineSet (L := L) s0 i0 ⟨a, b, c, d⟩ T (lo k + 1) (hi k - 1)).card ≤
          (hi k - 1 + 1 - (lo k + 1)).toNat := by
        unfold lineSet
        refine card_image_le.trans ?_
        rw [Int.card_Icc]
      have hA : (hi k + 1 - lo k).toNat ≤ s / (m' - 1) := by omega
      have hB : (hi k - 1 + 1 - (lo k + 1)).toNat ≤ s / (m' - 1) := by omega
      calc weight (o k + F k) ≤ weight (o k) + weight (F k) := weight_add_le _ _
        _ ≤ (hi k + 1 - lo k).toNat * 3 * 2 + (hi k - 1 + 1 - (lo k + 1)).toNat * 2 :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ h3))
            (h2.trans (Nat.mul_le_mul_right _ h4))
        _ ≤ 8 * (s / (m' - 1)) := by omega
    have hw3 : ∑ k ∈ K, weight (o k + F k) ≤ K.card * (8 * (s / (m' - 1))) := by
      have := Finset.sum_le_card_nsmul K (fun k => weight (o k + F k)) _ hw2
      simpa using this
    have hw4 : weight (e + ∑ k ∈ K, (o k + F k)) ≤ weight e + weight e * (8 * (s / (m' - 1))) := by
      calc _ ≤ weight e + ∑ k ∈ K, weight (o k + F k) := hw1
        _ ≤ weight e + K.card * (8 * (s / (m' - 1))) := Nat.add_le_add_left hw3 _
        _ ≤ weight e + weight e * (8 * (s / (m' - 1))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hKcard) _
    have hG : (s / (m' - 1)) * (m' - 1) ≤ s := Nat.div_mul_le_self _ _
    have hpb : (portalBound toricCode.q m' : ℝ) = (3 * (m' : ℝ) - 2) * 2 := by
      unfold portalBound
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; rfl
    have key : (8 * ((s / (m' - 1) : ℕ) : ℝ)) ≤
        100 * (sideLen s0 i0 T.lev : ℝ) / (portalBound toricCode.q m' : ℝ) := by
      rw [hpb, hs]
      have hm' : (2:ℝ) ≤ m' := by exact_mod_cast hm
      have hden : (0:ℝ) < (3 * (m':ℝ) - 2) * 2 := by nlinarith
      rw [le_div_iff₀ hden]
      have hG' : ((s / (m' - 1) : ℕ) : ℝ) * ((m':ℝ) - 1) ≤ s := by
        have : ((s / (m' - 1) * (m' - 1) : ℕ) : ℝ) ≤ s := by exact_mod_cast hG
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have hGnn : (0:ℝ) ≤ ((s / (m' - 1) : ℕ) : ℝ) := by positivity
      nlinarith [mul_nonneg hGnn (by linarith : (0:ℝ) ≤ 52 * m' - 68)]
    have hw5 : (weight (e + ∑ k ∈ K, (o k + F k)) : ℝ) ≤
        weight e + weight e * (8 * ((s / (m' - 1) : ℕ) : ℝ)) := by
      exact_mod_cast hw4
    have hwe : (0:ℝ) ≤ weight e := by positivity
    calc (weight (e + ∑ k ∈ K, (o k + F k)) : ℝ) ≤
          weight e + weight e * (8 * ((s / (m' - 1) : ℕ) : ℝ)) := hw5
      _ ≤ weight e + weight e * (100 * (sideLen s0 i0 T.lev : ℝ) /
            (portalBound toricCode.q m' : ℝ)) := by gcongr
      _ = _ := by ring

end P8

theorem solution :
    ∃ g' β' : ℝ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
      ∀ c d : ℕ, c < s0 → d < s0 → ∀ m' : ℕ, 2 ≤ m' → ∀ σ : Gen toricCode L → ZMod 2,
        Rerouting toricCode s0 i0 c d 1 m' σ g' β' := by
  refine ⟨100, 5, ?_⟩
  intro s0 i0 L _ hL hs0 c d _ _ m' hm σ a b _ _ e₀ _ T hT
  exact P8.main8 s0 i0 hL hs0 a b c d m' hm e₀ T hT
