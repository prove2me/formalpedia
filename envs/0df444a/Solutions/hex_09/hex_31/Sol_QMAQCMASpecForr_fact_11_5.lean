-- Prove2me | solution 1 for QMAQCMASpecForr.fact_11_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:11:16.510649+00:00
-- url     : https://prove2.me/submissions/a4f0c9d4-8201-4362-b26a-807565b26d2a

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Fact115Proof

variable {n : ℕ}

lemma occ_sum {k : ℕ} (u : Fock n k) : ∑ x, occ u x = k := u.2

lemma fock_ext {k : ℕ} {u v : Fock n k} (h : ∀ x, occ u x = occ v x) : u = v := by
  apply Subtype.ext
  funext x
  exact Fin.ext (h x)

lemma occ_le {k : ℕ} (u : Fock n k) (x : Cube n) : occ u x ≤ k :=
  calc occ u x ≤ ∑ z, occ u z :=
        Finset.single_le_sum (f := fun z => occ u z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    _ = k := occ_sum u

lemma occ_add_le {k : ℕ} (u : Fock n k) {x y : Cube n} (hxy : x ≠ y) :
    occ u x + occ u y ≤ k := by
  have h := Finset.sum_le_sum_of_subset (f := fun z => occ u z)
    (Finset.subset_univ ({x, y} : Finset (Cube n)))
  rw [Finset.sum_pair hxy, occ_sum] at h
  exact h

/-- The relation "`u = v + e_y`" between occupation tuples. -/
abbrev Rel {k k' : ℕ} (y : Cube n) (u : Fock n k') (v : Fock n k) : Prop :=
  ∀ x, occ u x = occ v x + (if x = y then 1 else 0)

lemma adagM_apply {k k' : ℕ} (y : Cube n) (u : Fock n k') (v : Fock n k) :
    adagM (k := k) (k' := k') y u v =
      if Rel y u v then ((Real.sqrt ((occ v y : ℝ) + 1) : ℝ) : ℂ) else 0 := rfl

lemma aM_apply {k k' : ℕ} (y : Cube n) (v : Fock n k) (u : Fock n k') :
    aM (k := k) (k' := k') y v u =
      if Rel y u v then ((Real.sqrt ((occ v y : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  unfold aM
  rw [Matrix.conjTranspose_apply, adagM_apply]
  split_ifs <;> simp [Complex.conj_ofReal]

lemma sum_ite_eq_add (f : Cube n → ℕ) (y : Cube n) :
    ∑ x, (f x + (if x = y then 1 else 0)) = ∑ x, f x + 1 := by
  rw [Finset.sum_add_distrib]
  simp

/-- `w + e_y`. -/
def addOne {k : ℕ} (w : Fock n k) (y : Cube n) : Fock n (k + 1) :=
  ⟨fun x => ⟨occ w x + (if x = y then 1 else 0), by
      have := occ_le w x
      split_ifs <;> omega⟩, by
    show ∑ x, (occ w x + (if x = y then 1 else 0)) = k + 1
    rw [sum_ite_eq_add, occ_sum]⟩

lemma occ_addOne {k : ℕ} (w : Fock n k) (y x : Cube n) :
    occ (addOne w y) x = occ w x + (if x = y then 1 else 0) := rfl

lemma rel_iff_addOne {k : ℕ} (y : Cube n) (u : Fock n (k + 1)) (w : Fock n k) :
    Rel y u w ↔ u = addOne w y := by
  constructor
  · intro h
    apply fock_ext
    intro x
    rw [h x, occ_addOne]
  · rintro rfl x
    rfl

/-- `u − e_y` (for `u_y ≥ 1`). -/
def subOne {k : ℕ} (u : Fock n k) (y : Cube n) (h : 1 ≤ occ u y) : Fock n (k - 1) :=
  ⟨fun x => ⟨occ u x - (if x = y then 1 else 0), by
      have h0 := occ_le u x
      have hk : 1 ≤ k := le_trans h (occ_le u y)
      split_ifs with hx
      · subst hx
        omega
      · have := occ_add_le u hx
        omega⟩, by
    show ∑ x, (occ u x - (if x = y then 1 else 0)) = k - 1
    have h1 : ∑ x, (occ u x - (if x = y then 1 else 0)) + 1 = k := by
      rw [← sum_ite_eq_add (fun x => occ u x - (if x = y then 1 else 0)) y]
      refine Eq.trans ?_ (occ_sum u)
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with hx
      · subst hx
        omega
      · omega
    omega⟩

lemma occ_subOne {k : ℕ} (u : Fock n k) (y : Cube n) (h : 1 ≤ occ u y) (x : Cube n) :
    occ (subOne u y h) x = occ u x - (if x = y then 1 else 0) := rfl

lemma rel_iff_subOne {k : ℕ} (y : Cube n) (u : Fock n k) (v : Fock n (k - 1)) :
    Rel y u v ↔ ∃ h : 1 ≤ occ u y, v = subOne u y h := by
  constructor
  · intro hr
    have h1 : 1 ≤ occ u y := by
      have := hr y
      simp only [if_true] at this
      omega
    refine ⟨h1, ?_⟩
    apply fock_ext
    intro x
    rw [occ_subOne, hr x]
    omega
  · rintro ⟨h1, rfl⟩ x
    rw [occ_subOne]
    split_ifs with hx
    · subst hx
      omega
    · omega

/-- Sum over the unique `v = u + e_y`. -/
lemma sum_rel_left {k : ℕ} (y : Cube n) (w : Fock n k) (f : Fock n (k + 1) → ℂ) :
    ∑ u : Fock n (k + 1), (if Rel y u w then f u else 0) = f (addOne w y) := by
  rw [Finset.sum_eq_single (addOne w y)]
  · rw [if_pos ((rel_iff_addOne y _ w).mpr rfl)]
  · intro u _ hu
    rw [if_neg]
    intro hr
    exact hu ((rel_iff_addOne y u w).mp hr)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Sum over the unique `v = u − e_y`. -/
lemma sum_rel_right {k : ℕ} (y : Cube n) (u : Fock n k) (g : Fock n (k - 1) → ℂ) :
    ∑ v : Fock n (k - 1), (if Rel y u v then g v else 0) =
      if h : 1 ≤ occ u y then g (subOne u y h) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (subOne u y h)]
    · rw [if_pos ((rel_iff_subOne y u _).mpr ⟨h, rfl⟩)]
    · intro v _ hv
      rw [if_neg]
      intro hr
      obtain ⟨h', hv'⟩ := (rel_iff_subOne y u v).mp hr
      exact hv hv'
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    intro hr
    obtain ⟨h', _⟩ := (rel_iff_subOne y u v).mp hr
    exact h h'


lemma sqrt_nat_mul_self (a : ℕ) :
    ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg a)]
  push_cast
  rfl

/-- The canonical commutation relation `ã_x ã†_w = ã†_w ã_x + δ_{xw}` (entrywise, sector `m`). -/
lemma ccr1_entry (m : ℕ) (x w : Cube n) (u u' : Fock n m) :
    (aM (k := m) (k' := m + 1) x * adagM (k := m) (k' := m + 1) w) u u' =
      (adagM (k := m - 1) (k' := m) w * aM (k := m - 1) (k' := m) x) u u' +
        (if x = w ∧ u = u' then 1 else 0) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [aM_apply, adagM_apply]
  have hL : ∑ v : Fock n (m + 1),
      (if Rel x v u then ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel w v u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0) =
      ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel w (addOne u x) u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0) := by
    rw [← sum_rel_left x u (fun v => ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel w v u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0))]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  have hR : ∑ v : Fock n (m - 1),
      (if Rel w u v then ((Real.sqrt ((occ v w : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) =
      if h : 1 ≤ occ u w then
        ((Real.sqrt ((occ (subOne u w h) w : ℝ) + 1) : ℝ) : ℂ) *
          (if Rel x u' (subOne u w h) then
            ((Real.sqrt ((occ (subOne u w h) x : ℝ) + 1) : ℝ) : ℂ) else 0)
      else 0 := by
    rw [← sum_rel_right w u (fun v => ((Real.sqrt ((occ v w : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0))]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  rw [hL, hR]
  by_cases hxw : x = w
  · subst hxw
    have hiff : Rel x (addOne u x) u' ↔ u = u' := by
      constructor
      · intro h
        apply fock_ext
        intro z
        have := h z
        rw [occ_addOne] at this
        omega
      · rintro rfl z
        rfl
    by_cases huu : u = u'
    · subst huu
      rw [if_pos (hiff.mpr rfl), if_pos ⟨rfl, rfl⟩]
      by_cases h1 : 1 ≤ occ u x
      · rw [dif_pos h1]
        have hrel : Rel x u (subOne u x h1) := by
          intro z
          rw [occ_subOne]
          split_ifs with hz
          · subst hz
            omega
          · omega
        rw [if_pos hrel, occ_subOne]
        simp only [if_true]
        have e1 : ((occ u x - 1 : ℕ) : ℝ) + 1 = (occ u x : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [e1]
        have e2 := sqrt_nat_mul_self (occ u x + 1)
        have e3 := sqrt_nat_mul_self (occ u x)
        push_cast at e2 e3
        rw [e2, e3]
      · rw [dif_neg h1]
        have h0 : occ u x = 0 := by omega
        rw [h0]
        simp
    · rw [if_neg (fun h => huu (hiff.mp h)), if_neg (fun h => huu h.2)]
      simp only [mul_zero, add_zero]
      split_ifs with h1 h2
      · exfalso
        apply huu
        apply fock_ext
        intro z
        have := h2 z
        rw [occ_subOne] at this
        split_ifs at this with hz
        · subst hz
          omega
        · omega
      · simp
      · rfl
  · rw [if_neg (show ¬ (x = w ∧ u = u') from fun h => hxw h.1), add_zero]
    by_cases h1 : 1 ≤ occ u w
    · rw [dif_pos h1]
      have hiff : Rel w (addOne u x) u' ↔ Rel x u' (subOne u w h1) := by
        constructor
        · intro h z
          have := h z
          rw [occ_addOne] at this
          rw [occ_subOne]
          by_cases hzw : z = w
          · subst hzw
            simp only [if_true, if_neg (Ne.symm hxw)] at this ⊢
            omega
          · by_cases hzx : z = x
            · subst hzx
              simp only [if_true, if_neg hzw] at this ⊢
              omega
            · simp only [if_neg hzw, if_neg hzx] at this ⊢
              omega
        · intro h z
          have := h z
          rw [occ_subOne] at this
          rw [occ_addOne]
          by_cases hzw : z = w
          · subst hzw
            simp only [if_true, if_neg (Ne.symm hxw)] at this ⊢
            omega
          · by_cases hzx : z = x
            · subst hzx
              simp only [if_true, if_neg hzw] at this ⊢
              omega
            · simp only [if_neg hzw, if_neg hzx] at this ⊢
              omega
      by_cases hc : Rel w (addOne u x) u'
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        have hw' : occ u' w + 1 = occ u w := by
          have := hc w
          rw [occ_addOne] at this
          simp only [if_true, if_neg (Ne.symm hxw)] at this
          omega
        rw [occ_subOne, occ_subOne]
        simp only [if_true, if_neg hxw, Nat.sub_zero]
        have e1 : ((occ u w - 1 : ℕ) : ℝ) + 1 = (occ u w : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        have e2 : ((occ u' w : ℕ) : ℝ) + 1 = (occ u w : ℝ) := by
          rw [← hw']
          push_cast
          ring
        rw [e1, e2]
        ring
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        simp
    · rw [dif_neg h1]
      have hc : ¬ Rel w (addOne u x) u' := by
        intro h
        have := h w
        rw [occ_addOne] at this
        simp only [if_true, if_neg (Ne.symm hxw)] at this
        omega
      rw [if_neg hc]
      simp


lemma adag_adag_entry (m : ℕ) (a b : Cube n) (u : Fock n (m + 1)) (v : Fock n (m - 1)) :
    (adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b) u v =
      if h : 1 ≤ occ u a then
        ((Real.sqrt ((occ (subOne u a h) a : ℝ) + 1) : ℝ) : ℂ) *
          (if Rel b (subOne u a h) v then ((Real.sqrt ((occ v b : ℝ) + 1) : ℝ) : ℂ) else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [adagM_apply]
  rw [← sum_rel_right (k := m + 1) a u (fun t => ((Real.sqrt ((occ t a : ℝ) + 1) : ℝ) : ℂ) *
      (if Rel b t v then ((Real.sqrt ((occ v b : ℝ) + 1) : ℝ) : ℂ) else 0))]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

/-- Creation operators commute: `ã†_a ã†_b = ã†_b ã†_a` (entrywise). -/
lemma ccr2_entry (m : ℕ) (a b : Cube n) (u : Fock n (m + 1)) (v : Fock n (m - 1)) :
    (adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b) u v =
      (adagM (k := m) (k' := m + 1) b * adagM (k := m - 1) (k' := m) a) u v := by
  rw [adag_adag_entry, adag_adag_entry]
  by_cases hab : a = b
  · subst hab
    rfl
  · -- the common condition `u = v + e_a + e_b`
    by_cases hP : ∀ z, occ u z = occ v z + (if z = a then 1 else 0) + (if z = b then 1 else 0)
    · have hua : 1 ≤ occ u a := by
        have := hP a
        simp only [if_true] at this
        omega
      have hub : 1 ≤ occ u b := by
        have := hP b
        simp only [if_true] at this
        omega
      rw [dif_pos hua, dif_pos hub]
      have hr1 : Rel b (subOne u a hua) v := by
        intro z
        rw [occ_subOne, hP z]
        split_ifs <;> omega
      have hr2 : Rel a (subOne u b hub) v := by
        intro z
        rw [occ_subOne, hP z]
        split_ifs <;> omega
      rw [if_pos hr1, if_pos hr2, occ_subOne, occ_subOne]
      simp only [if_true]
      have hva : occ u a = occ v a + 1 := by
        have := hP a
        simp only [if_true, if_neg hab] at this
        omega
      have hvb : occ u b = occ v b + 1 := by
        have := hP b
        simp only [if_true, if_neg (Ne.symm hab)] at this
        omega
      have e1 : ((occ u a - 1 : ℕ) : ℝ) + 1 = (occ v a : ℝ) + 1 := by
        rw [hva]
        push_cast
        ring
      have e2 : ((occ u b - 1 : ℕ) : ℝ) + 1 = (occ v b : ℝ) + 1 := by
        rw [hvb]
        push_cast
        ring
      rw [e1, e2]
      ring
    · have hL : ∀ h : 1 ≤ occ u a, ¬ Rel b (subOne u a h) v := by
        intro h hr
        apply hP
        intro z
        have := hr z
        rw [occ_subOne] at this
        by_cases hza : z = a
        · subst hza
          simp only [if_true, if_neg hab] at this ⊢
          omega
        · by_cases hzb : z = b
          · subst hzb
            simp only [if_true, if_neg hza] at this ⊢
            omega
          · simp only [if_neg hza, if_neg hzb] at this ⊢
            omega
      have hR : ∀ h : 1 ≤ occ u b, ¬ Rel a (subOne u b h) v := by
        intro h hr
        apply hP
        intro z
        have := hr z
        rw [occ_subOne] at this
        by_cases hza : z = a
        · subst hza
          simp only [if_true, if_neg hab] at this ⊢
          omega
        · by_cases hzb : z = b
          · subst hzb
            simp only [if_true, if_neg hza] at this ⊢
            omega
          · simp only [if_neg hza, if_neg hzb] at this ⊢
            omega
      rw [dite_eq_right_iff.mpr (fun h => by rw [if_neg (hL h), mul_zero]),
        dite_eq_right_iff.mpr (fun h => by rw [if_neg (hR h), mul_zero])]


/-- `ã_x ã†_w = ã†_w ã_x + δ_{xw}` as matrices on the `m`-boson sector. -/
lemma ccr1 (m : ℕ) (x w : Cube n) :
    aM (k := m) (k' := m + 1) x * adagM (k := m) (k' := m + 1) w =
      adagM (k := m - 1) (k' := m) w * aM (k := m - 1) (k' := m) x +
        (if x = w then (1 : Matrix (Fock n m) (Fock n m) ℂ) else 0) := by
  ext u u'
  rw [ccr1_entry, Matrix.add_apply]
  congr 1
  by_cases hxw : x = w
  · subst hxw
    simp only [true_and, if_true, Matrix.one_apply]
  · simp [hxw]

/-- `ã†_a ã†_b = ã†_b ã†_a`. -/
lemma ccr2 (m : ℕ) (a b : Cube n) :
    adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b =
      adagM (k := m) (k' := m + 1) b * adagM (k := m - 1) (k' := m) a := by
  ext u v
  exact ccr2_entry m a b u v

/-- The single hopping operator without the normalization: `D_y = ∑_x ã†_{x⊕y} ã_x`. -/
noncomputable def D (m : ℕ) (y : Cube n) : Matrix (Fock n m) (Fock n m) ℂ :=
  ∑ x, adagM (k := m - 1) (k' := m) (xorC x y) * aM (k := m - 1) (k' := m) x

/-- `[D_y, ã†_w] = ã†_{w⊕y}`. -/
lemma D_comm_adagM (m : ℕ) (y w : Cube n) :
    D (m + 1) y * adagM (k := m) (k' := m + 1) w =
      adagM (k := m) (k' := m + 1) w * D m y + adagM (k := m) (k' := m + 1) (xorC w y) := by
  unfold D
  rw [Matrix.sum_mul, Matrix.mul_sum]
  have h : ∀ x : Cube n,
      adagM (k := m + 1 - 1) (k' := m + 1) (xorC x y) * aM (k := m + 1 - 1) (k' := m + 1) x *
        adagM (k := m) (k' := m + 1) w =
      adagM (k := m) (k' := m + 1) w *
          (adagM (k := m - 1) (k' := m) (xorC x y) * aM (k := m - 1) (k' := m) x) +
        (if x = w then adagM (k := m) (k' := m + 1) (xorC x y) else 0) := by
    intro x
    show adagM (k := m) (k' := m + 1) (xorC x y) * aM (k := m) (k' := m + 1) x *
        adagM (k := m) (k' := m + 1) w = _
    rw [Matrix.mul_assoc, ccr1, Matrix.mul_add, ← Matrix.mul_assoc, ccr2, Matrix.mul_assoc]
    congr 1
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp


lemma neg_one_pow_card {α : Type} (s : Finset α) :
    ((-1 : ℂ) ^ s.card) = if Odd s.card then -1 else 1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · rw [Nat.not_odd_iff_even] at h
    exact h.neg_one_pow

lemma sgnC_eq_prod (x y : Cube n) : sgnC x y = ∏ b, (if x b && y b then (-1 : ℂ) else 1) := by
  unfold sgnC dotC
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [neg_one_pow_card]
  simp only [decide_eq_true_eq]

lemma sgnC_xor (z w y : Cube n) : sgnC z (xorC w y) = sgnC z w * sgnC z y := by
  rw [sgnC_eq_prod, sgnC_eq_prod, sgnC_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  unfold xorC
  cases z b <;> cases w b <;> cases y b <;> simp

lemma dotC_comm (x y : Cube n) : dotC x y = dotC y x := by
  unfold dotC
  congr 3
  ext i
  simp [Bool.and_comm]

lemma xorC_invol (y : Cube n) : Function.Involutive (fun w : Cube n => xorC w y) := by
  intro w
  funext i
  simp [xorC]

/-- `[D_y, â†_z] = (−1)^{z·y} â†_z`. -/
lemma D_comm_adagP (m : ℕ) (y z : Cube n) :
    D (m + 1) y * adagP (k := m) (k' := m + 1) z =
      adagP (k := m) (k' := m + 1) z * D m y + sgnC z y • adagP (k := m) (k' := m + 1) z := by
  unfold adagP
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, D_comm_adagM, Matrix.smul_mul, smul_add, Finset.sum_add_distrib,
    smul_add]
  congr 1
  rw [smul_comm]
  congr 1
  have hre : ∑ w : Cube n, sgnC z w • adagM (k := m) (k' := m + 1) (xorC w y) =
      ∑ w : Cube n, sgnC z (xorC w y) • adagM (k := m) (k' := m + 1) w := by
    apply Fintype.sum_bijective _ (xorC_invol y).bijective
    intro w
    show sgnC z w • adagM (k := m) (k' := m + 1) (xorC w y) =
      sgnC z (xorC (xorC w y) y) • adagM (k := m) (k' := m + 1) (xorC w y)
    have hxx : xorC (xorC w y) y = w := xorC_invol y w
    rw [hxx]
  rw [hre, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [sgnC_xor, smul_smul, mul_comm]

lemma adagM_same (k : ℕ) (y : Cube n) : adagM (k := k) (k' := k) y = 0 := by
  ext u v
  rw [adagM_apply, if_neg]
  · rfl
  · intro h
    have h1 : ∑ x, occ u x = ∑ x, (occ v x + (if x = y then 1 else 0)) :=
      Finset.sum_congr rfl (fun x _ => h x)
    rw [sum_ite_eq_add, occ_sum, occ_sum] at h1
    omega

/-- `D_y â†_{s₁} ⋯ â†_{s_m} |vac⟩ = (∑_i (−1)^{s_i·y}) â†_{s₁} ⋯ â†_{s_m} |vac⟩`. -/
lemma D_createPos (m : ℕ) (y : Cube n) (s : Fin m → Cube n) :
    D m y *ᵥ createPos m s = (∑ i, sgnC (s i) y) • createPos m s := by
  induction m with
  | zero =>
    have hD : D 0 y = 0 := by
      unfold D
      apply Finset.sum_eq_zero
      intro x _
      rw [show adagM (k := 0 - 1) (k' := 0) (xorC x y) = 0 from adagM_same 0 _, Matrix.zero_mul]
    rw [hD, Matrix.zero_mulVec]
    simp
  | succ m ih =>
    show D (m + 1) y *ᵥ (adagP (k := m) (k' := m + 1) (s 0) *ᵥ createPos m (fun i => s i.succ)) =
      (∑ i, sgnC (s i) y) • (adagP (k := m) (k' := m + 1) (s 0) *ᵥ
        createPos m (fun i => s i.succ))
    rw [Matrix.mulVec_mulVec, D_comm_adagP, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ih (fun i => s i.succ), Matrix.mulVec_smul, Matrix.smul_mulVec, ← add_smul,
      Fin.sum_univ_succ]
    congr 1
    exact add_comm _ _


/-- Lemma 11.4: `G̃_y² |tt_S⟩ = γ_y^{(S)} |tt_S⟩`. -/
lemma Gt2_createPos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Gt2 (ℓ := ℓ) y *ᵥ createPos ℓ s = (gammaS s y : ℂ) • createPos ℓ s := by
  have hG : Gt (ℓ := ℓ) y = ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) • D ℓ y := rfl
  unfold Gt2
  rw [← Matrix.mulVec_mulVec, hG]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, D_createPos, smul_smul]
  congr 1
  unfold gammaS
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsq : ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) = (ℓ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
    push_cast
    rfl
  have hsC : ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hl).ne'
  have hsum : (∑ i, sgnC (s i) y) =
      ((∑ i, (if dotC y (s i) then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold sgnC
    rw [dotC_comm]
    split_ifs <;> push_cast <;> rfl
  rw [hsum]
  push_cast
  have hlC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [← hsq]
  field_simp

/-- The number operator: `ã†_x ã_x` is diagonal with entries `u_x`. -/
lemma num_entry (m : ℕ) (x : Cube n) (u u' : Fock n m) :
    (adagM (k := m - 1) (k' := m) x * aM (k := m - 1) (k' := m) x) u u' =
      if u = u' then (occ u x : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [aM_apply, adagM_apply]
  rw [show (∑ v : Fock n (m - 1),
      (if Rel x u v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0)) =
      ∑ v : Fock n (m - 1), (if Rel x u v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) else 0) from
      Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)]
  rw [sum_rel_right]
  by_cases h1 : 1 ≤ occ u x
  · rw [dif_pos h1]
    have hiff : Rel x u' (subOne u x h1) ↔ u = u' := by
      constructor
      · intro h
        apply fock_ext
        intro z
        have := h z
        rw [occ_subOne] at this
        by_cases hz : z = x
        · subst hz
          simp only [if_true] at this
          omega
        · simp only [if_neg hz] at this
          omega
      · rintro rfl z
        rw [occ_subOne]
        by_cases hz : z = x
        · subst hz
          simp only [if_true]
          omega
        · simp only [if_neg hz]
          omega
    by_cases huu : u = u'
    · rw [if_pos (hiff.mpr huu), if_pos huu, occ_subOne]
      simp only [if_true]
      have e1 : ((occ u x - 1 : ℕ) : ℝ) + 1 = (occ u x : ℝ) := by
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [e1, sqrt_nat_mul_self]
    · rw [if_neg (fun h => huu (hiff.mp h)), if_neg huu, mul_zero]
  · rw [dif_neg h1]
    split_ifs with huu
    · have : occ u x = 0 := by omega
      rw [this]
      simp
    · rfl

/-- `∑_x ã†_x ã_x = m · 𝟙` on the `m`-boson sector. -/
lemma num_total (m : ℕ) :
    ∑ x : Cube n, adagM (k := m - 1) (k' := m) x * aM (k := m - 1) (k' := m) x =
      (m : ℂ) • (1 : Matrix (Fock n m) (Fock n m) ℂ) := by
  ext u u'
  rw [Matrix.sum_apply]
  simp_rw [num_entry]
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases huu : u = u'
  · simp only [if_pos huu, smul_eq_mul, mul_one]
    rw [← Nat.cast_sum, occ_sum]
  · simp [huu]



/-! ### Lowering the condensate occupation -/

/-- `M` lowers the occupation of the condensate mode by at most `a`. -/
def LowBy {k k' : ℕ} (M : Matrix (Fock n k') (Fock n k) ℂ) (a : ℕ) : Prop :=
  ∀ u w, M u w ≠ 0 → occ w (zeroC n) ≤ occ u (zeroC n) + a

lemma lowBy_adagM {k k' : ℕ} (y : Cube n) : LowBy (adagM (k := k) (k' := k') y) 0 := by
  intro u w h
  rw [adagM_apply] at h
  split_ifs at h with hr
  · have := hr (zeroC n)
    omega
  · exact absurd rfl h

lemma lowBy_aM {k k' : ℕ} (x : Cube n) : LowBy (aM (k := k) (k' := k') x) 1 := by
  intro t w h
  rw [aM_apply] at h
  split_ifs at h with hr
  · have := hr (zeroC n)
    split_ifs at this <;> omega
  · exact absurd rfl h

lemma lowBy_mul {k₁ k₂ k₃ : ℕ} (A : Matrix (Fock n k₁) (Fock n k₂) ℂ)
    (B : Matrix (Fock n k₂) (Fock n k₃) ℂ) (a b : ℕ) (hA : LowBy A a) (hB : LowBy B b) :
    LowBy (A * B) (a + b) := by
  intro u w h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA u t (left_ne_zero_of_mul ht)
  have h2 := hB t w (right_ne_zero_of_mul ht)
  omega

lemma lowBy_sum {k k' : ℕ} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fock n k') (Fock n k) ℂ)
    (a : ℕ) (h : ∀ i ∈ s, LowBy (f i) a) : LowBy (∑ i ∈ s, f i) a := by
  intro u w hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h i hi u w hi'

lemma lowBy_smul {k k' : ℕ} (c : ℂ) (M : Matrix (Fock n k') (Fock n k) ℂ) (a : ℕ)
    (h : LowBy M a) : LowBy (c • M) a := by
  intro u w hne
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact h u w (right_ne_zero_of_mul hne)

lemma lowBy_mono {k k' : ℕ} (M : Matrix (Fock n k') (Fock n k) ℂ) (a b : ℕ) (hab : a ≤ b)
    (h : LowBy M a) : LowBy M b := by
  intro u w hne
  have := h u w hne
  omega

lemma lowBy_one {k : ℕ} : LowBy (1 : Matrix (Fock n k) (Fock n k) ℂ) 0 := by
  intro u w hne
  rw [Matrix.one_apply] at hne
  split_ifs at hne with h
  · subst h
    omega
  · exact absurd rfl hne

lemma lowBy_Gt (ℓ : ℕ) (y : Cube n) : LowBy (Gt (ℓ := ℓ) y) 1 := by
  unfold Gt
  apply lowBy_smul
  apply lowBy_sum
  intro x _
  have := lowBy_mul _ _ 0 1 (lowBy_adagM (k := ℓ - 1) (k' := ℓ) (xorC x y))
    (lowBy_aM (k := ℓ - 1) (k' := ℓ) x)
  simpa using this

lemma lowBy_Gt2 (ℓ : ℕ) (y : Cube n) : LowBy (Gt2 (ℓ := ℓ) y) 2 := by
  unfold Gt2
  exact lowBy_mul _ _ 1 1 (lowBy_Gt ℓ y) (lowBy_Gt ℓ y)

lemma lowBy_Ht (ℓ : ℕ) (y : Cube n) : LowBy (Ht (ℓ := ℓ) y) 2 := by
  unfold Ht
  apply lowBy_smul
  apply lowBy_sum
  intro x _
  apply lowBy_sum
  intro x' _
  have h1 := lowBy_mul _ _ 0 0 (lowBy_adagM (k := ℓ - 1) (k' := ℓ) (xorC x y))
    (lowBy_adagM (k := ℓ - 2) (k' := ℓ - 1) (xorC x' y))
  have h2 := lowBy_mul _ _ _ 1 h1 (lowBy_aM (k := ℓ - 2) (k' := ℓ - 1) x)
  have h3 := lowBy_mul _ _ _ 1 h2 (lowBy_aM (k := ℓ - 1) (k' := ℓ) x')
  simpa using h3

lemma lowBy_pow {ℓ : ℕ} (M : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (a : ℕ) (h : LowBy M a) (b : ℕ) :
    LowBy (M ^ b) (a * b) := by
  induction b with
  | zero => simpa using (lowBy_one (n := n) (k := ℓ))
  | succ b ih =>
    rw [pow_succ]
    have := lowBy_mul _ _ _ _ ih h
    rw [show a * (b + 1) = a * b + a by ring]
    exact this

lemma lowBy_list_prod {ℓ : ℕ} (L : List (Matrix (Fock n ℓ) (Fock n ℓ) ℂ)) (a : ℕ)
    (h : ∀ M ∈ L, LowBy M a) : LowBy L.prod (a * L.length) := by
  induction L with
  | nil => simpa using (lowBy_one (n := n) (k := ℓ))
  | cons M L ih =>
    rw [List.prod_cons, List.length_cons]
    have h1 := h M (List.mem_cons_self)
    have h2 := ih (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))
    have := lowBy_mul _ _ _ _ h1 h2
    rw [show a * (L.length + 1) = a + a * L.length by ring]
    exact this

lemma con_cond_iff {ℓ : ℕ} (x : ℝ) (u : Fock n ℓ) :
    (QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) x) u u = if (ℓ : ℝ) - x ≤ (occ u (zeroC n) : ℝ) then 1 else 0 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.diagonal_apply_eq]

/-- An operator lowering the condensate by at most `a` maps `m`-condensates into
`(m + a)`-condensates. -/
lemma con_of_lowBy {ℓ : ℕ} (M : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (m : ℝ) (a : ℕ) (h : LowBy M a) :
    (1 - QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) (m + a)) * M * QMAQCMASpecForr.Con m = 0 := by
  ext u w
  unfold QMAQCMASpecForr.Con
  rw [Matrix.mul_diagonal, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.zero_apply]
  by_cases hw : (ℓ : ℝ) - m ≤ (occ w (zeroC n) : ℝ)
  · rw [if_pos hw, mul_one]
    by_cases hM : M u w = 0
    · rw [hM]
      simp
    · have := h u w hM
      have hu : (ℓ : ℝ) - (m + a) ≤ (occ u (zeroC n) : ℝ) := by
        have : (occ w (zeroC n) : ℝ) ≤ (occ u (zeroC n) : ℝ) + a := by exact_mod_cast this
        linarith
      rw [if_pos hu, one_mul, sub_self]
  · rw [if_neg hw, mul_zero]


/-- Orthogonality of characters: `∑_x (−1)^{x·y} = 2^n [y = 0]`. -/
lemma sum_sgnC (y : Cube n) : ∑ x : Cube n, sgnC x y = if y = zeroC n then (2 : ℂ) ^ n else 0 := by
  simp_rw [sgnC_eq_prod]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool)
    (fun b c => if c && y b then (-1 : ℂ) else 1)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hb : ∀ b : Fin n, (∑ c : Bool, (if c && y b then (-1 : ℂ) else 1)) =
      if y b then 0 else 2 := by
    intro b
    cases hy : y b <;> simp [hy] <;> norm_num
  simp_rw [hb]
  split_ifs with hy
  · subst hy
    simp [zeroC]
  · have : ∃ b, y b = true := by
      by_contra hc
      push Not at hc
      apply hy
      funext b
      simpa [zeroC] using hc b
    obtain ⟨b, hb⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [hb]


lemma xorC_eq_zero_iff (y y' : Cube n) : xorC y y' = zeroC n ↔ y = y' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [xorC, zeroC] at this
    cases hy : y i <;> cases hy' : y' i <;> simp_all
  · rintro rfl
    funext i
    simp [xorC, zeroC]

lemma sum_sgnC_mul (y y' : Cube n) :
    ∑ x : Cube n, sgnC x y * sgnC x y' = if y = y' then (2 : ℂ) ^ n else 0 := by
  simp_rw [← sgnC_xor]
  rw [sum_sgnC]
  by_cases h : y = y'
  · rw [if_pos ((xorC_eq_zero_iff y y').mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((xorC_eq_zero_iff y y').mp h')), if_neg h]

lemma star_sgnC (x y : Cube n) : star (sgnC x y) = sgnC x y := by
  unfold sgnC
  split_ifs <;> simp

lemma adagP_conj {k k' : ℕ} (x : Cube n) :
    (adagP (k := k) (k' := k') x)ᴴ =
      ((Real.sqrt (2 ^ n))⁻¹ : ℂ) • ∑ y, sgnC x y • aM (k := k) (k' := k') y := by
  unfold adagP aM
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [Complex.star_def, Complex.conj_ofReal]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.conjTranspose_smul, star_sgnC]

lemma sum_adagP_mul_conj {k k' : ℕ} :
    ∑ x : Cube n, adagP (k := k) (k' := k') x * (adagP (k := k) (k' := k') x)ᴴ =
      ∑ y : Cube n, adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y := by
  simp_rw [adagP_conj]
  unfold adagP
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n))⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2.le]
    push_cast
    rfl
  rw [hc]
  -- exchange the order of summation
  have hsum : ∑ x : Cube n, ∑ y : Cube n, ∑ y' : Cube n,
      (sgnC x y * sgnC x y') • (adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y') =
      ∑ y : Cube n, ∑ y' : Cube n, (∑ x : Cube n, sgnC x y * sgnC x y') •
        (adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y') := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y' _
    rw [Finset.sum_smul]
  rw [hsum]
  simp_rw [sum_sgnC_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]


lemma vecMulVec_mulVec {α β : Type} [Fintype α] [Fintype β] (A : Matrix β α ℂ) (v : α → ℂ) :
    vecMulVec (A *ᵥ v) (star (A *ᵥ v)) = A * vecMulVec v (star v) * Aᴴ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Completeness of the position Fock states: `∑_s |s⟩⟨s| = ℓ! · 𝟙` for the unnormalized
states `â†_{s₁} ⋯ â†_{s_ℓ}|vac⟩`. -/
lemma sum_createPos_outer (ℓ : ℕ) :
    ∑ s : Fin ℓ → Cube n, vecMulVec (createPos ℓ s) (star (createPos ℓ s)) =
      ((ℓ.factorial : ℕ) : ℂ) • (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) := by
  induction ℓ with
  | zero =>
    rw [Fintype.sum_unique]
    ext u w
    have hu : u = w := fock_ext (fun x => by
      have h1 := occ_le u x
      have h2 := occ_le w x
      omega)
    subst hu
    simp [createPos, vac, vecMulVec_apply]
  | succ ℓ ih =>
    have hsplit : ∑ s : Fin (ℓ + 1) → Cube n, vecMulVec (createPos (ℓ + 1) s)
        (star (createPos (ℓ + 1) s)) =
        ∑ x : Cube n, ∑ t : Fin ℓ → Cube n,
          vecMulVec (adagP (k := ℓ) (k' := ℓ + 1) x *ᵥ createPos ℓ t)
            (star (adagP (k := ℓ) (k' := ℓ + 1) x *ᵥ createPos ℓ t)) := by
      rw [← Fintype.sum_prod_type']
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Cube n)).sum_comp]
      apply Finset.sum_congr rfl
      intro p _
      show vecMulVec (adagP (k := ℓ) (k' := ℓ + 1) ((Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) 0) *ᵥ
          createPos ℓ (fun i => (Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) i.succ))
          (star (adagP (k := ℓ) (k' := ℓ + 1) ((Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) 0) *ᵥ
          createPos ℓ (fun i => (Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) i.succ))) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    simp_rw [vecMulVec_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    rw [← Finset.smul_sum, sum_adagP_mul_conj]
    have hN := num_total (n := n) (ℓ + 1)
    rw [show (ℓ + 1 - 1) = ℓ from rfl] at hN
    rw [hN, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

lemma vecMulVec_smul_smul {α : Type} (a b : ℂ) (v w : α → ℂ) :
    vecMulVec (a • v) (b • w) = (a * b) • vecMulVec v w := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- `∑_S |tt_S⟩⟨tt_S| = 𝟙`. -/
lemma diagPos_one (ℓ : ℕ) :
    diagPos (n := n) (ℓ := ℓ) (fun _ => (1 : ℂ)) = 1 := by
  unfold diagPos ttVec
  have hterm : ∀ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * 1) •
      vecMulVec (((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ : ℂ) • createPos ℓ s)
        (star (((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ : ℂ) • createPos ℓ s)) =
      (((ℓ.factorial : ℕ) : ℂ)⁻¹) • vecMulVec (createPos ℓ s) (star (createPos ℓ s)) := by
    intro s
    have hP : 0 < ∏ x, ((cnt s x).factorial : ℝ) :=
      Finset.prod_pos (fun x _ => by exact_mod_cast Nat.factorial_pos _)
    have hsq := Real.mul_self_sqrt hP.le
    have hspos : 0 < Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) := Real.sqrt_pos.mpr hP
    rw [star_smul, vecMulVec_smul_smul, smul_smul]
    · congr 1
      unfold msumWeight
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
      have hsC : ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hspos.ne'
      have hFC : ((ℓ.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
      have hPC : ((∏ x, ((cnt s x).factorial : ℝ) : ℝ) : ℂ) =
          ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq]
      push_cast at hPC ⊢
      rw [hPC]
      field_simp
  rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.smul_sum, sum_createPos_outer, smul_smul]
  have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
  have hFC : ((ℓ.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  rw [inv_mul_cancel₀ hFC, one_smul]


lemma mul_vecMulVec' {α β : Type} [Fintype α] (M : Matrix β α ℂ) (v w : α → ℂ) :
    M * vecMulVec v w = vecMulVec (M *ᵥ v) w := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma diag_eigen (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Gt2 (ℓ := ℓ) y * vecMulVec (ttVec s) (star (ttVec s)) =
      (gammaS s y : ℂ) • vecMulVec (ttVec s) (star (ttVec s)) := by
  rw [mul_vecMulVec']
  have h : Gt2 (ℓ := ℓ) y *ᵥ ttVec s = (gammaS s y : ℂ) • ttVec s := by
    unfold ttVec
    rw [Matrix.mulVec_smul, Gt2_createPos ℓ hℓ y s, smul_comm]
  rw [h]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

lemma diagPos_mul_gamma (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (f : (Fin ℓ → Cube n) → ℂ) :
    diagPos (fun s => (gammaS s y : ℂ) * f s) = Gt2 (ℓ := ℓ) y * diagPos f := by
  unfold diagPos
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul, diag_eigen ℓ hℓ y s, smul_smul]
  congr 1
  ring

lemma diagPos_pow_gamma (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (f : (Fin ℓ → Cube n) → ℂ) (b : ℕ) :
    diagPos (fun s => (gammaS s y : ℂ) ^ b * f s) = Gt2 (ℓ := ℓ) y ^ b * diagPos f := by
  induction b with
  | zero => simp
  | succ b ih =>
    have : (fun s => (gammaS s y : ℂ) ^ (b + 1) * f s) =
        (fun s => (gammaS s y : ℂ) * ((gammaS s y : ℂ) ^ b * f s)) := by
      funext s
      ring
    rw [this, diagPos_mul_gamma ℓ hℓ y, ih, pow_succ', Matrix.mul_assoc]

lemma diagPos_sum (ℓ : ℕ) {ι : Type} (S : Finset ι) (c : ι → ℂ) (g : ι → (Fin ℓ → Cube n) → ℂ) :
    diagPos (fun s => ∑ i ∈ S, c i * g i s) = ∑ i ∈ S, c i • diagPos (g i) := by
  unfold diagPos
  simp_rw [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ring

/-- The monomial case of the second part of Fact 11.5. -/
lemma monomial_case (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r : ℕ) (v : Cube n →₀ ℕ) :
    ∀ D : ℕ, (v.sum fun _ e => e) ≤ D →
      (1 - QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) ((r : ℝ) + 2 * D)) *
        diagPos (fun s => (((∏ y, (gammaS s y) ^ (v y) : ℝ)) : ℂ)) *
          QMAQCMASpecForr.Con (r : ℝ) = 0 := by
  induction v using Finsupp.induction with
  | zero =>
    intro D _
    have h1 : (fun s : Fin ℓ → Cube n => (((∏ y, (gammaS s y) ^ ((0 : Cube n →₀ ℕ) y) : ℝ)) : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext s
      simp
    rw [h1, diagPos_one]
    have := con_of_lowBy (n := n) (ℓ := ℓ) 1 (r : ℝ) (2 * D)
      (lowBy_mono _ 0 _ (Nat.zero_le _) lowBy_one)
    push_cast at this
    exact this
  | single_add a b f ha hb ih =>
    intro D hD
    have hdeg : ((Finsupp.single a b + f).sum fun _ e => e) = b + (f.sum fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hdeg] at hD
    have hfun : (fun s : Fin ℓ → Cube n =>
        (((∏ y, (gammaS s y) ^ ((Finsupp.single a b + f) y) : ℝ)) : ℂ)) =
        fun s => (gammaS s a : ℂ) ^ b * (((∏ y, (gammaS s y) ^ (f y) : ℝ)) : ℂ) := by
      funext s
      simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single a]
      · simp
      · intro y _ hy
        rw [Finsupp.single_apply, if_neg (Ne.symm hy), pow_zero]
      · intro h
        exact absurd (Finset.mem_univ a) h
    rw [hfun, diagPos_pow_gamma ℓ hℓ a]
    set D' := D - b with hD'
    have hIH := ih D' (by omega)
    set X := diagPos (n := n) (ℓ := ℓ) (fun s => (((∏ y, (gammaS s y) ^ (f y) : ℝ)) : ℂ)) with hX
    have hXc : X * QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) (r : ℝ) =
        QMAQCMASpecForr.Con ((r : ℝ) + 2 * D') * X * QMAQCMASpecForr.Con (r : ℝ) := by
      have := hIH
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
      exact this
    have hlow := con_of_lowBy (n := n) (ℓ := ℓ) (Gt2 (ℓ := ℓ) a ^ b) ((r : ℝ) + 2 * D') (2 * b)
      (lowBy_pow _ 2 (lowBy_Gt2 ℓ a) b)
    have hcast : (r : ℝ) + 2 * D' + ((2 * b : ℕ) : ℝ) = (r : ℝ) + 2 * D := by
      rw [hD']
      push_cast [Nat.cast_sub (show b ≤ D by omega)]
      ring
    rw [hcast] at hlow
    calc (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * (Gt2 (ℓ := ℓ) a ^ b * X) *
          QMAQCMASpecForr.Con (r : ℝ)
        = (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            (X * QMAQCMASpecForr.Con (r : ℝ)) := by simp only [Matrix.mul_assoc]
      _ = (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            (QMAQCMASpecForr.Con ((r : ℝ) + 2 * D') * X * QMAQCMASpecForr.Con (r : ℝ)) := by
          rw [← hXc]
      _ = ((1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            QMAQCMASpecForr.Con ((r : ℝ) + 2 * D')) * (X * QMAQCMASpecForr.Con (r : ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hlow, Matrix.zero_mul]

end Fact115Proof

open Fact115Proof

/-- **Fact 11.5** (arXiv:2511.09551v2, p. 56). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r k : ℕ) (y : Fin k → Cube n) :
    (1 - Con (ℓ := ℓ) ((r : ℝ) + 2 * k)) *
        ((List.finRange k).reverse.map fun i => Ht (ℓ := ℓ) (y i)).prod * Con (r : ℝ) = 0 ∧
      ∀ p : MvPolynomial (Cube n) ℝ,
        (1 - Con (ℓ := ℓ) ((r : ℝ) + 2 * p.totalDegree)) *
            diagPos (fun s => ((MvPolynomial.eval (fun y => gammaS s y) p : ℝ) : ℂ)) *
            Con (r : ℝ) = 0 := by
  constructor
  · have hlow := lowBy_list_prod ((List.finRange k).reverse.map fun i => Ht (ℓ := ℓ) (y i)) 2
      (by
        intro M hM
        rw [List.mem_map] at hM
        obtain ⟨i, _, rfl⟩ := hM
        exact lowBy_Ht ℓ (y i))
    have h := con_of_lowBy _ (r : ℝ) _ hlow
    rw [List.length_map, List.length_reverse, List.length_finRange] at h
    push_cast at h
    exact h
  · intro p
    have hev : (fun s : Fin ℓ → Cube n => ((MvPolynomial.eval (fun y => gammaS s y) p : ℝ) : ℂ)) =
        fun s => ∑ d ∈ p.support, ((p.coeff d : ℝ) : ℂ) * (((∏ y, (gammaS s y) ^ (d y) : ℝ)) : ℂ) := by
      funext s
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hev, diagPos_sum, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro d hd
    rw [Matrix.mul_smul, Matrix.smul_mul,
      monomial_case ℓ hℓ r d p.totalDegree (MvPolynomial.le_totalDegree hd), smul_zero]
