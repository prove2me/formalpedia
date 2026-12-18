-- Prove2me | solution 1 for QMAQCMASpecForr.corollary_11_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:53:11.347795+00:00
-- url     : https://prove2.me/submissions/4ee64644-0913-4a20-85a8-100329f5798a

import Mathlib
import Definitions.hex_46.hex_60.Def_QMAQCMASpecForr_Compressed

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace L112Proof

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



/-! ### Spectral facts for the position states -/

lemma xorC_xorC (x y : Cube n) : xorC (xorC x y) y = x := by
  funext i
  simp [xorC]

lemma Gt_herm (ℓ : ℕ) (y : Cube n) : (Gt (ℓ := ℓ) y)ᴴ = Gt (ℓ := ℓ) y := by
  unfold Gt
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) = ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hs : ∑ x, (adagM (k := ℓ - 1) (k' := ℓ) (xorC x y) * aM (k := ℓ - 1) (k' := ℓ) x)ᴴ =
      ∑ x, adagM (k := ℓ - 1) (k' := ℓ) (xorC x y) * aM (k := ℓ - 1) (k' := ℓ) x := by
    have e : ∀ x : Cube n, (adagM (k := ℓ - 1) (k' := ℓ) (xorC x y) * aM (k := ℓ - 1) (k' := ℓ) x)ᴴ =
        adagM (k := ℓ - 1) (k' := ℓ) x * aM (k := ℓ - 1) (k' := ℓ) (xorC x y) := by
      intro x
      rw [Matrix.conjTranspose_mul]
      unfold aM
      rw [Matrix.conjTranspose_conjTranspose]
    simp_rw [e]
    exact Equiv.sum_comp (xorC_invol y).toPerm
      (fun x => adagM (k := ℓ - 1) (k' := ℓ) x * aM (k := ℓ - 1) (k' := ℓ) (xorC x y)) |>.symm.trans
      (Finset.sum_congr rfl (fun x _ => by simp only [Function.Involutive.coe_toPerm, xorC_xorC]))
  rw [hc, hs]

lemma Gt2_herm (ℓ : ℕ) (y : Cube n) : (Gt2 (ℓ := ℓ) y)ᴴ = Gt2 (ℓ := ℓ) y := by
  unfold Gt2
  rw [Matrix.conjTranspose_mul, Gt_herm]

/-- `|tt_s⟩⟨tt_s|`. -/
noncomputable def Pmat {ℓ : ℕ} (s : Fin ℓ → Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  vecMulVec (ttVec s) (star (ttVec s))

lemma Pmat_herm {ℓ : ℕ} (s : Fin ℓ → Cube n) : (Pmat s)ᴴ = Pmat s := by
  unfold Pmat
  ext i j
  simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

lemma Pmat_mul_Gt2 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Pmat s * Gt2 (ℓ := ℓ) y = (gammaS s y : ℂ) • Pmat s := by
  have h := diag_eigen ℓ hℓ y s
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] at h2
  have hP : (vecMulVec (ttVec s) (star (ttVec s)))ᴴ = Pmat s := Pmat_herm s
  rw [hP, Gt2_herm] at h2
  rw [h2]
  simp [Complex.star_def, Complex.conj_ofReal]

lemma Pmat_mul_Pmat_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (s s' : Fin ℓ → Cube n)
    (h : gammaS s ≠ gammaS s') : Pmat s * Pmat s' = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, gammaS s y ≠ gammaS s' y := by
    by_contra hc
    apply h
    funext y
    by_contra hy
    exact hc ⟨y, hy⟩
  have e1 : Pmat s * Gt2 (ℓ := ℓ) y * Pmat s' = (gammaS s y : ℂ) • (Pmat s * Pmat s') := by
    rw [Pmat_mul_Gt2 ℓ hℓ y s, Matrix.smul_mul]
  have e2 : Pmat s * Gt2 (ℓ := ℓ) y * Pmat s' = (gammaS s' y : ℂ) • (Pmat s * Pmat s') := by
    rw [Matrix.mul_assoc]
    have := diag_eigen ℓ hℓ y s'
    change Gt2 y * Pmat s' = (gammaS s' y : ℂ) • Pmat s' at this
    rw [this, Matrix.mul_smul]
  have e3 : ((gammaS s y : ℂ) - (gammaS s' y : ℂ)) • (Pmat s * Pmat s') = 0 := by
    rw [sub_smul, ← e1, ← e2, sub_self]
  have hne : ((gammaS s y : ℂ) - (gammaS s' y : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hy
  exact (smul_eq_zero.mp e3).resolve_left hne

lemma sum_w_Pmat (ℓ : ℕ) :
    ∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) • Pmat s = (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) := by
  have h := diagPos_one (n := n) ℓ
  unfold diagPos at h
  simp only [mul_one] at h
  exact h


/-! ### The unitary `𝒱₁` -/

open scoped Kronecker

/-- The `U`-register block of `𝒱₁` for the tuple `s`. -/
noncomputable def Bs {ℓ : ℕ} (s : Fin ℓ → Cube n) : Matrix (UT n) (UT n) ℂ :=
  fun u u' => ∏ y, v1Block s y (u y) (u' y)

lemma V1_eq (ℓ : ℕ) : V1 (n := n) (ℓ := ℓ) =
    ∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) • (Bs s ⊗ₖ Pmat s) := rfl

lemma Bs_congr {ℓ : ℕ} (s s' : Fin ℓ → Cube n) (h : gammaS s = gammaS s') : Bs s = Bs s' := by
  unfold Bs v1Block
  rw [h]

lemma v1Block_star {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (a b : Bool) :
    star (v1Block s y a b) = v1Block s y a b := by
  unfold v1Block
  cases a <;> cases b <;> simp [Complex.star_def, Complex.conj_ofReal]

lemma q_bounds {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) :
    0 ≤ (1 / 2 : ℝ) * Real.exp (-kappa * gammaS s y) ∧
      (1 / 2 : ℝ) * Real.exp (-kappa * gammaS s y) ≤ 1 := by
  constructor
  · positivity
  · have h1 : Real.exp (-kappa * gammaS s y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hk : 0 < kappa := by unfold kappa; norm_num
      have hg : 0 ≤ gammaS s y := by unfold gammaS; positivity
      nlinarith
    linarith

lemma v1Block_orth {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (a a' : Bool) :
    ∑ c : Bool, v1Block s y a c * v1Block s y a' c = if a = a' then 1 else 0 := by
  obtain ⟨hq0, hq1⟩ := q_bounds s y
  set q := (1 / 2 : ℝ) * Real.exp (-kappa * gammaS s y) with hq
  have h1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) = 1 - q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  have h2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  rw [Fintype.sum_bool]
  unfold v1Block
  simp only [← hq]
  cases a <;> cases a'
  · simp only [if_true]
    linear_combination h1 + h2
  · simp only [Bool.false_eq_true, if_false]
    ring
  · simp only [Bool.true_eq_false, if_false]
    ring
  · simp only [if_true]
    linear_combination h1 + h2

lemma Bs_mul_conj {ℓ : ℕ} (s : Fin ℓ → Cube n) : Bs s * (Bs s)ᴴ = 1 := by
  ext u u''
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Bs, star_prod, v1Block_star]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun y c => v1Block s y (u y) c * v1Block s y (u'' y) c)]
  · simp_rw [v1Block_orth]
    by_cases h : u = u''
    · subst h
      simp
    · rw [if_neg h]
      obtain ⟨y, hy⟩ : ∃ y, u y ≠ u'' y := by
        by_contra hc
        apply h
        funext y
        by_contra hy
        exact hc ⟨y, hy⟩
      exact Finset.prod_eq_zero (Finset.mem_univ y) (if_neg hy)


lemma sum_smul_one_kron {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {ι : Type}
    (S : Finset ι) (c : ι → ℂ) (M : ι → Matrix β β ℂ) :
    ∑ i ∈ S, c i • ((1 : Matrix α α ℂ) ⊗ₖ M i) = (1 : Matrix α α ℂ) ⊗ₖ (∑ i ∈ S, c i • M i) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma V1_mul_conj (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : V1 (n := n) (ℓ := ℓ) * (V1 (n := n) (ℓ := ℓ))ᴴ = 1 := by
  rw [V1_eq, Matrix.conjTranspose_sum, Finset.sum_mul_sum]
  have hterm : ∀ s s' : Fin ℓ → Cube n, ((msumWeight s : ℂ) • (Bs s ⊗ₖ Pmat s)) *
      ((msumWeight s' : ℂ) • (Bs s' ⊗ₖ Pmat s'))ᴴ =
      ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) • ((1 : Matrix (UT n) (UT n) ℂ) ⊗ₖ (Pmat s * Pmat s')) := by
    intro s s'
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Pmat_herm,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul]
    have hw : star (msumWeight s' : ℂ) = (msumWeight s' : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hw]
    congr 1
    by_cases hg : gammaS s = gammaS s'
    · rw [← Bs_congr s s' hg, Bs_mul_conj]
    · rw [Pmat_mul_Pmat_zero ℓ hℓ s s' hg, Matrix.kronecker_zero, Matrix.kronecker_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have e : ∀ s' : Fin ℓ → Cube n, ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) •
      ((1 : Matrix (UT n) (UT n) ℂ) ⊗ₖ (Pmat s * Pmat s')) =
      (msumWeight s' : ℂ) • ((1 : Matrix (UT n) (UT n) ℂ) ⊗ₖ Pmat s') := by
    intro s'
    rw [sum_smul_one_kron]
    have : ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) • (Pmat s * Pmat s') =
        (msumWeight s' : ℂ) • Pmat s' := by
      have h1 : ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) • (Pmat s * Pmat s') =
          (msumWeight s' : ℂ) • ((∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) • Pmat s) * Pmat s') := by
        rw [Finset.sum_mul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.smul_mul, smul_smul, mul_comm]
      rw [h1, sum_w_Pmat, Matrix.one_mul]
    rw [this, Matrix.kronecker_smul]
  simp_rw [e]
  rw [sum_smul_one_kron, sum_w_Pmat, Matrix.one_kronecker_one]

lemma conj_V1_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (V1 (n := n) (ℓ := ℓ))ᴴ * V1 (n := n) (ℓ := ℓ) = 1 :=
  mul_eq_one_comm.mp (V1_mul_conj ℓ hℓ)


/-! ### Collapsing the purified run -/

section Run

variable {W : Type} [Fintype W] [DecidableEq W]

lemma V1full_eq (ℓ : ℕ) : V1full (n := n) (ℓ := ℓ) (W := W) =
    (1 : Matrix (Reg n W) (Reg n W) ℂ) ⊗ₖ V1 (n := n) (ℓ := ℓ) := rfl

lemma liftA_eq (ℓ : ℕ) (M : Matrix (Reg n W) (Reg n W) ℂ) :
    liftA (n := n) (ℓ := ℓ) M = M ⊗ₖ (1 : Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ) := rfl

lemma V1full_mul_conj (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    V1full (n := n) (ℓ := ℓ) (W := W) * (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ = 1 := by
  rw [V1full_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, V1_mul_conj ℓ hℓ, Matrix.one_kronecker_one]

lemma conj_V1full_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ * V1full (n := n) (ℓ := ℓ) (W := W) = 1 :=
  mul_eq_one_comm.mp (V1full_mul_conj ℓ hℓ)

lemma liftA_comm_V1fullH (ℓ : ℕ) (M : Matrix (Reg n W) (Reg n W) ℂ) :
    liftA (n := n) (ℓ := ℓ) M * (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ =
      (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ * liftA (n := n) (ℓ := ℓ) M := by
  rw [liftA_eq, V1full_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

lemma liftA_comm_V1full (ℓ : ℕ) (M : Matrix (Reg n W) (Reg n W) ℂ) :
    liftA (n := n) (ℓ := ℓ) M * V1full (n := n) (ℓ := ℓ) (W := W) =
      V1full (n := n) (ℓ := ℓ) (W := W) * liftA (n := n) (ℓ := ℓ) M := by
  rw [liftA_eq, V1full_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The run with oracle `𝒱₂`, started from `𝒱₁ |0, init⟩`. -/
noncomputable def Phi (ℓ : ℕ) [Inhabited W] (A : QAlg n W) : ℕ → (Full n ℓ W → ℂ)
  | 0 => liftA (A.V 0) *ᵥ (V1full *ᵥ initFull)
  | k + 1 =>
    if h : k < A.T then liftA (A.V ⟨k + 1, by omega⟩) *ᵥ (V2 *ᵥ Phi ℓ A k)
    else Phi ℓ A k

lemma extBefore_eq [Inhabited W] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (A : QAlg n W) (k : ℕ) :
    extBefore A ((V1full)ᴴ * V2 * V1full) (initFull (n := n) (ℓ := ℓ)) k =
      (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ *ᵥ Phi ℓ A k := by
  induction k with
  | zero =>
    show liftA (A.V 0) *ᵥ initFull = _
    simp only [Phi]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftA_comm_V1fullH, Matrix.mul_assoc,
      conj_V1full_mul ℓ hℓ, Matrix.mul_one]
  | succ k ih =>
    show (if h : k < A.T then liftA (A.V ⟨k + 1, by omega⟩) *ᵥ
        (((V1full)ᴴ * V2 * V1full) *ᵥ extBefore A ((V1full)ᴴ * V2 * V1full) initFull k)
      else extBefore A ((V1full)ᴴ * V2 * V1full) initFull k) = _
    simp only [Phi]
    split_ifs with h
    · rw [ih, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      congr 1
      calc liftA (A.V ⟨k + 1, by omega⟩) * ((V1full)ᴴ * V2 * V1full) * (V1full)ᴴ
          = liftA (A.V ⟨k + 1, by omega⟩) * (V1full)ᴴ * V2 * (V1full * (V1full)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = liftA (A.V ⟨k + 1, by omega⟩) * (V1full)ᴴ * V2 := by
            rw [V1full_mul_conj ℓ hℓ, Matrix.mul_one]
        _ = (V1full)ᴴ * liftA (A.V ⟨k + 1, by omega⟩) * V2 := by
            rw [liftA_comm_V1fullH]
    · exact ih

lemma one_kron_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (M : Matrix β β ℂ) (Φ : α × β → ℂ) (a : α) (e : β) :
    (((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ Φ) (a, e) = (M *ᵥ (fun e' => Φ (a, e'))) e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma rhoA_conj [Inhabited W] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (Φ : Full n ℓ W → ℂ) :
    rhoA ((V1full (n := n) (ℓ := ℓ) (W := W))ᴴ *ᵥ Φ) = rhoA Φ := by
  ext a a'
  unfold rhoA
  rw [V1full_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [one_kron_mulVec]
  set f := fun e' => Φ (a, e') with hf
  set g := fun e' => Φ (a', e') with hg
  have key : ∑ e, ((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ f) e * star (((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ g) e) =
      ∑ e, f e * star (g e) := by
    have h1 : ∑ e, ((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ f) e * star (((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ g) e) =
        star (((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ g)) ⬝ᵥ ((V1 (n := n) (ℓ := ℓ))ᴴ *ᵥ f) := by
      rw [dotProduct]
      apply Finset.sum_congr rfl
      intro e _
      rw [Pi.star_apply, mul_comm]
    rw [h1, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, V1_mul_conj ℓ hℓ, Matrix.one_mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro e _
    rw [Pi.star_apply, mul_comm]
  exact key


/-- The all-`⊥` state of the `U` register. -/
def u0 (n : ℕ) : UT n := fun _ => false

/-- `|⊥…⊥⟩|init⟩` on `U ⊗ S`. -/
noncomputable def chi0 (ℓ : ℕ) : UT n × Fock n ℓ → ℂ :=
  fun e => if e.1 = u0 n then initS n ℓ e.2 else 0

/-- `𝒱₁ |⊥…⊥⟩|init⟩`. -/
noncomputable def chi (ℓ : ℕ) : UT n × Fock n ℓ → ℂ := V1 (n := n) (ℓ := ℓ) *ᵥ chi0 ℓ

lemma kron_one_mulVec {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α α ℂ) (Φ : α × β → ℂ) (a : α) (e : β) :
    ((M ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ Φ) (a, e) = (M *ᵥ (fun a' => Φ (a', e))) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ e) h

lemma initFull_apply [Inhabited W] (ℓ : ℕ) (a : Reg n W) (e : UT n × Fock n ℓ) :
    initFull (n := n) (ℓ := ℓ) (a, e) =
      (if a = (false, zeroC n, default) then 1 else 0) * chi0 ℓ e := by
  unfold initFull chi0 u0
  by_cases ha : a = (false, zeroC n, default)
  · simp [ha]
  · simp [ha]

lemma V1full_initFull [Inhabited W] (ℓ : ℕ) (a : Reg n W) (e : UT n × Fock n ℓ) :
    (V1full (n := n) (ℓ := ℓ) (W := W) *ᵥ initFull) (a, e) =
      (if a = (false, zeroC n, default) then 1 else 0) * chi ℓ e := by
  rw [V1full_eq, one_kron_mulVec]
  simp_rw [initFull_apply]
  unfold chi
  rw [show (fun e' => (if a = (false, zeroC n, default) then (1 : ℂ) else 0) * chi0 ℓ e') =
      (if a = (false, zeroC n, default) then (1 : ℂ) else 0) • chi0 ℓ from rfl,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

lemma V2_mulVec (ℓ : ℕ) (Φ : Full n ℓ W → ℂ) (p : Full n ℓ W) :
    (V2 (n := n) (ℓ := ℓ) (W := W) *ᵥ Φ) p = (if p.1.1 && p.2.1 p.1.2.1 then -1 else 1) * Φ p := by
  unfold V2
  rw [Matrix.mulVec_diagonal]

lemma Phi_apply [Inhabited W] (ℓ : ℕ) (A : QAlg n W) (hA : ∀ k, A.toU k = true) (k : ℕ)
    (a : Reg n W) (u : UT n) (σ : Fock n ℓ) :
    Phi ℓ A k (a, (u, σ)) = stateBefore A (fun _ => false) u initZero k a * chi ℓ (u, σ) := by
  induction k generalizing a with
  | zero =>
    simp only [Phi, stateBefore]
    rw [liftA_eq, kron_one_mulVec]
    simp_rw [V1full_initFull]
    simp only [Matrix.mulVec, dotProduct, initZero]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = (false, zeroC n, default)
    · simp [hr]
    · simp [hr]
  | succ k ih =>
    simp only [Phi, stateBefore, hA, if_true]
    split_ifs with h
    · rw [liftA_eq, kron_one_mulVec]
      have hf : (fun a' => (V2 (n := n) (ℓ := ℓ) (W := W) *ᵥ Phi ℓ A k) (a', (u, σ))) =
          chi ℓ (u, σ) • (phaseOracle u *ᵥ stateBefore A (fun _ => false) u initZero k) := by
        funext a'
        rw [V2_mulVec]
        simp only
        rw [ih a']
        unfold phaseOracle
        rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
        ring
      rw [hf, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · exact ih a

end Run

/-! ### The overlap `⟨tt_s | init⟩` -/

/-- `ĉ = 2^{-n/2}`. -/
noncomputable def cc (n : ℕ) : ℂ := ((Real.sqrt (2 ^ n))⁻¹ : ℂ)

lemma aP_eq {k k' : ℕ} (x : Cube n) :
    aP (k := k) (k' := k') x = cc n • ∑ y, sgnC x y • aM (k := k) (k' := k') y := rfl

lemma sgnC_zero_right (x : Cube n) : sgnC x (zeroC n) = 1 := by
  unfold sgnC dotC zeroC
  simp

lemma aP_adagM (m : ℕ) (x w : Cube n) :
    aP (k := m) (k' := m + 1) x * adagM (k := m) (k' := m + 1) w =
      adagM (k := m - 1) (k' := m) w * aP (k := m - 1) (k' := m) x +
        (cc n * sgnC x w) • (1 : Matrix (Fock n m) (Fock n m) ℂ) := by
  rw [aP_eq, aP_eq, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, ccr1]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [smul_add, Matrix.mul_smul, Matrix.mul_sum]
  have e1 : ∑ y, sgnC x y • (adagM (k := m - 1) (k' := m) w * aM (k := m - 1) (k' := m) y) =
      ∑ y, adagM (k := m - 1) (k' := m) w * sgnC x y • aM (k := m - 1) (k' := m) y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.mul_smul]
  have e2 : ∑ y, sgnC x y • (if y = w then (1 : Matrix (Fock n m) (Fock n m) ℂ) else 0) =
      sgnC x w • (1 : Matrix (Fock n m) (Fock n m) ℂ) := by
    rw [Finset.sum_eq_single w]
    · simp only [if_true]
    · intro y _ hy
      rw [if_neg hy, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ w) h
  rw [e1, e2, smul_smul]

lemma aM_zero_sector (y : Cube n) : aM (k := 0) (k' := 0) y = 0 := by
  ext u v
  rw [aM_apply, Matrix.zero_apply]
  rw [if_neg]
  intro hr
  have h1 := hr y
  have h2 := occ_le v y
  simp only [if_true] at h1
  have h3 := occ_le u y
  omega

lemma aP_createMom (x : Cube n) (m : ℕ) :
    aP (k := m) (k' := m + 1) x *ᵥ createMom (m + 1) (fun _ => zeroC n) =
      (((m + 1 : ℕ) : ℂ) * cc n) • createMom m (fun _ => zeroC n) := by
  induction m with
  | zero =>
    show aP (k := 0) (k' := 1) x *ᵥ (adagM (k := 0) (k' := 1) (zeroC n) *ᵥ createMom 0 _) = _
    rw [Matrix.mulVec_mulVec, aP_adagM, sgnC_zero_right, mul_one, Matrix.add_mulVec]
    have h0 : aP (k := 0 - 1) (k' := 0) x = (0 : Matrix (Fock n 0) (Fock n 0) ℂ) := by
      rw [aP_eq]
      show cc n • ∑ y, sgnC x y • aM (k := 0) (k' := 0) y = 0
      simp [aM_zero_sector]
    rw [h0, Matrix.mul_zero, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  | succ m ih =>
    show aP (k := m + 1) (k' := m + 2) x *ᵥ
      (adagM (k := m + 1) (k' := m + 2) (zeroC n) *ᵥ createMom (m + 1) (fun _ => zeroC n)) = _
    rw [Matrix.mulVec_mulVec, aP_adagM, sgnC_zero_right, mul_one, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec]
    show adagM (k := m) (k' := m + 1) (zeroC n) *ᵥ
        (aP (k := m) (k' := m + 1) x *ᵥ createMom (m + 1) (fun _ => zeroC n)) + _ = _
    rw [ih, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
    show (((m + 1 : ℕ) : ℂ) * cc n) • createMom (m + 1) (fun _ => zeroC n) +
      cc n • createMom (m + 1) (fun _ => zeroC n) = _
    rw [← add_smul]
    congr 1
    push_cast
    ring

lemma card_fock_zero : Fintype.card (Fock n 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => 0, by simp⟩, ?_⟩
  intro y
  apply fock_ext
  intro x
  have := occ_le y x
  show occ y x = 0
  omega

lemma overlap_createPos (m : ℕ) (s : Fin m → Cube n) :
    star (createPos m s) ⬝ᵥ createMom m (fun _ => zeroC n) = ((m.factorial : ℕ) : ℂ) * cc n ^ m := by
  induction m with
  | zero =>
    show star (vac n) ⬝ᵥ vac n = _
    simp only [dotProduct, vac, Pi.star_apply, star_one, one_mul, Finset.sum_const,
      Finset.card_univ, card_fock_zero]
    simp
  | succ m ih =>
    show star (adagP (k := m) (k' := m + 1) (s 0) *ᵥ createPos m (fun i => s i.succ)) ⬝ᵥ _ = _
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, adagP_conj]
    rw [show ((Real.sqrt (2 ^ n))⁻¹ : ℂ) • ∑ y, sgnC (s 0) y • aM (k := m) (k' := m + 1) y =
      aP (k := m) (k' := m + 1) (s 0) from rfl, aP_createMom, dotProduct_smul, ih, smul_eq_mul,
      Nat.factorial_succ]
    push_cast
    ring


/-! ### The weights -/

/-- The operator on `S` producing the `u`-component of `𝒱₁ |⊥…⊥⟩|init⟩`. -/
noncomputable def Mu (ℓ : ℕ) (u : UT n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * Bs s u (u0 n)) • Pmat s

lemma chi_apply (ℓ : ℕ) (u : UT n) (σ : Fock n ℓ) :
    chi ℓ (u, σ) = (Mu ℓ u *ᵥ initS n ℓ) σ := by
  unfold chi Mu
  rw [V1_eq, Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, chi0]
  rw [Finset.sum_eq_single (u0 n)]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ' _
    ring
  · intro u' _ hu'
    simp [hu']
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Bs_real {ℓ : ℕ} (s : Fin ℓ → Cube n) (u u' : UT n) : star (Bs s u u') = Bs s u u' := by
  unfold Bs
  rw [star_prod]
  simp_rw [v1Block_star]

lemma Mu_herm (ℓ : ℕ) (u : UT n) : (Mu (n := n) ℓ u)ᴴ = Mu ℓ u := by
  unfold Mu
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.conjTranspose_smul, Pmat_herm, star_mul', Bs_real, Complex.star_def,
    Complex.conj_ofReal]

lemma Mu_sq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (u : UT n) :
    Mu (n := n) ℓ u * Mu ℓ u =
      ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * Bs s u (u0 n) ^ 2) • Pmat s := by
  unfold Mu
  rw [Finset.sum_mul_sum]
  have hterm : ∀ s s' : Fin ℓ → Cube n,
      (((msumWeight s : ℂ) * Bs s u (u0 n)) • Pmat s) * (((msumWeight s' : ℂ) * Bs s' u (u0 n)) • Pmat s') =
      (((msumWeight s : ℂ) * Bs s u (u0 n) ^ 2) * (msumWeight s' : ℂ)) • (Pmat s * Pmat s') := by
    intro s s'
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    by_cases hg : gammaS s = gammaS s'
    · rw [← Bs_congr s s' hg]
      congr 1
      ring
    · rw [Pmat_mul_Pmat_zero ℓ hℓ s s' hg, smul_zero, smul_zero]
  simp_rw [hterm]
  apply Finset.sum_congr rfl
  intro s _
  have : ∑ s' : Fin ℓ → Cube n, (((msumWeight s : ℂ) * Bs s u (u0 n) ^ 2) * (msumWeight s' : ℂ)) •
      (Pmat s * Pmat s') = ((msumWeight s : ℂ) * Bs s u (u0 n) ^ 2) •
        (Pmat s * ∑ s' : Fin ℓ → Cube n, (msumWeight s' : ℂ) • Pmat s') := by
    rw [Matrix.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s' _
    rw [Matrix.mul_smul, smul_smul]
  rw [this, sum_w_Pmat, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
lemma Nc_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (u : UT n) :
    ∑ σ, chi ℓ (u, σ) * star (chi ℓ (u, σ)) =
      ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * Bs s u (u0 n) ^ 2) *
        ((star (ttVec s) ⬝ᵥ initS n ℓ) * star (star (ttVec s) ⬝ᵥ initS n ℓ)) := by
  simp_rw [chi_apply]
  set v := Mu (n := n) ℓ u *ᵥ initS n ℓ with hv
  have h1 : ∑ σ, v σ * star (v σ) = star (initS n ℓ) ⬝ᵥ ((Mu ℓ u * Mu ℓ u) *ᵥ initS n ℓ) := by
    have : ∑ σ, v σ * star (v σ) = star v ⬝ᵥ v := by
      rw [dotProduct]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Pi.star_apply, mul_comm]
    rw [this, hv, Matrix.star_mulVec, Mu_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [h1, Mu_sq ℓ hℓ u, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  unfold Pmat
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, mul_comm]
  congr 1
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The set `U` encoded by `u`: `y ∈ U` iff `u_y = ⊥`. -/
def Uset (u : UT n) : Finset (Cube n) := Finset.univ.filter fun y => u y = false

lemma Bs_sq {ℓ : ℕ} (s : Fin ℓ → Cube n) (u : UT n) :
    Bs s u (u0 n) ^ 2 = ((uWeight kappa s (Uset u) : ℝ) : ℂ) := by
  unfold Bs uWeight u0
  rw [← Finset.prod_pow]
  push_cast
  apply Finset.prod_congr rfl
  intro y _
  obtain ⟨hq0, hq1⟩ := q_bounds s y
  unfold v1Block pIn
  simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hu : u y
  · simp only [if_true]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    all_goals (try push_cast)
    all_goals (try ring)
  · simp only [Bool.true_eq_false, if_false]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq0]
    all_goals (try push_cast)
    all_goals (try ring)

lemma overlap_tt_init {ℓ : ℕ} (s : Fin ℓ → Cube n) :
    star (ttVec s) ⬝ᵥ initS n ℓ =
      (((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ * (Real.sqrt (ℓ.factorial : ℝ))⁻¹ *
        (ℓ.factorial : ℝ) * ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ : ℝ) : ℂ) := by
  unfold ttVec initS
  rw [star_smul, smul_dotProduct, dotProduct_smul, overlap_createPos]
  simp only [smul_eq_mul, cc]
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  push_cast
  ring

lemma weight_overlap {ℓ : ℕ} (s : Fin ℓ → Cube n) :
    (msumWeight s : ℂ) * ((star (ttVec s) ⬝ᵥ initS n ℓ) * star (star (ttVec s) ⬝ᵥ initS n ℓ)) =
      ((1 / (2 : ℝ) ^ (n * ℓ) : ℝ) : ℂ) := by
  rw [overlap_tt_init, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  have hP : 0 < ∏ x, ((cnt s x).factorial : ℝ) :=
    Finset.prod_pos (fun x _ => by exact_mod_cast Nat.factorial_pos _)
  have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set P := ∏ x, ((cnt s x).factorial : ℝ) with hPdef
  set F := (ℓ.factorial : ℝ) with hFdef
  have e1 : (Real.sqrt P)⁻¹ * (Real.sqrt P)⁻¹ = P⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hP.le]
  have e2 : (Real.sqrt F)⁻¹ * (Real.sqrt F)⁻¹ = F⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hF.le]
  have e3 : ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ * ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ = 1 / (2 : ℝ) ^ (n * ℓ) := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt h2.le, pow_mul, inv_pow, one_div]
  unfold msumWeight
  rw [← hPdef, ← hFdef]
  calc P / F * ((Real.sqrt P)⁻¹ * (Real.sqrt F)⁻¹ * F * ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ *
        ((Real.sqrt P)⁻¹ * (Real.sqrt F)⁻¹ * F * ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ))
      = P / F * (((Real.sqrt P)⁻¹ * (Real.sqrt P)⁻¹) * ((Real.sqrt F)⁻¹ * (Real.sqrt F)⁻¹) * F * F *
          (((Real.sqrt (2 ^ n))⁻¹) ^ ℓ * ((Real.sqrt (2 ^ n))⁻¹) ^ ℓ)) := by ring
    _ = 1 / (2 : ℝ) ^ (n * ℓ) := by
        rw [e1, e2, e3]
        field_simp

lemma Nc_final (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (u : UT n) :
    ∑ σ, chi ℓ (u, σ) * star (chi ℓ (u, σ)) =
      ∑ s : Fin ℓ → Cube n, ((strongWeight kappa s (Uset u) : ℝ) : ℂ) := by
  rw [Nc_eq ℓ hℓ u]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (msumWeight s : ℂ), mul_assoc, weight_overlap, Bs_sq]
  unfold strongWeight
  push_cast
  ring


section Final

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

lemma rhoA_Phi (ℓ : ℕ) (A : QAlg n W) (hA : ∀ k, A.toU k = true) (k : ℕ) :
    rhoA (Phi ℓ A k) = ∑ u : UT n, (∑ σ, chi ℓ (u, σ) * star (chi ℓ (u, σ))) •
      vecMulVec (stateBefore A (fun _ => false) u initZero k)
        (star (stateBefore A (fun _ => false) u initZero k)) := by
  ext a a'
  unfold rhoA
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Phi_apply ℓ A hA k a u σ, Phi_apply ℓ A hA k a' u σ, star_mul']
  ring

/-- The encoding `u ↦ U` is a bijection. -/
def UsetEquiv (n : ℕ) : UT n ≃ Finset (Cube n) where
  toFun := Uset
  invFun := fun U y => decide (y ∉ U)
  left_inv := by
    intro u
    funext y
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u y <;> simp
  right_inv := by
    intro U
    ext y
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : y ∈ U <;> simp [h]

theorem main (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (A : QAlg n W) (hA : ∀ k, A.toU k = true) :
    purifiedOutput (ℓ := ℓ) A ((V1full)ᴴ * V2 * V1full) =
      strongAvgOutput ℓ A (fun U y => decide (y ∉ U)) := by
  unfold purifiedOutput
  rw [extBefore_eq ℓ hℓ A A.T, rhoA_conj ℓ hℓ, rhoA_Phi ℓ A hA]
  simp_rw [Nc_final ℓ hℓ]
  unfold strongAvgOutput
  rw [Finset.sum_comm]
  rw [← (UsetEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_smul]
  have hf : (fun (U : Finset (Cube n)) (y : Cube n) => decide (y ∉ U)) ((UsetEquiv n) u) = u := by
    funext y
    show decide (y ∉ Uset u) = u y
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u y <;> simp
  rw [hf]
  rfl

end Final


/-! ### Corollary 11.3: the Kraus oracle -/

lemma v1Block_symm {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (a c : Bool) :
    v1Block s y a c = v1Block s y c a := by
  unfold v1Block
  cases a <;> cases c <;> rfl

lemma col_orth {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (a a' : Bool) :
    ∑ c : Bool, v1Block s y c a * v1Block s y c a' = if a = a' then 1 else 0 := by
  simp_rw [v1Block_symm s y _ a, v1Block_symm s y _ a']
  exact v1Block_orth s y a a'

lemma zcol {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (a a' : Bool) :
    ∑ c : Bool, v1Block s y c a * v1Block s y c a' * (if c then -1 else 1) =
      (e0 (gammaS s y) : ℂ) * (if a = a' then (if a then -1 else 1) else 0) +
        (e1 (gammaS s y) : ℂ) * (if a = a' then 0 else 1) := by
  obtain ⟨hq0, hq1⟩ := q_bounds s y
  set q := (1 / 2 : ℝ) * Real.exp (-kappa * gammaS s y) with hq
  have h1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) = 1 - q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  have h2 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  have he0 : (e0 (gammaS s y) : ℂ) = 1 - 2 * q := by
    unfold e0
    rw [hq]
    push_cast
    ring
  have he1 : (e1 (gammaS s y) : ℂ) = 2 * (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ)) := by
    unfold e1
    have : Real.exp (-kappa * gammaS s y) * (2 - Real.exp (-kappa * gammaS s y)) =
        (2 * Real.sqrt q * Real.sqrt (1 - q)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt (by linarith), hq]
      ring
    rw [this, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  rw [Fintype.sum_bool, he0, he1]
  unfold v1Block
  simp only [← hq]
  cases a <;> cases a' <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination h1 - h2
  · ring
  · ring
  · linear_combination h2 - h1

lemma Bs_Z_Bs {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) :
    (Bs s)ᴴ * Zt y * Bs s = (e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y := by
  ext u u'
  rw [Matrix.mul_apply]
  set f : Cube n → Bool → ℂ := fun y' c => v1Block s y' c (u y') * v1Block s y' c (u' y') *
    (if y' = y then (if c then -1 else 1) else 1) with hf
  have hterm : ∀ u'' : UT n, ((Bs s)ᴴ * Zt y) u u'' * Bs s u'' u' = ∏ y', f y' (u'' y') := by
    intro u''
    unfold Zt
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Bs_real]
    simp only [hf, Bs]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hz : ∏ y' : Cube n, (if y' = y then (if u'' y' then (-1 : ℂ) else 1) else 1) =
        (if u'' y then -1 else 1) := by
      rw [Finset.prod_ite_eq' Finset.univ y (fun y' => if u'' y' then (-1 : ℂ) else 1)]
      simp
    rw [hz]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have hsum : ∀ y', ∑ c, f y' c = if y' = y then
      ((e0 (gammaS s y) : ℂ) * (if u y = u' y then (if u y then -1 else 1) else 0) +
        (e1 (gammaS s y) : ℂ) * (if u y = u' y then 0 else 1))
      else (if u y' = u' y' then 1 else 0) := by
    intro y'
    simp only [hf]
    by_cases hy' : y' = y
    · subst hy'
      simp only [if_true]
      exact zcol s y' (u y') (u' y')
    · simp only [hy', if_false, mul_one]
      exact col_orth s y' (u y') (u' y')
  simp_rw [hsum]
  rw [Fintype.prod_eq_mul_prod_compl y]
  simp only [if_true]
  have hrest : ∏ y' ∈ ({y} : Finset (Cube n))ᶜ, (if y' = y then
      ((e0 (gammaS s y) : ℂ) * (if u y = u' y then (if u y then -1 else 1) else 0) +
        (e1 (gammaS s y) : ℂ) * (if u y = u' y then 0 else 1))
      else (if u y' = u' y' then (1 : ℂ) else 0)) =
      if (∀ y', y' ≠ y → u y' = u' y') then 1 else 0 := by
    have e : ∀ y' ∈ ({y} : Finset (Cube n))ᶜ, (if y' = y then
        ((e0 (gammaS s y) : ℂ) * (if u y = u' y then (if u y then -1 else 1) else 0) +
          (e1 (gammaS s y) : ℂ) * (if u y = u' y then 0 else 1))
        else (if u y' = u' y' then (1 : ℂ) else 0)) = (if u y' = u' y' then (1 : ℂ) else 0) := by
      intro y' hy'
      rw [Finset.mem_compl, Finset.mem_singleton] at hy'
      rw [if_neg hy']
    rw [Finset.prod_congr rfl e, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h y' hy'
      exact h y' (by rw [Finset.mem_compl, Finset.mem_singleton]; exact hy')
    · intro h y' hy'
      rw [Finset.mem_compl, Finset.mem_singleton] at hy'
      exact h y' hy'
  rw [hrest]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Zt, Matrix.diagonal_apply, Xt]
  by_cases H : ∀ y', y' ≠ y → u y' = u' y'
  · rw [if_pos H, mul_one]
    have h1 : (u = u') ↔ u y = u' y := by
      constructor
      · rintro rfl; rfl
      · intro h
        funext y'
        by_cases hy' : y' = y
        · rw [hy']; exact h
        · exact H y' hy'
    have h2 : (u = Function.update u' y (!(u' y))) ↔ ¬(u y = u' y) := by
      constructor
      · rintro rfl
        simp
      · intro h
        funext y'
        by_cases hy' : y' = y
        · subst hy'
          simp only [Function.update_self]
          cases hu : u y' <;> cases hu' : u' y' <;> simp_all
        · rw [Function.update_of_ne hy']
          exact H y' hy'
    by_cases hyy : u y = u' y
    · rw [if_pos hyy, if_pos hyy, if_pos (h1.mpr hyy), if_neg (fun h => (h2.mp h) hyy)]
      all_goals (try ring)
    · rw [if_neg hyy, if_neg hyy, if_neg (fun h => hyy (h1.mp h)), if_pos (h2.mpr hyy)]
      all_goals (try ring)
  · rw [if_neg H, mul_zero]
    have h1 : ¬(u = u') := by
      rintro rfl
      exact H (fun _ _ => rfl)
    have h2 : ¬(u = Function.update u' y (!(u' y))) := by
      intro h
      apply H
      intro y' hy'
      rw [h, Function.update_of_ne hy']
    rw [if_neg h1, if_neg h2]
    ring


lemma kron_sum_right {α β : Type} [Fintype α] [Fintype β] {ι : Type} (S : Finset ι)
    (A : Matrix α α ℂ) (M : ι → Matrix β β ℂ) :
    ∑ i ∈ S, A ⊗ₖ M i = A ⊗ₖ (∑ i ∈ S, M i) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma V1_Z_V1 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) :
    (V1 (n := n) (ℓ := ℓ))ᴴ * (Zt y ⊗ₖ (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ)) * V1 (n := n) (ℓ := ℓ) =
      Zt y ⊗ₖ E0 (ℓ := ℓ) y + Xt y ⊗ₖ E1 (ℓ := ℓ) y := by
  rw [V1_eq, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  have hterm : ∀ s s' : Fin ℓ → Cube n,
      ((msumWeight s : ℂ) • (Bs s ⊗ₖ Pmat s))ᴴ * (Zt y ⊗ₖ (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ)) *
        ((msumWeight s' : ℂ) • (Bs s' ⊗ₖ Pmat s')) =
      ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) •
        (((e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y) ⊗ₖ (Pmat s * Pmat s')) := by
    intro s s'
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Pmat_herm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul]
    have hw : star (msumWeight s : ℂ) = (msumWeight s : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hw, mul_comm (msumWeight s' : ℂ)]
    congr 1
    by_cases hg : gammaS s = gammaS s'
    · rw [← Bs_congr s s' hg, Bs_Z_Bs]
    · rw [Pmat_mul_Pmat_zero ℓ hℓ s s' hg, Matrix.kronecker_zero, Matrix.kronecker_zero]
  simp_rw [hterm]
  have hinner : ∀ s : Fin ℓ → Cube n, ∑ s' : Fin ℓ → Cube n, ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) •
      (((e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y) ⊗ₖ (Pmat s * Pmat s')) =
      (msumWeight s : ℂ) • (((e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y) ⊗ₖ Pmat s) := by
    intro s
    have : ∀ s' : Fin ℓ → Cube n, ((msumWeight s : ℂ) * (msumWeight s' : ℂ)) •
        (((e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y) ⊗ₖ (Pmat s * Pmat s')) =
        (msumWeight s : ℂ) • (((e0 (gammaS s y) : ℂ) • Zt y + (e1 (gammaS s y) : ℂ) • Xt y) ⊗ₖ
          (Pmat s * ((msumWeight s' : ℂ) • Pmat s'))) := by
      intro s'
      rw [Matrix.mul_smul, Matrix.kronecker_smul, smul_smul]
    simp_rw [this]
    rw [← Finset.smul_sum, kron_sum_right, ← Matrix.mul_sum, sum_w_Pmat, Matrix.mul_one]
  simp_rw [hinner]
  simp_rw [Matrix.add_kronecker, Matrix.smul_kronecker, smul_add, smul_smul]
  rw [Finset.sum_add_distrib]
  unfold E0 E1 diagPos
  rw [← kron_sum_right, ← kron_sum_right]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.kronecker_smul]
    rfl
  · apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.kronecker_smul]
    rfl


section Kraus

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The `U ⊗ S` part of `𝒱₂` for a fixed `A`-basis state. -/
noncomputable def Dmat (ℓ : ℕ) (a : Reg n W) : Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ :=
  Matrix.diagonal fun e => if a.1 && e.1 a.2.1 then -1 else 1

lemma Dmat_eq (ℓ : ℕ) (a : Reg n W) :
    Dmat ℓ a = if a.1 then Zt a.2.1 ⊗ₖ (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) else 1 := by
  unfold Dmat
  cases ha : a.1
  · simp only [Bool.false_and, Bool.false_eq_true, if_false, ↓reduceIte]
    exact Matrix.diagonal_one
  · simp only [Bool.true_and, if_true]
    ext ⟨u, σ⟩ ⟨u', σ'⟩
    rw [Matrix.kroneckerMap_apply]
    unfold Zt
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hu : u = u'
    · subst hu
      by_cases hs : σ = σ'
      · subst hs; simp
      · simp [hs]
    · simp [hu]

lemma oracle_entry (ℓ : ℕ) (a a' : Reg n W) (e e' : UT n × Fock n ℓ) :
    ((V1full (n := n) (ℓ := ℓ) (W := W))ᴴ * V2 (n := n) (ℓ := ℓ) (W := W) *
        V1full (n := n) (ℓ := ℓ) (W := W) : Matrix (Full n ℓ W) (Full n ℓ W) ℂ) (a, e) (a', e') =
      if a = a' then ((V1 (n := n) (ℓ := ℓ))ᴴ * Dmat ℓ a * V1 (n := n) (ℓ := ℓ) :
        Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ) e e' else 0 := by
  rw [V1full_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  unfold V2
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, one_mul]
    by_cases haa : a = a'
    · subst haa
      simp only [if_true, one_mul]
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro e1 _
      unfold Dmat
      rw [Matrix.mul_diagonal]
    · simp only [haa, if_false, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma oracleO_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    oracleO (n := n) (ℓ := ℓ) (W := W) = (V1full (n := n) (ℓ := ℓ) (W := W))ᴴ *
      V2 (n := n) (ℓ := ℓ) (W := W) * V1full (n := n) (ℓ := ℓ) (W := W) := by
  ext ⟨a, e⟩ ⟨a', e'⟩
  rw [oracle_entry]
  unfold oracleO
  simp only
  by_cases haa : a = a'
  · subst haa
    rw [if_pos rfl, if_pos rfl, Dmat_eq]
    cases ha : a.1
    · simp only [Bool.false_eq_true, if_false, ↓reduceIte]
      rw [Matrix.mul_one, conj_V1_mul ℓ hℓ, Matrix.one_apply]
    · simp only [if_true, ↓reduceIte]
      rw [V1_Z_V1 ℓ hℓ]
  · rw [if_neg haa, if_neg haa]

end Kraus

end L112Proof

open L112Proof

/-- **Corollary 11.3** (arXiv:2511.09551v2, p. 53). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W]
    [DecidableEq W] [Inhabited W] (A : QAlg n W) (hA : ∀ k, A.toU k = true) :
    purifiedOutput (ℓ := ℓ) A oracleO = strongAvgOutput ℓ A (fun U y => decide (y ∉ U)) := by
  rw [oracleO_eq ℓ hℓ]
  exact main ℓ hℓ A hA
