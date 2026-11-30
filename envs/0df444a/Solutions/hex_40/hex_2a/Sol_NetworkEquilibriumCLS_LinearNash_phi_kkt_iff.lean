-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.phi_kkt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:24:16.155673+00:00
-- url     : https://prove2.me/submissions/b85318b5-a69e-4563-a7c6-c1ea687e7ca1

import Theorems.hex_05.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_potential_derivatives
import Theorems.hex_98.hex_5c.Thm_NetworkEquilibriumCLS_LinearNash_normalizeQ_kkt

open NetworkEquilibriumCLS.LinearNash Finset

namespace QBKktAux

variable {m n : ℕ}

theorem kindOf_blockOffset (k : (Bool × Fin m) ⊕ Bool) : kindOf m (blockOffset k) = k := by
  rcases k with ⟨b, i⟩ | b
  · cases b
    · simp [kindOf, blockOffset, i.isLt]
    · have := i.isLt
      simp [kindOf, blockOffset]
      intro h; omega
  · cases b <;> simp [kindOf, blockOffset] <;> omega

theorem blockOffset_kindOf (o : ℕ) (ho : o < 2 * m + 2) : blockOffset (kindOf m o) = o := by
  unfold kindOf
  split_ifs with h1 h2 h3 <;> simp [blockOffset] <;> omega

theorem coordOf_coordIndex (c : Coordinate m n) : coordOf (coordIndex c) = c := by
  obtain ⟨q, k⟩ := c
  have hb := blockOffset_lt k
  have hpos : 0 < 2 * m + 2 := by omega
  simp only [coordOf, coordIndex]
  ext
  · simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  · simp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb, kindOf_blockOffset]

theorem coordIndex_coordOf (k : Fin (n * (2 * m + 2))) : coordIndex (coordOf k) = k := by
  have hpos : 0 < 2 * m + 2 := by omega
  ext
  simp only [coordIndex, coordOf]
  rw [blockOffset_kindOf _ (Nat.mod_lt _ hpos)]
  exact Nat.div_add_mod' k.val (2 * m + 2)

def coordEquiv : Coordinate m n ≃ Fin (n * (2 * m + 2)) where
  toFun := coordIndex
  invFun := coordOf
  left_inv := coordOf_coordIndex
  right_inv := coordIndex_coordOf

end QBKktAux

namespace QBKktAux
variable {m n : ℕ}

theorem symmetricWeight_comm (h : BooleanPolynomial n) (q r : Fin n) :
    symmetricWeight h q r = symmetricWeight h r q := by
  unfold symmetricWeight
  by_cases hqr : q = r
  · subst hqr; simp
  · rw [if_neg hqr, if_neg (Ne.symm hqr)]
    rcases lt_or_gt_of_ne hqr with hl | hl
    · rw [if_pos hl, if_neg (not_lt.2 hl.le)]
    · rw [if_neg (not_lt.2 hl.le), if_pos hl]

theorem pairCoeff_comm (p : Quadratic m) (h : BooleanPolynomial n) (a b : Coordinate m n) :
    pairCoeff p h a b = pairCoeff p h b a := by
  have hs := (normalizeQ p).symmetric
  obtain ⟨q, ka⟩ := a
  obtain ⟨r, kb⟩ := b
  by_cases hqr : q = r
  · subst hqr
    rcases ka with ⟨_ | _, i⟩ | _ | _ <;> rcases kb with ⟨_ | _, j⟩ | _ | _ <;>
      simp only [pairCoeff, ne_eq, not_true_eq_false, if_false] <;>
      (try split_ifs) <;> (try subst_vars) <;> (try rfl) <;> (try (rename_i hne; rw [hs])) <;>
      (try (exfalso; exact hne (Eq.symm ‹_›))) <;> (try (exfalso; exact ‹¬ _› (Eq.symm ‹_›))) <;>
      (try (exfalso; exact hne rfl))
  · unfold pairCoeff
    simp only [ne_eq, hqr, not_false_eq_true, if_true, Ne.symm hqr, symmetricWeight_comm h q r]
    ring

theorem grad_reindex (p : Quadratic m) (h : BooleanPolynomial n) (z : Fin (n * (2 * m + 2)) → ℝ)
    (a : Coordinate m n) :
    sourceGradient (phiQuadratic p h) z (coordIndex a) =
      ∑ b, (if a = b then 0 else (pairCoeff p h a b : ℝ)) * z (coordIndex b) +
        (linCoeff p h a : ℝ) := by
  unfold sourceGradient
  congr 1
  · rw [← (coordEquiv (m := m) (n := n)).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [coordEquiv, Equiv.coe_fn_mk, phiQuadratic, coordOf_coordIndex]
    by_cases hab : a = b
    · subst hab; simp
    · have : coordIndex a ≠ coordIndex b := fun e => hab (by
        have := congrArg coordOf e; rwa [coordOf_coordIndex, coordOf_coordIndex] at this)
      rw [if_neg this, if_neg hab, pairCoeff_comm p h b a]
      push_cast; ring
  · simp [phiQuadratic, coordOf_coordIndex]

end QBKktAux

namespace QBKktAux
variable {m n : ℕ}

theorem block_sum (g : (Bool × Fin m) ⊕ Bool → ℝ) :
    ∑ k, g k = ∑ j, g (.inl (false, j)) + ∑ j, g (.inl (true, j)) + g (.inr false) + g (.inr true) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  ring

theorem sum_ite_split (i : Fin m) (A B : Fin m → ℝ) :
    ∑ j, (if i = j then A j else B j) = ∑ j, B j + (A i - B i) := by
  have : ∀ j, (if i = j then A j else B j) = B j + (if i = j then A j - B j else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem tau_cast (h : BooleanPolynomial n) : ((tauQ m h : ℚ) : ℝ) = tau m h := by
  unfold tauQ tau; push_cast; ring

theorem shift_sum (h : BooleanPolynomial n) (v : Coordinate m n → ℝ) (r : Fin n) :
    ∑ k, (shiftCoeff m h k : ℝ) * v (r, k) = shiftedB h v r := by
  rw [block_sum]
  simp only [shiftCoeff, tau_cast, shiftedB, controlAverage, controlS, controlT, sIndex, tIndex,
    differenceD, copyX, copyY, xIndex, yIndex, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The cross-block part of the gradient. -/
theorem cross_sum (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (q : Fin n) (ka : (Bool × Fin m) ⊕ Bool) :
    ∑ r ∈ Finset.univ.erase q, ∑ k, (if (q, ka) = (r, k) then 0 else (pairCoeff p h (q, ka) (r, k) : ℝ)) * v (r, k) =
      (shiftCoeff m h ka : ℝ) * (booleanGradient h (shiftedB h v) q - h.beta q) := by
  unfold booleanGradient
  rw [add_sub_cancel_left, Finset.mul_sum]
  rw [show Finset.univ.filter (· ≠ q) = Finset.univ.erase q by ext; simp]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrq : r ≠ q := Finset.ne_of_mem_erase hr
  rw [← shift_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hne : (q, ka) ≠ (r, k) := fun e => hrq (congrArg Prod.fst e).symm
  rw [if_neg hne]
  simp only [pairCoeff, ne_eq, Ne.symm hrq, not_false_eq_true, if_true, symmetricWeight,
    if_false]
  split_ifs <;> push_cast <;> ring

end QBKktAux

namespace QBKktAux
variable {m n : ℕ}

theorem full_sum (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (a : Coordinate m n) :
    ∑ b, (if a = b then 0 else (pairCoeff p h a b : ℝ)) * v b =
      ∑ k, (if a.2 = k then 0 else (pairCoeff p h a (a.1, k) : ℝ)) * v (a.1, k) +
      (shiftCoeff m h a.2 : ℝ) * (booleanGradient h (shiftedB h v) a.1 - h.beta a.1) := by
  obtain ⟨q, ka⟩ := a
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (mem_univ q), cross_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Prod.mk.injEq, true_and]

theorem lin_sum (x Qr : Fin m → ℝ) (i : Fin m) (A a b : ℝ) :
    ∑ j, (if i = j then A else a * Qr j + b) * x j =
      a * ∑ j, Qr j * x j + b * ∑ j, x j + (A - (a * Qr i + b)) * x i := by
  have : ∀ j, (if i = j then A else a * Qr j + b) * x j =
      a * (Qr j * x j) + b * x j + (if i = j then (A - (a * Qr i + b)) * x i else 0) := by
    intro j; split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, ← Finset.mul_sum]
  simp

theorem x_formula (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (q : Fin n) (i : Fin m) :
    ∑ k, (if (Sum.inl (false, i) : (Bool × Fin m) ⊕ Bool) = k then 0
        else (pairCoeff p h (q, .inl (false, i)) (q, k) : ℝ)) * v (q, k) +
      (shiftCoeff m h (.inl (false, i)) : ℝ) * (booleanGradient h (shiftedB h v) q - h.beta q) +
      (linCoeff p h (q, .inl (false, i)) : ℝ) =
    (tau m h)^2 / 4 * (sourceGradient (normalizeQ p) (averageZ v q) i +
          (1 - ((normalizeQ p).Q i i : ℝ)/2) * differenceD v q i) - tau m h * residual h v q := by
  rw [block_sum, ← Finset.sum_add_distrib]
  calc _ = (∑ j, ((tau m h)^2 / 4 * (((normalizeQ p).Q i j : ℝ) * averageZ v q j - differenceD v q j) +
              if i = j then (tau m h)^2 / 4 * (1 - ((normalizeQ p).Q i i : ℝ)/2) * differenceD v q i else 0)
            + tau m h / 8 * v (q, .inr false) + tau m h / 8 * v (q, .inr true)) +
          (-tau m h) * (booleanGradient h (shiftedB h v) q - h.beta q) +
          ((tau m h)^2 / 4 * ((normalizeQ p).c i : ℝ) - tau m h * h.beta q) := by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp [pairCoeff, averageZ, differenceD, copyX, copyY, xIndex, yIndex, tau_cast]
            ring
          · simp [pairCoeff, averageZ, differenceD, copyX, copyY, xIndex, yIndex, tau_cast, hij]
            ring
        · simp [pairCoeff, tau_cast]
        · simp [pairCoeff, tau_cast]
        · simp [shiftCoeff, tau_cast]
        · simp [linCoeff, tau_cast]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [mem_univ, if_true, sourceGradient, NetworkEquilibriumCLS.LinearNash.residual, shiftedB, controlAverage, controlS,
          controlT, sIndex, tIndex]
        ring

theorem y_formula (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (q : Fin n) (i : Fin m) :
    ∑ k, (if (Sum.inl (true, i) : (Bool × Fin m) ⊕ Bool) = k then 0
        else (pairCoeff p h (q, .inl (true, i)) (q, k) : ℝ)) * v (q, k) +
      (shiftCoeff m h (.inl (true, i)) : ℝ) * (booleanGradient h (shiftedB h v) q - h.beta q) +
      (linCoeff p h (q, .inl (true, i)) : ℝ) =
    (tau m h)^2 / 4 * (sourceGradient (normalizeQ p) (averageZ v q) i -
          (1 - ((normalizeQ p).Q i i : ℝ)/2) * differenceD v q i) + tau m h * residual h v q := by
  rw [block_sum, ← Finset.sum_add_distrib]
  calc _ = (∑ j, ((tau m h)^2 / 4 * (((normalizeQ p).Q i j : ℝ) * averageZ v q j + differenceD v q j) +
              if i = j then -((tau m h)^2 / 4 * (1 - ((normalizeQ p).Q i i : ℝ)/2) * differenceD v q i) else 0)
            + -(tau m h) / 8 * v (q, .inr false) + -(tau m h) / 8 * v (q, .inr true)) +
          (tau m h) * (booleanGradient h (shiftedB h v) q - h.beta q) +
          ((tau m h)^2 / 4 * ((normalizeQ p).c i : ℝ) + tau m h * h.beta q) := by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp [pairCoeff, averageZ, differenceD, copyX, copyY, xIndex, yIndex, tau_cast]
            ring
          · simp [pairCoeff, averageZ, differenceD, copyX, copyY, xIndex, yIndex, tau_cast, hij]
            ring
        · simp [pairCoeff, tau_cast]
        · simp [pairCoeff, tau_cast]
        · simp [shiftCoeff, tau_cast]
        · simp [linCoeff, tau_cast]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [mem_univ, if_true, sourceGradient, NetworkEquilibriumCLS.LinearNash.residual, shiftedB,
          controlAverage, controlS, controlT, sIndex, tIndex]
        ring

theorem s_formula (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (q : Fin n) :
    ∑ k, (if (Sum.inr false : (Bool × Fin m) ⊕ Bool) = k then 0
        else (pairCoeff p h (q, .inr false) (q, k) : ℝ)) * v (q, k) +
      (shiftCoeff m h (.inr false) : ℝ) * (booleanGradient h (shiftedB h v) q - h.beta q) +
      (linCoeff p h (q, .inr false) : ℝ) =
    residual h v q / 2 + (controlS v q - controlT v q)/16 := by
  rw [block_sum, ← Finset.sum_add_distrib]
  calc _ = ((∑ j, (tau m h / 8 * differenceD v q j)) + 0 + (-1/8) * v (q, .inr true)) +
          (1/2) * (booleanGradient h (shiftedB h v) q - h.beta q) + ((h.beta q : ℝ) / 2) := by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [pairCoeff, differenceD, copyX, copyY, xIndex, yIndex, tau_cast]
          ring
        · simp
        · simp [pairCoeff]
        · simp [shiftCoeff]
        · simp [linCoeff]
    _ = _ := by
        rw [← Finset.mul_sum]
        simp only [NetworkEquilibriumCLS.LinearNash.residual, shiftedB,
          controlAverage, controlS, controlT, sIndex, tIndex]
        ring

theorem t_formula (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ)
    (q : Fin n) :
    ∑ k, (if (Sum.inr true : (Bool × Fin m) ⊕ Bool) = k then 0
        else (pairCoeff p h (q, .inr true) (q, k) : ℝ)) * v (q, k) +
      (shiftCoeff m h (.inr true) : ℝ) * (booleanGradient h (shiftedB h v) q - h.beta q) +
      (linCoeff p h (q, .inr true) : ℝ) =
    residual h v q / 2 - (controlS v q - controlT v q)/16 := by
  rw [block_sum, ← Finset.sum_add_distrib]
  calc _ = ((∑ j, (tau m h / 8 * differenceD v q j)) + (-1/8) * v (q, .inr false) + 0) +
          (1/2) * (booleanGradient h (shiftedB h v) q - h.beta q) + ((h.beta q : ℝ) / 2) := by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [pairCoeff, differenceD, copyX, copyY, xIndex, yIndex, tau_cast]
          ring
        · simp [pairCoeff]
        · simp
        · simp [shiftCoeff]
        · simp [linCoeff]
    _ = _ := by
        rw [← Finset.mul_sum]
        simp only [NetworkEquilibriumCLS.LinearNash.residual, shiftedB,
          controlAverage, controlS, controlT, sIndex, tIndex]
        ring

theorem grad_eq (hm : 0 < m) (hn : 0 < n) (p : Quadratic m) (h : BooleanPolynomial n)
    (z : Fin (n * (2 * m + 2)) → ℝ) (hz : InCube (fun c : Coordinate m n => z (coordIndex c)))
    (a : Coordinate m n) :
    sourceGradient (phiQuadratic p h) z (coordIndex a) =
      coordinatePartial (potential (normalizeQ p) h) (fun c => z (coordIndex c)) a := by
  set v : Coordinate m n → ℝ := fun c => z (coordIndex c) with hv
  have e : sourceGradient (phiQuadratic p h) z (coordIndex a) =
      ∑ b, (if a = b then 0 else (pairCoeff p h a b : ℝ)) * v b + (linCoeff p h a : ℝ) :=
    grad_reindex p h z a
  rw [e, full_sum]
  obtain ⟨q, ka⟩ := a
  have hd := potential_derivatives m n hm hn (normalizeQ p) h v ((normalizeQ_kkt m p).1) hz q
  simp only [xIndex, yIndex, sIndex, tIndex] at hd
  rcases ka with ⟨b, i⟩ | b
  · cases b
    · rw [(hd i).1]; exact x_formula p h v q i
    · rw [(hd i).2.1]; exact y_formula p h v q i
  · cases b
    · rw [(hd ⟨0, hm⟩).2.2.1]; exact s_formula p h v q
    · rw [(hd ⟨0, hm⟩).2.2.2]; exact t_formula p h v q

end QBKktAux

open QBKktAux in
theorem solution : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (p : Quadratic m) (h : BooleanPolynomial n),
    IsBilinear (phiQuadratic p h) ∧ ∀ z : Fin (n * (2 * m + 2)) → ℝ,
      (QuadraticKKT (phiQuadratic p h) z ↔
        FunctionKKT (potential (normalizeQ p) h) (fun c => z (coordIndex c))) := by
  intro m n hm hn p h
  refine ⟨fun k => by simp [phiQuadratic], fun z => ?_⟩
  unfold QuadraticKKT FunctionKKT BoxSigns
  constructor
  · rintro ⟨hz, hg⟩
    have hv : InCube (fun c : Coordinate m n => z (coordIndex c)) := fun c => hz (coordIndex c)
    refine ⟨hv, fun c => ?_⟩
    rw [← grad_eq hm hn p h z hv c]
    exact hg (coordIndex c)
  · rintro ⟨hv, hg⟩
    have hz : InCube z := fun k => by
      have := hv (coordOf k)
      simpa [coordIndex_coordOf] using this
    refine ⟨hz, fun k => ?_⟩
    have := hg (coordOf k)
    rw [← grad_eq hm hn p h z hv, coordIndex_coordOf] at this
    simpa only [coordIndex_coordOf] using this
