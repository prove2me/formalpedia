-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.circulant_solve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:17:27.295412+00:00
-- url     : https://prove2.me/submissions/0c7c2189-4d69-43f1-9ad6-f1eba3f4916c

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

open CKKSPrecision.FourierUnits

namespace CKKSAux_circ

noncomputable def ω (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma ω_prim (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (ω n) n := Complex.isPrimitiveRoot_exp n hn

lemma ω_ne_zero (n : ℕ) : ω n ≠ 0 := Complex.exp_ne_zero _

lemma exp_pos_eq (n j k : ℕ) :
    Complex.exp (((2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ω n ^ ((j : ℤ) * k) := by
  rw [show ((j : ℤ) * k) = ((j * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ω,
    ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma exp_neg_eq (n j k : ℕ) :
    Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ω n ^ (-((j : ℤ) * k)) := by
  rw [zpow_neg, ← exp_pos_eq, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma ω_zpow_congr (n : ℕ) (hn : n ≠ 0) {x y : ℤ} (h : x ≡ y [ZMOD n]) :
    ω n ^ x = ω n ^ y := by
  have h1 : ω n ^ (x - y) = 1 :=
    ((ω_prim n hn).zpow_eq_one_iff_dvd _).2 (Int.ModEq.dvd h.symm)
  rw [zpow_sub₀ (ω_ne_zero n)] at h1
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (ω_ne_zero n))).1 h1

lemma conj_ω (n : ℕ) : (starRingEnd ℂ) (ω n) = (ω n)⁻¹ := by
  rw [ω, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

lemma conj_ω_zpow (n : ℕ) (x : ℤ) : (starRingEnd ℂ) (ω n ^ x) = ω n ^ (-x) := by
  rw [map_zpow₀, conj_ω, inv_zpow', ]

lemma orth (n : ℕ) [NeZero n] (x : ℤ) :
    ∑ m : Fin n, ω n ^ (x * (m.val : ℤ)) = if (n : ℤ) ∣ x then (n : ℂ) else 0 := by
  have hn : n ≠ 0 := NeZero.ne n
  have e : ∀ m : Fin n, ω n ^ (x * (m.val : ℤ)) = (ω n ^ x) ^ m.val := by
    intro m; rw [zpow_mul, zpow_natCast]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun m => (ω n ^ x) ^ m) n]
  split_ifs with h
  · rw [((ω_prim n hn).zpow_eq_one_iff_dvd x).2 h]; simp
  · have h1 : ω n ^ x ≠ 1 := fun h' => h (((ω_prim n hn).zpow_eq_one_iff_dvd x).1 h')
    rw [geom_sum_eq h1]
    have : (ω n ^ x) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (ω_prim n hn).pow_eq_one,
        one_zpow]
    rw [this]; simp

lemma sub_modEq {n : ℕ} (j i : Fin n) :
    ((j - i : Fin n).val : ℤ) ≡ (j.val : ℤ) - i.val [ZMOD n] := by
  rw [Fin.val_sub]
  have hi := i.isLt
  unfold Int.ModEq
  rw [Int.natCast_mod, Int.emod_emod_of_dvd _ dvd_rfl]
  push_cast [Nat.cast_sub hi.le]
  rw [show (n : ℤ) - i + j = (j - i) + n * 1 by ring, Int.add_mul_emod_self_left]

lemma neg_modEq {n : ℕ} [NeZero n] (k : Fin n) :
    ((-k : Fin n).val : ℤ) ≡ -(k.val : ℤ) [ZMOD n] := by
  have := sub_modEq (0 : Fin n) k
  simpa using this

lemma dvd_sub_iff {n : ℕ} (i j : Fin n) : (n : ℤ) ∣ ((j.val : ℤ) - i.val) ↔ i = j := by
  constructor
  · intro h
    have hi := i.isLt; have hj := j.isLt
    rcases h with ⟨c, hc⟩
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h1 | h1
      · nlinarith
      · nlinarith
    subst this
    ext; omega
  · rintro rfl; simp

variable (r : ℕ+)

lemma fourier_eq (z : Fin (r : ℕ) → ℂ) (k : Fin (r : ℕ)) :
    CKKSPrecision.FourierUnits.fourier r z k = ∑ j : Fin (r : ℕ), z j * ω r ^ (-((j.val : ℤ) * k.val)) := by
  unfold CKKSPrecision.FourierUnits.fourier; congr 1; funext j; rw [exp_neg_eq]

lemma inv_eq (w : Fin (r : ℕ) → ℂ) (j : Fin (r : ℕ)) :
    inverseFourier r w j = ((r : ℕ) : ℂ)⁻¹ * ∑ k : Fin (r : ℕ), w k * ω r ^ ((j.val : ℤ) * k.val) := by
  unfold inverseFourier; congr 1; congr 1; funext k; rw [exp_pos_eq]

lemma inversion (x : Fin (r : ℕ) → ℂ) (j : Fin (r : ℕ)) :
    inverseFourier r (CKKSPrecision.FourierUnits.fourier r x) j = x j := by
  have hn : (r : ℕ) ≠ 0 := r.pos.ne'
  rw [inv_eq]
  simp_rw [fourier_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ i : Fin (r : ℕ), ∑ m : Fin (r : ℕ), x i * ω r ^ (-((i.val : ℤ) * m.val)) *
      ω r ^ ((j.val : ℤ) * m.val) = x i * (if i = j then ((r : ℕ) : ℂ) else 0) := by
    intro i
    have h1 : ∑ m : Fin (r : ℕ), x i * ω r ^ (-((i.val : ℤ) * m.val)) *
        ω r ^ ((j.val : ℤ) * m.val) = x i * ∑ m : Fin (r : ℕ), ω r ^ (((j.val : ℤ) - i.val) * m.val) := by
      rw [Finset.mul_sum]
      congr 1; funext m
      rw [mul_assoc, ← zpow_add₀ (ω_ne_zero _)]; congr 2; ring
    rw [h1, orth]
    simp only [dvd_sub_iff]
  simp_rw [this]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

lemma conv (f w : Fin (r : ℕ) → ℂ) (j : Fin (r : ℕ)) :
    ∑ k : Fin (r : ℕ), f (j - k) * inverseFourier r w k =
      ((r : ℕ) : ℂ)⁻¹ * ∑ m : Fin (r : ℕ), w m * CKKSPrecision.FourierUnits.fourier r f m * ω r ^ ((j.val : ℤ) * m.val) := by
  have hn : (r : ℕ) ≠ 0 := r.pos.ne'
  have inner : ∀ m : Fin (r : ℕ), ∑ k : Fin (r : ℕ), f (j - k) * ω r ^ ((k.val : ℤ) * m.val) =
      CKKSPrecision.FourierUnits.fourier r f m * ω r ^ ((j.val : ℤ) * m.val) := by
    intro m
    rw [fourier_eq, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun k => ?_)
    simp only [Equiv.subLeft_apply]
    have hc : ω r ^ ((k.val : ℤ) * m.val) =
        ω r ^ (-(((j - k : Fin (r : ℕ)).val : ℤ) * m.val)) * ω r ^ ((j.val : ℤ) * m.val) := by
      rw [← zpow_add₀ (ω_ne_zero _)]
      apply ω_zpow_congr _ hn
      have h1 := (sub_modEq j k).mul_right (m.val : ℤ)
      have h2 := h1.neg.add_right ((j.val : ℤ) * m.val)
      refine Int.ModEq.trans ?_ h2.symm
      rw [show -(((j.val : ℤ) - k.val) * m.val) + (j.val : ℤ) * m.val = (k.val : ℤ) * m.val by ring]
    rw [hc]; ring
  have h3 : ∀ k : Fin (r : ℕ), f (j - k) * inverseFourier r w k = ((r : ℕ) : ℂ)⁻¹ *
      ∑ m : Fin (r : ℕ), w m * (f (j - k) * ω r ^ ((k.val : ℤ) * m.val)) := by
    intro k; rw [inv_eq]; simp only [Finset.mul_sum]; congr 1; funext m; ring
  simp_rw [h3]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; congr 1; funext m
  rw [← Finset.mul_sum, inner]; ring

lemma conj_fourier_real (x : Fin (r : ℕ) → ℝ) (k : Fin (r : ℕ)) :
    (starRingEnd ℂ) (CKKSPrecision.FourierUnits.fourier r (fun i => (x i : ℂ)) k) = CKKSPrecision.FourierUnits.fourier r (fun i => (x i : ℂ)) (-k) := by
  have hn : (r : ℕ) ≠ 0 := r.pos.ne'
  rw [fourier_eq, fourier_eq, map_sum]
  congr 1; funext i
  rw [map_mul, Complex.conj_ofReal, conj_ω_zpow, neg_neg]
  congr 1
  apply ω_zpow_congr _ hn
  have := ((neg_modEq k).mul_left (i.val : ℤ)).neg
  refine Int.ModEq.trans ?_ this.symm
  rw [show -((i.val : ℤ) * -(k.val : ℤ)) = (i.val : ℤ) * k.val by ring]

end CKKSAux_circ

open CKKSAux_circ in
theorem solution (r : ℕ+) (ℓ : Fin (r : ℕ) → ℝ)
    (hℓ : ∀ k : Fin (r : ℕ), 0 < k.val → fourier r (fun j => (ℓ j : ℂ)) k ≠ 0)
    (t : Fin (r : ℕ) → ℝ) (ht : t ∈ H (Fin (r : ℕ))) :
    (∀ j : Fin (r : ℕ), (inverseFourier r (fun k => if k.val = 0 then 0 else
        fourier r (fun i => (t i : ℂ)) k / fourier r (fun i => (ℓ i : ℂ)) k) j).im = 0) ∧
    ∀ j : Fin (r : ℕ), ∑ k : Fin (r : ℕ), ℓ (j - k) * (inverseFourier r (fun k => if k.val = 0 then 0 else
        fourier r (fun i => (t i : ℂ)) k / fourier r (fun i => (ℓ i : ℂ)) k) k).re = t j := by
  have hn : (r : ℕ) ≠ 0 := r.pos.ne'
  set Q : Fin (r : ℕ) → ℂ := fun k => if k.val = 0 then 0 else
    fourier r (fun i => (t i : ℂ)) k / fourier r (fun i => (ℓ i : ℂ)) k with hQ
  have hts : ∑ j, t j = 0 := ht
  have hQl : ∀ m, Q m * fourier r (fun i => (ℓ i : ℂ)) m = fourier r (fun i => (t i : ℂ)) m := by
    intro m
    by_cases hm : m.val = 0
    · simp only [hQ, hm, if_true, zero_mul]
      rw [fourier_eq]
      simp only [hm, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]
      exact_mod_cast hts.symm
    · simp only [hQ, hm, if_false]
      exact div_mul_cancel₀ _ (hℓ m (Nat.pos_of_ne_zero hm))
  have key : ∀ j, ∑ k, (ℓ (j - k) : ℂ) * inverseFourier r Q k = t j := by
    intro j
    rw [conv r (fun i => (ℓ i : ℂ)) Q j]
    simp_rw [hQl]
    rw [← inv_eq, inversion]
  have hQconj : ∀ k, (starRingEnd ℂ) (Q k) = Q (-k) := by
    intro k
    have e : ((-k : Fin (r : ℕ)).val = 0) ↔ k.val = 0 := by
      rw [Fin.val_eq_zero_iff, Fin.val_eq_zero_iff, neg_eq_zero]
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.val_eq_zero_iff.1 hk
      subst hk0; simp [hQ]
    · have hk' : ¬ (-k : Fin (r : ℕ)).val = 0 := fun h => hk (e.1 h)
      simp only [hQ, hk, hk', if_false, map_div₀, conj_fourier_real]
  have real : ∀ j, (starRingEnd ℂ) (inverseFourier r Q j) = inverseFourier r Q j := by
    intro j
    rw [inv_eq, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    simp_rw [map_mul, hQconj, conj_ω_zpow]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    apply ω_zpow_congr _ hn
    have := (neg_modEq k).mul_left (j.val : ℤ)
    refine Int.ModEq.trans ?_ this.symm
    rw [show (j.val : ℤ) * -(k.val : ℤ) = -((j.val : ℤ) * k.val) by ring]
  refine ⟨fun j => Complex.conj_eq_iff_im.1 (real j), fun j => ?_⟩
  have := congrArg Complex.re (key j)
  rw [Complex.re_sum] at this
  simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using this
