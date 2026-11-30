-- Prove2me | solution 1 for ZamirInversion581.Mult.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:41:28.517051+00:00
-- url     : https://prove2.me/submissions/fc8bd517-8d11-4ca5-a27f-cde20800a95c

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution

set_option autoImplicit false

open ZamirInversion581.Mult Matrix

namespace ZamirInversion581.Mult.F22L

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma callCorrect_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ callCorrect I m Y := ENNReal.toReal_nonneg

lemma callCorrect_le_one (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    callCorrect I m Y ≤ 1 := by
  unfold callCorrect
  have h := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).2
    (PMF.coe_le_one (I m Y) Y⁻¹)
  simpa using h

noncomputable def phi (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  1 - callCorrect I m Y

lemma phi_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ phi I m Y := by unfold phi; linarith [callCorrect_le_one I m Y]

open Classical in
noncomputable def gfun (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  if IsUnit Y then phi I m Y else 0

open Classical in
noncomputable def hfun (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  if IsUnit Y then phi I m Y⁻¹ else 0

lemma gfun_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ gfun I m Y := by unfold gfun; split_ifs <;> simp [phi_nonneg]

lemma hfun_nonneg (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ hfun I m Y := by unfold hfun; split_ifs <;> simp [phi_nonneg]

open Classical in
lemma sum_isUnit (m : ℕ) (f : Matrix (Fin m) (Fin m) F → ℝ) :
    (∑ Y, if IsUnit Y then f Y else 0) =
      ∑ g : Matrix.GeneralLinearGroup (Fin m) F, f (g : Matrix (Fin m) (Fin m) F) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun Y : Matrix (Fin m) (Fin m) F => IsUnit Y) =
      (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin m) F)).map
        ⟨Units.val, Units.val_injective⟩ := by
    ext Y
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, u, rfl⟩; exact ⟨u, Finset.mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩; exact ⟨Finset.mem_univ _, u.isUnit⟩
  rw [this, Finset.sum_map]
  rfl

lemma sum_gfun_le (I : InversionOracle F) (m : ℕ)
    (h : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I m) :
    (∑ Y, gfun I m Y) ≤ (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ) * (1 / 10 ^ 6) := by
  classical
  have e1 : (∑ Y, gfun I m Y) =
      ∑ g : Matrix.GeneralLinearGroup (Fin m) F, (1 - (I m (g : Matrix (Fin m) (Fin m) F)
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal) := by
    unfold gfun
    rw [show (∑ Y, (if IsUnit Y then phi I m Y else 0)) = _ from sum_isUnit m (phi I m)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [phi, callCorrect, Matrix.coe_units_inv]
  have hcard : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) := by
    exact_mod_cast Fintype.card_pos
  have hsucc : inverterSuccess I m = (∑ g : Matrix.GeneralLinearGroup (Fin m) F,
      (I m (g : Matrix (Fin m) (Fin m) F)
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal) /
      (Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℝ) := rfl
  rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsucc, le_div_iff₀ hcard] at h
  have hle : (Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℝ) ≤
      Fintype.card (Matrix (Fin m) (Fin m) F) := by
    exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective
  nlinarith

lemma sum_hfun_eq (I : InversionOracle F) (m : ℕ) :
    (∑ Y, hfun I m Y) = ∑ Y, gfun I m Y := by
  classical
  unfold hfun gfun
  rw [show (∑ Y, (if IsUnit Y then phi I m Y⁻¹ else 0)) = _ from
    sum_isUnit m (fun Y => phi I m Y⁻¹),
    show (∑ Y, (if IsUnit Y then phi I m Y else 0)) = _ from sum_isUnit m (phi I m)]
  rw [← Equiv.sum_comp (Equiv.inv (Matrix.GeneralLinearGroup (Fin m) F))]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Matrix.coe_units_inv]

lemma two_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - x * y ≤ (1 - x) + (1 - y) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]

lemma six_bound (a b c d e f : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) :
    1 - a * b * c * d * e * f ≤ (1 - a) + (1 - b) + (1 - c) + (1 - d) + (1 - e) + (1 - f) := by
  have p2 : 0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  have p3 : 0 ≤ a * b * c ∧ a * b * c ≤ 1 := ⟨mul_nonneg p2.1 hc.1, mul_le_one₀ p2.2 hc.1 hc.2⟩
  have p4 : 0 ≤ a * b * c * d ∧ a * b * c * d ≤ 1 :=
    ⟨mul_nonneg p3.1 hd.1, mul_le_one₀ p3.2 hd.1 hd.2⟩
  have p5 : 0 ≤ a * b * c * d * e ∧ a * b * c * d * e ≤ 1 :=
    ⟨mul_nonneg p4.1 he.1, mul_le_one₀ p4.2 he.1 he.2⟩
  have := two_bound _ _ p5.1 p5.2 hf.1 hf.2
  have := two_bound _ _ p4.1 p4.2 he.1 he.2
  have := two_bound _ _ p3.1 p3.2 hd.1 hd.2
  have := two_bound _ _ p2.1 p2.2 hc.1 hc.2
  have := two_bound _ _ ha.1 ha.2 hb.1 hb.2
  linarith

/-- Schur: on `R` unit and `A - BRC` unit, the block matrix `(A B; C R⁻¹)` is a unit. -/
lemma isUnit_blockMat_inv {n : ℕ} (A B C R : Matrix (Fin n) (Fin n) F) (hR : IsUnit R)
    (hS : IsUnit (A - B * R * C)) : IsUnit (blockMat A B C R⁻¹) := by
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR
  have hSd : IsUnit (A - B * R * C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  rw [Matrix.isUnit_iff_isUnit_det]
  show IsUnit (Matrix.reindex _ _ (Matrix.fromBlocks A B C R⁻¹)).det
  rw [Matrix.det_reindex_self]
  letI : Invertible R⁻¹ := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_nonsing_inv_det R hRd)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, Matrix.nonsing_inv_nonsing_inv R hRd]
  exact (Matrix.isUnit_nonsing_inv_det R hRd).mul hSd

variable {n : ℕ}

abbrev Mt (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

open Classical in
noncomputable def tsum6 (I : InversionOracle F) (B C R A A' : Mt F n) : ℝ :=
  gfun I n R + gfun I n (1 - R) +
  (if IsUnit R then gfun I (2 * n) (blockMat A B C R⁻¹) else 0) +
  (if IsUnit (1 - R) then gfun I (2 * n) (blockMat A' B C (1 - R)⁻¹) else 0) +
  hfun I n (A - B * R * C) + hfun I n (A' - B * (1 - R) * C)

lemma pointwise (I : InversionOracle F) (B C R A A' : Mt F n) :
    idealFailureOnE I B C R A A' ≤ tsum6 I B C R A A' := by
  classical
  unfold idealFailureOnE tsum6
  have n1 := gfun_nonneg I n R
  have n2 := gfun_nonneg I n (1 - R)
  have n3 : 0 ≤ (if IsUnit R then gfun I (2 * n) (blockMat A B C R⁻¹) else 0) := by
    split_ifs <;> simp [gfun_nonneg]
  have n4 : 0 ≤ (if IsUnit (1 - R) then gfun I (2 * n) (blockMat A' B C (1 - R)⁻¹) else 0) := by
    split_ifs <;> simp [gfun_nonneg]
  have n5 := hfun_nonneg I n (A - B * R * C)
  have n6 := hfun_nonneg I n (A' - B * (1 - R) * C)
  by_cases hE : EventE B C R A A'
  · rw [if_pos hE]
    obtain ⟨hR, hR', hS, hS'⟩ := hE
    have hM := isUnit_blockMat_inv A B C R hR hS
    have hM' := isUnit_blockMat_inv A' B C (1 - R) hR' hS'
    simp only [schurS, schurS'] at hS hS' ⊢
    simp only [hR, hR', if_true, gfun, hfun, hM, hM', hS, hS', idealM, idealM', phi]
    exact six_bound _ _ _ _ _ _ ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
      ⟨callCorrect_nonneg _ _ _, callCorrect_le_one _ _ _⟩
  · rw [if_neg hE]; linarith


lemma sum_le_of_injOn {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (p : X → Prop)
    [DecidablePred p] (g : X → Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hg : ∀ x y, p x → p y → g x = g y → x = y) :
    (∑ x, if p x then f (g x) else 0) ≤ ∑ y, f y := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := g) (fun a ha b hb hab =>
    hg a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hf _)

lemma sum_shift (c : Mt F n) (f : Mt F n → ℝ) : (∑ A, f (A - c)) = ∑ A, f A :=
  Equiv.sum_comp (Equiv.subRight c) f

lemma sum_oneSub (f : Mt F n → ℝ) : (∑ R, f (1 - R)) = ∑ R, f R :=
  Equiv.sum_comp (Equiv.subLeft 1) f

lemma blockMat_inj (A B C D A' B' C' D' : Mt F n) (h : blockMat A B C D = blockMat A' B' C' D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have h2 : Matrix.fromBlocks A B C D = Matrix.fromBlocks A' B' C' D' :=
    (Matrix.reindex _ _).injective h
  rw [Matrix.fromBlocks_inj] at h2
  exact h2

lemma card_two (n : ℕ) : Fintype.card (Mt F (2 * n)) = Fintype.card (Mt F n) ^ 4 := by
  have h : ∀ m : ℕ, Fintype.card (Mt F m) = Fintype.card F ^ (m * m) := by
    intro m
    rw [Fintype.card_eq_nat_card]
    show Nat.card (Fin m → Fin m → F) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← pow_mul]
  rw [h, h, ← pow_mul]
  ring_nf

theorem main (hn : 3 ≤ n) (I : InversionOracle F)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n)) :
    unifMean (fun ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n =>
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤ 6 / 10 ^ 6 := by
  classical
  set N : ℝ := (Fintype.card (Mt F n) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have G1 : (∑ Y, gfun I n Y) ≤ N * (1 / 10 ^ 6) := sum_gfun_le I n h₁
  have G2 : (∑ Y, gfun I (2 * n) Y) ≤ N ^ 4 * (1 / 10 ^ 6) := by
    have := sum_gfun_le I (2 * n) h₂
    rw [show (Fintype.card (Matrix (Fin (2 * n)) (Fin (2 * n)) F) : ℝ) = N ^ 4 by
      rw [hN]; exact_mod_cast card_two (F := F) n] at this
    exact this
  have H1 : (∑ Y, hfun I n Y) ≤ N * (1 / 10 ^ 6) := by rw [sum_hfun_eq]; exact G1
  -- the six sums
  have S1 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n ω.2.2.1) =
      N ^ 4 * ∑ R, gfun I n R := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum] <;> ring
  have S2 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n (1 - ω.2.2.1)) =
      N ^ 4 * ∑ R, gfun I n R := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_oneSub] <;> ring
  have S5 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      hfun I n (ω.2.2.2.1 - ω.1 * ω.2.2.1 * ω.2.1)) = N ^ 4 * ∑ A, hfun I n A := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_shift] <;> ring
  have S6 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      hfun I n (ω.2.2.2.2 - ω.1 * (1 - ω.2.2.1) * ω.2.1)) = N ^ 4 * ∑ A, hfun I n A := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, sum_shift] <;> ring
  have S3 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹) else 0)) ≤
      N * ∑ Y, gfun I (2 * n) Y := by
    have e : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
        (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹) else 0)) =
        N * ∑ x : Mt F n × Mt F n × Mt F n × Mt F n,
          (if IsUnit x.2.2.1 then gfun I (2 * n) (blockMat x.2.2.2 x.1 x.2.1 x.2.2.1⁻¹) else 0) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
        ← Finset.mul_sum] <;> ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    refine sum_le_of_injOn (fun x : Mt F n × Mt F n × Mt F n × Mt F n => IsUnit x.2.2.1)
      (fun x => blockMat x.2.2.2 x.1 x.2.1 x.2.2.1⁻¹) _ (gfun_nonneg I _) ?_
    rintro ⟨B, C, R, A⟩ ⟨B', C', R', A'⟩ hR hR' h
    obtain ⟨h1, h2, h3, h4⟩ := blockMat_inj _ _ _ _ _ _ _ _ h
    have : R = R' := by
      rw [← Matrix.nonsing_inv_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).1 hR), h4,
        Matrix.nonsing_inv_nonsing_inv R' ((Matrix.isUnit_iff_isUnit_det R').1 hR')]
    simp_all
  have S4 : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      (if IsUnit (1 - ω.2.2.1) then
        gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) ≤
      N * ∑ Y, gfun I (2 * n) Y := by
    have e : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
        (if IsUnit (1 - ω.2.2.1) then
          gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) =
        N * ∑ x : Mt F n × Mt F n × Mt F n × Mt F n,
          (if IsUnit (1 - x.2.2.1) then
            gfun I (2 * n) (blockMat x.2.2.2 x.1 x.2.1 (1 - x.2.2.1)⁻¹) else 0) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← hN, nsmul_eq_mul,
        ← Finset.mul_sum] <;> ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    refine sum_le_of_injOn (fun x : Mt F n × Mt F n × Mt F n × Mt F n => IsUnit (1 - x.2.2.1))
      (fun x => blockMat x.2.2.2 x.1 x.2.1 (1 - x.2.2.1)⁻¹) _ (gfun_nonneg I _) ?_
    rintro ⟨B, C, R, A⟩ ⟨B', C', R', A'⟩ hR hR' h
    obtain ⟨h1, h2, h3, h4⟩ := blockMat_inj _ _ _ _ _ _ _ _ h
    have h5 : 1 - R = 1 - R' := by
      rw [← Matrix.nonsing_inv_nonsing_inv (1 - R) ((Matrix.isUnit_iff_isUnit_det _).1 hR), h4,
        Matrix.nonsing_inv_nonsing_inv (1 - R') ((Matrix.isUnit_iff_isUnit_det _).1 hR')]
    have : R = R' := sub_right_injective h5
    simp_all
  have hsum : (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤
      6 / 10 ^ 6 * N ^ 5 := by
    calc _ ≤ ∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
          tsum6 I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 :=
          Finset.sum_le_sum fun ω _ => pointwise I _ _ _ _ _
      _ = (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n ω.2.2.1) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n, gfun I n (1 - ω.2.2.1)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            (if IsUnit ω.2.2.1 then gfun I (2 * n) (blockMat ω.2.2.2.1 ω.1 ω.2.1 ω.2.2.1⁻¹)
              else 0)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            (if IsUnit (1 - ω.2.2.1) then
              gfun I (2 * n) (blockMat ω.2.2.2.2 ω.1 ω.2.1 (1 - ω.2.2.1)⁻¹) else 0)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            hfun I n (ω.2.2.2.1 - ω.1 * ω.2.2.1 * ω.2.1)) +
          (∑ ω : Mt F n × Mt F n × Mt F n × Mt F n × Mt F n,
            hfun I n (ω.2.2.2.2 - ω.1 * (1 - ω.2.2.1) * ω.2.1)) := by
          simp only [tsum6, Finset.sum_add_distrib]
      _ ≤ _ := by
          rw [S1, S2, S5, S6]
          have hN4 : 0 ≤ N ^ 4 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left G1 hN4, mul_le_mul_of_nonneg_left H1 hN4,
            mul_le_mul_of_nonneg_left G2 hNpos.le]
  unfold unifMean
  have hc : (Fintype.card (Mt F n × Mt F n × Mt F n × Mt F n × Mt F n) : ℝ) = N ^ 5 := by
    simp only [Fintype.card_prod, Nat.cast_mul, hN]; ring
  rw [hc, div_le_iff₀ (by positivity)]
  exact hsum

end ZamirInversion581.Mult.F22L

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 3 ≤ n)
    (I : InversionOracle F)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n)) :
    unifMean (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
        Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      idealFailureOnE I ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) ≤ 6 / 10 ^ 6 :=
  ZamirInversion581.Mult.F22L.main hn I h₁ h₂
