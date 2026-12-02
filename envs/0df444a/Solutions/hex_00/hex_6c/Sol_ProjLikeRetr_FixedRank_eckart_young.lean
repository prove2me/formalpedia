-- Prove2me | solution 1 for ProjLikeRetr.FixedRank.eckart_young
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:08:51.597981+00:00
-- url     : https://prove2.me/submissions/c98c17c2-e01f-43b4-b134-ebc1dddeac88

import Mathlib
import Definitions.hex_76.hex_ba.Def_RandomGradFree_Nonsmooth_IsMetricProjection
import Definitions.hex_62.hex_50.Def_ProjLikeRetr_FixedRank_rankSet
import Definitions.hex_44.hex_a6.Def_ProjLikeRetr_FixedRank_SVD

section
set_option autoImplicit false
open scoped BigOperators

namespace MSR.Dev.EY

theorem rearr {m : ℕ} (c w : Fin m → ℝ) (r : ℕ)
    (hc : ∀ j j' : Fin m, j ≤ j' → c j' ≤ c j) (hc0 : ∀ j, 0 ≤ c j)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (hsum : (m : ℝ) - r ≤ ∑ j, w j) :
    ∑ j, (if r ≤ j.val then c j else 0) ≤ ∑ j, c j * w j := by
  by_cases hr : r < m
  · have key : ∀ j : Fin m, c ⟨r, hr⟩ * (w j - if r ≤ j.val then 1 else 0)
        ≤ c j * w j - (if r ≤ j.val then c j else 0) := by
      intro j
      by_cases h : r ≤ j.val
      · have h1 : c j ≤ c ⟨r, hr⟩ := hc ⟨r, hr⟩ j (by simpa [Fin.le_def] using h)
        simp only [h, if_true]
        nlinarith [hw1 j, hw0 j, hc0 j]
      · have h1 : c ⟨r, hr⟩ ≤ c j := hc j ⟨r, hr⟩ (by simp [Fin.le_def]; omega)
        simp only [h, if_false]
        nlinarith [hw1 j, hw0 j, hc0 j]
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => key j)
    have hcount : ∑ j : Fin m, (if r ≤ j.val then (1 : ℝ) else 0) = (m : ℝ) - r := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if r ≤ j then (1 : ℝ) else 0) m]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.range m).filter (fun j => r ≤ j) = Finset.Ico r m := by
        ext j; simp; omega
      rw [this, Nat.card_Ico]
      push_cast [Nat.cast_sub hr.le]
      ring
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcount] at hs
    have h0 : 0 ≤ c ⟨r, hr⟩ := hc0 _
    have : 0 ≤ c ⟨r, hr⟩ * (∑ j, w j - ((m : ℝ) - r)) :=
      mul_nonneg h0 (by linarith)
    nlinarith
  · have : ∀ j : Fin m, ¬ r ≤ j.val := fun j => by have := j.2; omega
    simp only [this, if_false, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc0 j) (hw0 j))

theorem sq_sum_of_offdiag {m : ℕ} (g : Fin m → ℝ) (h : ∀ j j', j ≠ j' → g j * g j' = 0) :
    (∑ j, g j) ^ 2 = ∑ j, g j ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single j]
  · ring
  · intro j' _ hj'; exact h j j' (Ne.symm hj')
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem key {n m : ℕ} (S W : Matrix (Fin n) (Fin m) ℝ)
    (hS : ∀ (i : Fin n) (j : Fin m), i.val ≠ j.val → S i j = 0)
    (hc : ∀ j j' : Fin m, j ≤ j' → ∑ i, S i j' ^ 2 ≤ ∑ i, S i j ^ 2)
    (r : ℕ) (hrank : W.rank ≤ r) :
    ∑ j : Fin m, (if r ≤ j.val then ∑ i, S i j ^ 2 else 0) ≤
      ∑ i, ∑ j, (S i j - W i j) ^ 2 := by
  classical
  set K0 : Submodule ℝ (Fin m → ℝ) := LinearMap.ker W.mulVecLin with hK0def
  have hrn := W.mulVecLin.finrank_range_add_finrank_ker
  have hrk : Module.finrank ℝ (LinearMap.range W.mulVecLin) = W.rank := rfl
  have hdim : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  have hK0 : m - r ≤ Module.finrank ℝ K0 := by
    have hr' : Module.finrank ℝ (LinearMap.range W.mulVecLin) ≤ r := hrank
    have hrn2 : Module.finrank ℝ (LinearMap.range W.mulVecLin)
        + Module.finrank ℝ K0 = m := hrn.trans hdim
    omega
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := K0.map e.toLinearMap
  have hK : Module.finrank ℝ K = Module.finrank ℝ K0 := LinearEquiv.finrank_map_eq e K0
  let b := stdOrthonormalBasis ℝ K
  let d := Module.finrank ℝ K
  let q : Fin d → EuclideanSpace ℝ (Fin m) := fun l => (b l : EuclideanSpace ℝ (Fin m))
  have hq : Orthonormal ℝ q := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hW : ∀ l i, ∑ j, W i j * q l j = 0 := by
    intro l i
    have hm : (q l) ∈ K := (b l).2
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp hm
    have h1 : W.mulVecLin x = 0 := hx
    have h2 := congrFun h1 i
    have h3 : ∀ j, q l j = x j := fun j => by rw [← hxe]; rfl
    simpa [Matrix.mulVec, dotProduct, h3] using h2
  have hinner : ∀ (x y : EuclideanSpace ℝ (Fin m)), inner ℝ x y = ∑ j, y j * x j := by
    intro x y; simp [PiLp.inner_apply]
  -- Bessel on rows
  have hrow : ∀ i, ∑ l, (∑ j, S i j * q l j) ^ 2 ≤ ∑ j, (S i j - W i j) ^ 2 := by
    intro i
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j => S i j - W i j)
    have hb := hq.sum_inner_products_le (s := Finset.univ) x
    have e1 : ∀ l, ‖inner ℝ (q l) x‖ ^ 2 = (∑ j, S i j * q l j) ^ 2 := by
      intro l
      rw [Real.norm_eq_abs, sq_abs, hinner]
      have : ∑ j, x j * q l j = ∑ j, S i j * q l j - ∑ j, W i j * q l j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [x]; ring
      rw [this, hW l i, sub_zero]
    have e2 : ‖x‖ ^ 2 = ∑ j, (S i j - W i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x]
    simpa only [e1, e2] using hb
  set w : Fin m → ℝ := fun j => ∑ l, q l j ^ 2 with hwdef
  have hw0 : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hw1 : ∀ j, w j ≤ 1 := by
    intro j
    have hb := hq.sum_inner_products_le (s := Finset.univ) (EuclideanSpace.single j (1 : ℝ))
    have e1 : ∀ l, ‖inner ℝ (q l) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = q l j ^ 2 := by
      intro l
      rw [Real.norm_eq_abs, sq_abs, hinner]; simp
    calc w j = ∑ l, ‖inner ℝ (q l) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
          Finset.sum_congr rfl (fun l _ => (e1 l).symm)
      _ ≤ 1 := hb.trans (by simp)
  have hwsum : ∑ j, w j = d := by
    simp only [hwdef]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ j, q l j ^ 2 = 1 := by
      intro l
      have := hq.1 l
      rw [EuclideanSpace.norm_eq] at this
      have h0 : 0 ≤ ∑ j, ‖q l j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have := congrArg (· ^ 2) this
      simp only [one_pow] at this
      rw [Real.sq_sqrt h0] at this
      simpa using this
    simp [this]
  have hsum : (m : ℝ) - r ≤ ∑ j, w j := by
    rw [hwsum]
    have : m - r ≤ d := by simpa [d, hK] using hK0
    have h2 : (m : ℝ) - r ≤ ((m - r : ℕ) : ℝ) := by
      rcases le_or_gt r m with h | h
      · rw [Nat.cast_sub h]
      · have : ((m - r : ℕ) : ℝ) = 0 := by simp [Nat.sub_eq_zero_of_le h.le]
        rw [this]; have : (m : ℝ) ≤ r := by exact_mod_cast h.le
        linarith
    exact h2.trans (by exact_mod_cast this)
  have hre := rearr (fun j => ∑ i, S i j ^ 2) w r hc
    (fun j => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hw0 hw1 hsum
  refine hre.trans ?_
  calc ∑ j, (∑ i, S i j ^ 2) * w j
      = ∑ i, ∑ l, (∑ j, S i j * q l j) ^ 2 := by
        have : ∀ i l, (∑ j, S i j * q l j) ^ 2 = ∑ j, S i j ^ 2 * q l j ^ 2 := by
          intro i l
          rw [sq_sum_of_offdiag]
          · refine Finset.sum_congr rfl (fun j _ => by ring)
          · intro j j' hjj'
            by_cases h : i.val = j.val
            · have : i.val ≠ j'.val := fun h' => hjj' (Fin.ext (h.symm.trans h'))
              rw [hS i j' this]; ring
            · rw [hS i j h]; ring
        simp only [this]
        rw [Finset.sum_comm]
        simp only [hwdef, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ ≤ ∑ i, ∑ j, (S i j - W i j) ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)

end MSR.Dev.EY
end

section
set_option autoImplicit false
open RandomGradFree.Nonsmooth
open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace MSR.Dev.EY

noncomputable def F {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem norm_eq_sqrt {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ‖M‖ = Real.sqrt (F M) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [F]

theorem F_eq_trace {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : F M = (M * Mᵀ).trace := by
  simp [F, Matrix.trace, Matrix.mul_apply, sq]

theorem F_orth {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : F (U * M * Vᵀ) = F M := by
  have hU' : Uᵀ * U = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hV' : Vᵀ * V = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [F_eq_trace, F_eq_trace]
  have : U * M * Vᵀ * (U * M * Vᵀ)ᵀ = U * (M * Mᵀ) * Uᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc U * M * Vᵀ * (V * (Mᵀ * Uᵀ)) = U * M * (Vᵀ * V) * (Mᵀ * Uᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = U * (M * Mᵀ) * Uᵀ := by rw [hV']; simp [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

theorem rank_trunc_le {n m : ℕ} (r : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    (Matrix.of (fun (i : Fin n) (j : Fin m) => if i.val = j.val ∧ i.val < r then S i j else 0) :
      Matrix (Fin n) (Fin m) ℝ).rank ≤ r := by
  let A : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k => if i.val = k.val then 1 else 0
  let B : Matrix (Fin r) (Fin m) ℝ := Matrix.of fun k j =>
    if h : k.val < n then (if k.val = j.val then S ⟨k.val, h⟩ j else 0) else 0
  have hAB : (Matrix.of (fun (i : Fin n) (j : Fin m) =>
      if i.val = j.val ∧ i.val < r then S i j else 0) : Matrix (Fin n) (Fin m) ℝ) = A * B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    by_cases hi : i.val < r
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp [hi, i.2]
      · intro k _ hk
        have : ¬ i.val = k.val := fun h => hk (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have : ∀ k : Fin r, ¬ i.val = k.val := fun k h => hi (h ▸ k.2)
      simp [hi, this]
  rw [hAB]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ r := by simpa using Matrix.rank_le_width A

end MSR.Dev.EY

namespace ProjLikeRetr.FixedRank
open MSR.Dev.EY

theorem chk_eckart_young {n m : ℕ} (r : ℕ) (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hsvd : IsSVD X U S V) :
    IsMetricProjection (rankLeSet r) X (truncSVD r U S V) := by
  obtain ⟨hU, hV, hoff, hnn, hmono, hX⟩ := hsvd
  have hU' : Uᵀ * U = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU'' : U * Uᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hV'' : V * Vᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV
    simpa [Matrix.star_eq_conjTranspose] using this
  set D : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of (fun i j => if i.val = j.val ∧ i.val < r then S i j else 0) with hD
  have hT : truncSVD r U S V = U * D * Vᵀ := rfl
  refine ⟨?_, ?_⟩
  · show (truncSVD r U S V).rank ≤ r
    rw [hT]
    calc (U * D * Vᵀ).rank ≤ (U * D).rank := Matrix.rank_mul_le_left _ _
      _ ≤ D.rank := Matrix.rank_mul_le_right _ _
      _ ≤ r := rank_trunc_le r S
  · intro W hW
    have hWr : W.rank ≤ r := hW
    set S' := Uᵀ * W * V with hS'
    have hrk : S'.rank ≤ r := by
      calc S'.rank ≤ (Uᵀ * W).rank := Matrix.rank_mul_le_left _ _
        _ ≤ W.rank := Matrix.rank_mul_le_right _ _
        _ ≤ r := hWr
    have hW' : W = U * S' * Vᵀ := by
      rw [hS']
      calc W = (U * Uᵀ) * W * (V * Vᵀ) := by rw [hU'', hV'']; simp
        _ = U * (Uᵀ * W * V) * Vᵀ := by simp only [Matrix.mul_assoc]
    have e1 : X - W = U * (S - S') * Vᵀ := by
      rw [hX]; conv_lhs => rw [hW']
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    have e2 : X - truncSVD r U S V = U * (S - D) * Vᵀ := by
      rw [hX, hT]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hcol : ∀ k : Fin m, ∑ i, S i k ^ 2 = if h : k.val < n then S ⟨k.val, h⟩ k ^ 2 else 0 := by
      intro k
      by_cases h : k.val < n
      · rw [dif_pos h, Finset.sum_eq_single ⟨k.val, h⟩]
        · intro i _ hi
          have : i.val ≠ k.val := fun e => hi (Fin.ext e)
          rw [hoff i k this]; ring
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [dif_neg h]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have : i.val ≠ k.val := by have := i.2; omega
        rw [hoff i k this]; ring
    have hc : ∀ j j' : Fin m, j ≤ j' → ∑ i, S i j' ^ 2 ≤ ∑ i, S i j ^ 2 := by
      intro j j' hjj'
      have hjj'' : j.val ≤ j'.val := hjj'
      rw [hcol j', hcol j]
      by_cases hj' : j'.val < n
      · have hj : j.val < n := lt_of_le_of_lt hjj'' hj'
        rw [dif_pos hj', dif_pos hj]
        have := hmono ⟨j.val, hj⟩ j ⟨j'.val, hj'⟩ j' rfl rfl hjj''
        have h0 := hnn ⟨j'.val, hj'⟩ j' rfl
        exact pow_le_pow_left₀ h0 this 2
      · rw [dif_neg hj']
        split_ifs <;> positivity
    have hkey := MSR.Dev.EY.key S S' hoff hc r hrk
    have hlhs : F (S - D) = ∑ j : Fin m, (if r ≤ j.val then ∑ i, S i j ^ 2 else 0) := by
      have hp : ∀ i j, (S - D) i j = if r ≤ j.val then S i j else 0 := by
        intro i j
        simp only [Matrix.sub_apply, hD, Matrix.of_apply]
        by_cases h1 : r ≤ j.val
        · have : ¬ (i.val = j.val ∧ i.val < r) := by omega
          simp [h1, this]
        · by_cases h2 : i.val = j.val
          · have : i.val < r := by omega
            have h3 : j.val < r := by omega
            simp [h1, h2, this, h3]
          · simp [h1, h2, hoff i j h2]
      simp only [F, hp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : r ≤ j.val <;> simp [h]
    rw [norm_eq_sqrt, norm_eq_sqrt, e1, e2, F_orth U V hU hV, F_orth U V hU hV]
    apply Real.sqrt_le_sqrt
    rw [hlhs]; exact hkey

end ProjLikeRetr.FixedRank
end

theorem solution : type_of% @ProjLikeRetr.FixedRank.chk_eckart_young := @ProjLikeRetr.FixedRank.chk_eckart_young
