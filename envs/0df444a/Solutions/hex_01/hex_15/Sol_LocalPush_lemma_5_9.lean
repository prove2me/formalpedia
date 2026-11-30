-- Prove2me | solution 1 for LocalPush.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-24T10:03:19.693844+00:00
-- url     : https://prove2.me/submissions/59e91b27-1ce1-4b10-9b68-9d991a603bc8

import Mathlib
import Definitions.hex_cc.hex_e1.Def_LocalPush_GoodTraj

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Finset Matrix

namespace LocalPush.Aux

/-- Minimum principle for Z-matrices with positive row sums. -/
theorem zmat_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow : ∀ i, 0 < ∑ j, M i j)
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ (M *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ y ⟨i0, Finset.mem_univ _⟩
  have hyv : y v < 0 := lt_of_le_of_lt (hv i0 (Finset.mem_univ _)) hi0
  have h1 : (M *ᵥ y) v ≤ (∑ j, M v j) * y v := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : v = j
    · subst hj; exact le_refl _
    · have := hoff v j hj
      have := hv j (Finset.mem_univ _)
      nlinarith
  have h2 : (∑ j, M v j) * y v < 0 := mul_neg_of_pos_of_neg (hrow v) hyv
  linarith [hy v]

theorem zmat_injective {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow : ∀ i, 0 < ∑ j, M i j) :
    Function.Injective M.mulVec := by
  intro x y hxy
  have h0 : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have a := zmat_nonneg M hoff hrow (x - y) (by intro i; rw [h0]; simp)
  have b := zmat_nonneg M hoff hrow (y - x) (by intro i; rw [← neg_sub, Matrix.mulVec_neg, h0]; simp)
  funext i
  have := a i; have := b i
  simp only [Pi.sub_apply] at *
  linarith

theorem zmat_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow : ∀ i, 0 < ∑ j, M i j) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp (zmat_injective M hoff hrow))

theorem zmat_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow : ∀ i, 0 < ∑ j, M i j) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∀ i, 0 ≤ (M⁻¹ *ᵥ y) i := by
  apply zmat_nonneg M hoff hrow
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (zmat_isUnit_det M hoff hrow), Matrix.one_mulVec]
  exact hy

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deg_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (v : V) : 0 < deg G v := by
  unfold deg; exact_mod_cast hG v

theorem Lα_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i j : V) :
    Lα G α i j = (if i = j then deg G i else 0) - (1 - α) * (if G.Adj i j then 1 else 0) := by
  simp [Lα, degM, adjM, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]

theorem Lα_off (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα1 : α < 1) (i j : V) (h : i ≠ j) :
    Lα G α i j ≤ 0 := by
  rw [Lα_apply, if_neg h]; split_ifs <;> nlinarith

theorem Lα_rowsum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i : V) :
    ∑ j, Lα G α i j = α * deg G i := by
  simp only [Lα_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]
  have : (∑ j, if G.Adj i j then (1:ℝ) else 0) = deg G i := by
    rw [Finset.sum_boole]; simp [deg, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  rw [this]; ring

theorem Lα_isUnit_det (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) : IsUnit (Lα G α).det :=
  zmat_isUnit_det _ (Lα_off G α hα1) (fun i => by rw [Lα_rowsum]; exact mul_pos hα0 (deg_pos G hG i))

theorem Lα_symm (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : (Lα G α)ᵀ = Lα G α := by
  ext i j; simp only [Matrix.transpose_apply, Lα_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; simp [G.adj_comm]

/-- `I − (1−α)AD⁻¹ = L_α D⁻¹`. -/
theorem M_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ) :
    (1 : Matrix V V ℝ) - (1 - α) • (adjM G * Dinv G) = Lα G α * Dinv G := by
  rw [Lα, Matrix.sub_mul, Matrix.smul_mul]
  congr 1
  rw [degM, Dinv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, (deg_pos G hG i).ne']

theorem Dinv_isUnit_det (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) :
    IsUnit (Dinv G).det := by
  rw [Dinv, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (deg_pos G hG i).ne')

theorem Dinv_inv (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) :
    (Dinv G)⁻¹ = degM G := by
  rw [Matrix.inv_eq_left_inv]
  rw [degM, Dinv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, (deg_pos G hG i).ne']

theorem M_isUnit_det (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsUnit ((1 : Matrix V V ℝ) - (1 - α) • (adjM G * Dinv G)).det := by
  rw [M_eq G hG, Matrix.det_mul]
  exact (Lα_isUnit_det G hG α hα0 hα1).mul (Dinv_isUnit_det G hG)

theorem Lα_colsum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (j : V) :
    ∑ i, Lα G α i j = α * deg G j := by
  rw [← Lα_rowsum G α j]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← Lα_symm G α]
  rfl

theorem Linv_symm (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i j : V) :
    (Lα G α)⁻¹ i j = (Lα G α)⁻¹ j i := by
  have : ((Lα G α)⁻¹)ᵀ = (Lα G α)⁻¹ := by rw [Matrix.transpose_nonsing_inv, Lα_symm]
  conv_lhs => rw [← this]
  rfl

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Lα_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) (v : V) :
    (Lα G α *ᵥ x) v = deg G v * x v - (1 - α) * ∑ w ∈ univ.filter (G.Adj v), x w := by
  simp only [Matrix.mulVec, dotProduct, Lα_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_filter]

theorem resid_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (s : V) (x : V → ℝ) (v : V) :
    resid G α s x v = e s v - α⁻¹ * (deg G v * x v - (1 - α) * ∑ w ∈ univ.filter (G.Adj v), x w) := by
  simp [resid, Lα_mulVec_apply]

theorem sum_Lα_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) :
    ∑ v, (Lα G α *ᵥ x) v = α * ∑ v, deg G v * x v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  rw [← Finset.sum_mul, Lα_colsum]; ring

theorem mass_identity (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α : ℝ) (hα0 : 0 < α)
    (x : V → ℝ) : ∑ v, deg G v * x v + ∑ v, resid G α s x v = 1 := by
  have : ∑ v, resid G α s x v = 1 - α⁻¹ * ∑ v, (Lα G α *ᵥ x) v := by
    simp [resid, Finset.sum_sub_distrib, e, Finset.mul_sum]
  rw [this, sum_Lα_mulVec]; field_simp; ring

theorem resid_outside (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α : ℝ) (x : V → ℝ)
    (S : Finset V) (hx : ∀ v ∉ S, x v = 0) (hs : s ∈ S) (v : V) (hv : v ∉ S) :
    resid G α s x v = (1 - α) / α * ∑ u ∈ S.filter (G.Adj v), x u := by
  rw [resid_apply, hx v hv]
  have hsv : s ≠ v := fun h => hv (h ▸ hs)
  have he : e s v = 0 := by simp [e, Pi.single_apply, hsv.symm]
  have hsum : ∑ w ∈ univ.filter (G.Adj v), x w = ∑ u ∈ S.filter (G.Adj v), x u := by
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro w _ hw; simp [hx w hw]
  rw [he, hsum]; ring

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_nbr_ge (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) (v : V) (m : ℝ)
    (hm : ∀ w, m ≤ y w) : deg G v * m ≤ ∑ w ∈ univ.filter (G.Adj v), y w := by
  have hc : ((univ.filter (G.Adj v)).card : ℝ) = deg G v := by
    simp [deg, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun w _ => hm w

/-- Restricted minimum principle for `L_α`. -/
theorem Lα_minp (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (y : V → ℝ) (hy0 : ∀ v ∉ S, y v = 0)
    (hpos : ∀ v ∈ S, 0 ≤ (Lα G α *ᵥ y) v) : ∀ v, 0 ≤ y v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ y ⟨i0, Finset.mem_univ _⟩
  have hyv : y v < 0 := lt_of_le_of_lt (hv i0 (Finset.mem_univ _)) hi0
  have hvS : v ∈ S := by
    by_contra h; rw [hy0 v h] at hyv; exact lt_irrefl _ hyv
  have h1 := hpos v hvS
  rw [Lα_mulVec_apply] at h1
  have h2 := sum_nbr_ge G y v (y v) (fun w => hv w (Finset.mem_univ _))
  have hd := deg_pos G hG v
  have : 0 < 1 - α := by linarith
  nlinarith [mul_neg_of_pos_of_neg hd hyv]

theorem Lα_minp_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (y z : V → ℝ) (hy0 : ∀ v ∉ S, y v = 0)
    (hz0 : ∀ v ∉ S, z v = 0) (h : ∀ v ∈ S, (Lα G α *ᵥ y) v = (Lα G α *ᵥ z) v) : y = z := by
  have a := Lα_minp G hG α hα0 hα1 S (y - z) (fun v hv => by simp [hy0 v hv, hz0 v hv])
    (fun v hv => by rw [Matrix.mulVec_sub]; simp [h v hv])
  have b := Lα_minp G hG α hα0 hα1 S (z - y) (fun v hv => by simp [hy0 v hv, hz0 v hv])
    (fun v hv => by rw [Matrix.mulVec_sub]; simp [h v hv])
  funext v; have := a v; have := b v; simp only [Pi.sub_apply] at *; linarith

theorem ext_zero (S : Finset V) (z : S → ℝ) (v : V) (hv : v ∉ S) : ext S z v = 0 := by
  simp [ext, hv]

theorem ext_mem (S : Finset V) (z : S → ℝ) (v : S) : ext S z v = z v := by
  simp [ext, v.2]

theorem sum_ext (S : Finset V) (f : V → ℝ) (z : S → ℝ) :
    ∑ w, f w * ext S z w = ∑ w : S, f w * z w := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => by rw [ext_zero S z w hw, mul_zero])]
  rw [← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl; intro w _; rw [ext_mem]

theorem Lα_ext (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (S : Finset V) (z : S → ℝ)
    (v : S) : (Lα G α *ᵥ ext S z) v = (LαS G α S *ᵥ z) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ext]; rfl

theorem LαS_isUnit_det (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) : IsUnit (LαS G α S).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro z1 z2 h
  have := Lα_minp_eq G hG α hα0 hα1 S (ext S z1) (ext S z2) (ext_zero S z1) (ext_zero S z2)
    (fun v hv => by rw [Lα_ext G α S z1 ⟨v, hv⟩, Lα_ext G α S z2 ⟨v, hv⟩, h])
  funext v; have h2 := congrFun this v; rwa [ext_mem, ext_mem] at h2

theorem xS_zero (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α lam : ℝ) (S : Finset V)
    (v : V) (hv : v ∉ S) : xS G s α lam S v = 0 := ext_zero S _ v hv

theorem xS_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (v : V) (hv : v ∈ S) :
    (Lα G α *ᵥ xS G s α lam S) v = α * (e s v - lam * deg G v) := by
  rw [xS, Lα_ext G α S _ ⟨v, hv⟩, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (LαS_isUnit_det G hG α hα0 hα1 S), Matrix.one_mulVec]
  simp [bvec]

theorem xS_unique (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (y : V → ℝ) (hy0 : ∀ v ∉ S, y v = 0)
    (hy : ∀ v ∈ S, (Lα G α *ᵥ y) v = α * (e s v - lam * deg G v)) : y = xS G s α lam S :=
  Lα_minp_eq G hG α hα0 hα1 S y _ hy0 (xS_zero G s α lam S)
    (fun v hv => by rw [hy v hv, xS_eq G hG s α lam hα0 hα1 S v hv])

theorem resid_eq_of_Lα (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α : ℝ) (hα0 : 0 < α)
    (x : V → ℝ) (v : V) : (Lα G α *ᵥ x) v = α * (e s v - resid G α s x v) := by
  simp only [resid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring

theorem resid_xS (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (v : V) (hv : v ∈ S) :
    resid G α s (xS G s α lam S) v = lam * deg G v := by
  have h1 := xS_eq G hG s α lam hα0 hα1 S v hv
  rw [resid_eq_of_Lα G s α hα0] at h1
  have := mul_left_cancel₀ hα0.ne' h1
  linarith

/-- Lemma 5.1 (monotonicity). -/
theorem mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolated G) (s : V) (α lam : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (S T : Finset V) (hs : s ∈ S) (hT : T ⊆ bdry G S)
    (hr : ∀ v ∈ T, lam * deg G v < resid G α s (xS G s α lam S) v) :
    (∀ v, xS G s α lam S v ≤ xS G s α lam (S ∪ T) v) ∧
      ∀ v ∈ T, α / deg G v * (resid G α s (xS G s α lam S) v - lam * deg G v) ≤
        xS G s α lam (S ∪ T) v := by
  set x1 := xS G s α lam S
  set x2 := xS G s α lam (S ∪ T)
  have hTS : ∀ v ∈ T, v ∉ S := by
    intro v hv; have := hT hv; simp [bdry] at this; exact this.1
  -- L(x2 - x1) on S ∪ T
  have hL : ∀ v ∈ S ∪ T, (Lα G α *ᵥ (x2 - x1)) v = α * (resid G α s x1 v - lam * deg G v) := by
    intro v hv
    rw [Matrix.mulVec_sub, Pi.sub_apply, xS_eq G hG s α lam hα0 hα1 _ v hv,
      resid_eq_of_Lα G s α hα0 x1 v]; ring
  have hnn := Lα_minp G hG α hα0 hα1 (S ∪ T) (x2 - x1)
    (fun v hv => by
      simp only [Pi.sub_apply, x1, x2]
      rw [xS_zero G s α lam _ v hv, xS_zero G s α lam S v (fun h => hv (Finset.mem_union_left _ h))]
      simp)
    (fun v hv => by
      rw [hL v hv]
      rcases Finset.mem_union.mp hv with h | h
      · rw [resid_xS G hG s α lam hα0 hα1 S v h]; simp
      · exact mul_nonneg hα0.le (by linarith [hr v h]))
  refine ⟨fun v => by have := hnn v; simp only [Pi.sub_apply] at this; linarith, fun v hv => ?_⟩
  have h1 := hL v (Finset.mem_union_right _ hv)
  rw [Lα_mulVec_apply] at h1
  have h2 := sum_nbr_ge G (x2 - x1) v 0 hnn
  have hx1v : x1 v = 0 := xS_zero G s α lam S v (hTS v hv)
  simp only [Pi.sub_apply, hx1v, sub_zero, mul_zero] at h1 h2
  have hd := deg_pos G hG v
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have : 0 ≤ 1 - α := by linarith
  nlinarith [mul_nonneg this h2]

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deg_ge_one (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (v : V) :
    1 ≤ deg G v := by
  unfold deg; exact_mod_cast hG v

theorem Lα_decomp (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Lα G α = α • G.degMatrix ℝ + (1 - α) • G.lapMatrix ℝ := by
  have : degM G = G.degMatrix ℝ := by
    ext i j; simp [degM, SimpleGraph.degMatrix, Matrix.diagonal_apply, deg]
  rw [Lα, adjM, this, SimpleGraph.lapMatrix]
  module

theorem quad_lower (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα1 : α < 1) (x : V → ℝ) :
    α * ∑ v, deg G v * x v ^ 2 ≤ x ⬝ᵥ (Lα G α *ᵥ x) := by
  rw [Lα_decomp, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, SimpleGraph.dotProduct_mulVec_degMatrix]
  have h := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
  rw [Matrix.toLinearMap₂'_apply'] at h
  have hl : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [h]; positivity
  have : ∑ i, (G.degree i : ℝ) * x i * x i = ∑ v, deg G v * x v ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; simp [deg]; ring
  rw [this, smul_eq_mul, smul_eq_mul]
  have : 0 ≤ 1 - α := by linarith
  nlinarith [mul_nonneg this hl]

theorem quad_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (x : V → ℝ) : 0 ≤ x ⬝ᵥ (Lα G α *ᵥ x) := by
  refine le_trans ?_ (quad_lower G α hα1 x)
  apply mul_nonneg hα0.le
  exact Finset.sum_nonneg fun v _ => mul_nonneg (deg_pos G hG v).le (sq_nonneg _)

theorem ext_restr (S : Finset V) (z : V → ℝ) (hz : ∀ v ∉ S, z v = 0) : ext S (restr S z) = z := by
  funext v; by_cases hv : v ∈ S
  · simp [ext, restr, hv]
  · simp [ext, hv, hz v hv]

theorem restr_xS (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α lam : ℝ) (S : Finset V) :
    restr S (xS G s α lam S) = (LαS G α S)⁻¹ *ᵥ bvec G s α lam S := by
  funext v; simp [restr, xS, ext_mem]

theorem quadS (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (S : Finset V) (z : V → ℝ)
    (hz : ∀ v ∉ S, z v = 0) :
    restr S z ⬝ᵥ (LαS G α S *ᵥ restr S z) = z ⬝ᵥ (Lα G α *ᵥ z) := by
  have h1 : ∀ v : S, (LαS G α S *ᵥ restr S z) v = (Lα G α *ᵥ z) v := by
    intro v; rw [← Lα_ext, ext_restr S z hz]
  simp only [dotProduct, h1]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => by rw [hz w hw, zero_mul])]
  rw [← Finset.sum_coe_sort S]; rfl

theorem resid_sub (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (s : V) (a b : V → ℝ) (v : V) :
    resid G α s a v - resid G α s b v = -(α⁻¹ * (Lα G α *ᵥ (a - b)) v) := by
  simp only [resid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring

theorem resid_nonneg_xS (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) (S : Finset V) (hs : s ∈ S)
    (x : V → ℝ) (hx0 : ∀ v ∉ S, x v = 0) (hx : ∀ v, 0 ≤ x v)
    (hrS : ∀ v ∈ S, 0 ≤ resid G α s x v) : ∀ v, 0 ≤ resid G α s x v := by
  intro v
  by_cases hv : v ∈ S
  · exact hrS v hv
  · rw [resid_outside G s α x S hx0 hs v hv]
    apply mul_nonneg (div_nonneg (by linarith) hα0.le)
    exact Finset.sum_nonneg fun u _ => hx u

theorem xS_s_le (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) (S : Finset V) (hs : s ∈ S)
    (hx : ∀ v, 0 ≤ xS G s α lam S v) : ∑ v, deg G v * xS G s α lam S v ≤ 1 := by
  have hm := mass_identity G s α hα0 (xS G s α lam S)
  have hr := resid_nonneg_xS G hG s α lam hα0 hα1 hlam S hs _ (xS_zero G s α lam S) hx
    (fun v hv => by rw [resid_xS G hG s α lam hα0 hα1 S v hv]; exact mul_nonneg hlam (deg_pos G hG v).le)
  have := Finset.sum_nonneg fun v (_ : v ∈ univ) => hr v
  linarith

theorem quad_xS (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) :
    xS G s α lam S ⬝ᵥ (Lα G α *ᵥ xS G s α lam S) =
      α * xS G s α lam S s - α * lam * ∑ v, deg G v * xS G s α lam S v := by
  have : ∀ v, xS G s α lam S v * (Lα G α *ᵥ xS G s α lam S) v =
      xS G s α lam S v * (α * (e s v - lam * deg G v)) := by
    intro v; by_cases hv : v ∈ S
    · rw [xS_eq G hG s α lam hα0 hα1 S v hv]
    · rw [xS_zero G s α lam S v hv]; simp
  simp only [dotProduct, this]
  simp only [mul_sub, Finset.sum_sub_distrib, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1 <;> [ring; (apply Finset.sum_congr rfl; intro v _; ring)]

theorem quad_xS_le (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) (S : Finset V) (hs : s ∈ S)
    (hx : ∀ v, 0 ≤ xS G s α lam S v) :
    xS G s α lam S ⬝ᵥ (Lα G α *ᵥ xS G s α lam S) ≤ α := by
  rw [quad_xS G hG s α lam hα0 hα1 S]
  have h1 := xS_s_le G hG s α lam hα0 hα1 hlam S hs hx
  have h2 : deg G s * xS G s α lam S s ≤ ∑ v, deg G v * xS G s α lam S v :=
    Finset.single_le_sum (f := fun v => deg G v * xS G s α lam S v)
      (fun v _ => mul_nonneg (deg_pos G hG v).le (hx v)) (Finset.mem_univ s)
  have h3 := deg_ge_one G hG s
  have h4 : 0 ≤ ∑ v, deg G v * xS G s α lam S v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (deg_pos G hG v).le (hx v)
  have h5 := hx s
  have : xS G s α lam S s ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hα0.le hlam) h4]

/-- Pointwise bound from an energy bound. -/
theorem pt_of_energy (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (z : V → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hz : z ⬝ᵥ (Lα G α *ᵥ z) ≤ μ ^ 2 * α) (v : V) : |z v| ≤ μ := by
  have h1 := quad_lower G α hα1 z
  have h2 : deg G v * z v ^ 2 ≤ ∑ w, deg G w * z w ^ 2 :=
    Finset.single_le_sum (f := fun w => deg G w * z w ^ 2)
      (fun w _ => mul_nonneg (deg_pos G hG w).le (sq_nonneg _)) (Finset.mem_univ v)
  have h3 := deg_ge_one G hG v
  have h4 : z v ^ 2 ≤ μ ^ 2 := by
    have : α * (deg G v * z v ^ 2) ≤ α * μ ^ 2 := by nlinarith
    have h5 : deg G v * z v ^ 2 ≤ μ ^ 2 := le_of_mul_le_mul_left this hα0
    nlinarith [sq_nonneg (z v)]
  exact abs_le_of_sq_le_sq' h4 hμ |>.elim (fun a b => abs_le.mpr ⟨a, b⟩)

theorem Lα_pt_bound (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (z : V → ℝ) (μ : ℝ) (hz : ∀ v, |z v| ≤ μ) (v : V) :
    |(Lα G α *ᵥ z) v| ≤ 2 * deg G v * μ := by
  rw [Lα_mulVec_apply]
  have hc : ((univ.filter (G.Adj v)).card : ℝ) = deg G v := by
    simp [deg, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have h1 : |∑ w ∈ univ.filter (G.Adj v), z w| ≤ deg G v * μ := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w _ => hz w
  have hd : 0 ≤ deg G v := by unfold deg; positivity
  have h2 : |deg G v * z v| ≤ deg G v * μ := by rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_left (hz v) hd
  have h3 : |(1 - α) * ∑ w ∈ univ.filter (G.Adj v), z w| ≤ deg G v * μ := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have := abs_nonneg (∑ w ∈ univ.filter (G.Adj v), z w)
    nlinarith
  calc |deg G v * z v - (1 - α) * ∑ w ∈ univ.filter (G.Adj v), z w|
      ≤ |deg G v * z v| + |(1 - α) * ∑ w ∈ univ.filter (G.Adj v), z w| := abs_sub _ _
    _ ≤ 2 * deg G v * μ := by linarith

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem params_facts {G : SimpleGraph V} [DecidableRel G.Adj] (hG : NoIsolated G) {s : V}
    {α lam η κ : ℝ} (hP : Params G s α lam η κ) : η < 1 ∧ κ < η ∧ lam < 1 := by
  have h1 := deg_ge_one G hG s
  have := hP.nontrivial; have := hP.lam_pos; have := hP.eta_pos; have := hP.kappa_le
  have := hP.alpha_pos; have := hP.alpha_lt_one
  have hη : η < 1 := by nlinarith
  refine ⟨hη, ?_, by nlinarith⟩
  have : 0.4 * α * η ^ 2 < η := by nlinarith
  linarith

/-- Lemma 5.2 in uniform form: `|x̃ − x^(S)| ≤ µ` entrywise and `|r̃ − r(x^(S))| ≤ 2µd/α`. -/
theorem solve_err (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolated G) (s : V) (α lam η κ : ℝ) (hP : Params G s α lam η κ)
    (S : Finset V) (hs : s ∈ S) (hx : ∀ v, 0 ≤ xS G s α lam S v)
    (xt : V → ℝ) (hxt : ∀ v ∉ S, xt v = 0) (hsolve : SolveGood G s α lam κ S xt) :
    (∀ v, |xt v - xS G s α lam S v| ≤ mu α lam κ) ∧
    (∀ v, |resid G α s xt v - resid G α s (xS G s α lam S) v| ≤ 0.02 * min lam κ * deg G v) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  set x := xS G s α lam S
  set z := xt - x
  have hz0 : ∀ v ∉ S, z v = 0 := fun v hv => by
    simp [z, hxt v hv, x, xS_zero G s α lam S v hv]
  have hμ : 0 ≤ mu α lam κ := by
    unfold mu; have h1 := hP.lam_pos; have h2 := hP.kappa_pos
    exact mul_nonneg (by linarith) (le_min h1.le h2.le)
  -- energy bound
  have hE : z ⬝ᵥ (Lα G α *ᵥ z) ≤ mu α lam κ ^ 2 * α := by
    unfold SolveGood enorm at hsolve
    rw [← restr_xS, show restr S xt - restr S x = restr S z from rfl, quadS G α S z hz0,
      quadS G α S x (xS_zero G s α lam S)] at hsolve
    have q1 := quad_nonneg G hG α hα0 hα1 z
    have q2 := quad_nonneg G hG α hα0 hα1 x
    have q3 := quad_xS_le G hG s α lam hα0 hα1 hP.lam_pos.le S hs hx
    have h2 := Real.sqrt_le_sqrt (le_of_lt (lt_of_le_of_lt q3 (lt_add_one α)))
    have hsq : z ⬝ᵥ (Lα G α *ᵥ z) ≤ (mu α lam κ * Real.sqrt (x ⬝ᵥ (Lα G α *ᵥ x))) ^ 2 := by
      rw [← Real.sq_sqrt q1]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsolve 2
    rw [mul_pow, Real.sq_sqrt q2] at hsq
    nlinarith [sq_nonneg (mu α lam κ)]
  have hpt := pt_of_energy G hG α hα0 hα1 z (mu α lam κ) hμ hE
  refine ⟨hpt, fun v => ?_⟩
  rw [resid_sub, abs_neg, abs_mul, abs_inv, abs_of_pos hα0]
  have := Lα_pt_bound G α hα0 hα1 z (mu α lam κ) hpt v
  rw [inv_mul_le_iff₀ hα0]
  unfold mu at this
  have hd := deg_pos G hG v
  nlinarith [mul_pos hα0 hd, min_le_left lam κ]

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem resid_far (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α : ℝ) (x : V → ℝ)
    (S : Finset V) (hx : ∀ v ∉ S, x v = 0) (hs : s ∈ S) (v : V) (hv : v ∉ S) (hb : v ∉ bdry G S) :
    resid G α s x v = 0 := by
  rw [resid_outside G s α x S hx hs v hv]
  have : S.filter (G.Adj v) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu hadj
    apply hb
    simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, u, hu, hadj⟩
  rw [this]; simp

theorem xS_single (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    xS G s α lam {s} = Pi.single s (α * (1 - lam * deg G s) / deg G s) := by
  symm
  apply xS_unique G hG s α lam hα0 hα1
  · intro v hv; simp at hv; simp [Pi.single_apply, hv]
  · intro v hv
    simp at hv; subst hv
    rw [Lα_mulVec_apply]
    have : ∑ w ∈ univ.filter (G.Adj v), (Pi.single v (α * (1 - lam * deg G v) / deg G v) : V → ℝ) w
        = 0 := by
      apply Finset.sum_eq_zero; intro w hw
      simp at hw
      simp [Pi.single_apply, (G.ne_of_adj hw).symm]
    rw [this]
    have hd := deg_pos G hG v
    simp [e]; field_simp

/-- The basic invariants of a good trajectory. -/
theorem traj_basic (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) :
    ∀ i ≤ N, s ∈ S i ∧ (∀ v, 0 ≤ exactX G s α lam S i v) ∧
      (∀ v ∈ S i, 0.9 * α * κ < exactX G s α lam S i v) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  obtain ⟨hη1, hκη, -⟩ := params_facts hG hP
  intro i
  induction i with
  | zero =>
    intro _
    have hS0 := hT.start
    have hx0 : exactX G s α lam S 0 = Pi.single s (α * (1 - lam * deg G s) / deg G s) := by
      unfold exactX; rw [hS0]; exact xS_single G hG s α lam hα0 hα1
    have hd := deg_pos G hG s
    have hc : 0.9 * α * κ < α * (1 - lam * deg G s) / deg G s := by
      rw [lt_div_iff₀ hd]
      have h1 := hP.nontrivial
      have h2 := deg_ge_one G hG s
      have : 0.9 * κ * deg G s < η * deg G s := by nlinarith [hP.kappa_pos]
      nlinarith
    refine ⟨by rw [hS0]; simp, fun v => ?_, fun v hv => ?_⟩
    · rw [hx0]; simp only [Pi.single_apply]; split_ifs
      · linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 0.9) hα0) hP.kappa_pos]
      · rfl
    · rw [hS0] at hv; simp at hv; subst hv; rw [hx0]; simp; exact hc
  | succ i ih =>
    intro hi
    obtain ⟨hs, hx, hxk⟩ := ih (by omega)
    have hlt : i < N := by omega
    have hnext := hT.next i hlt
    obtain ⟨-, herr⟩ := solve_err G hG s α lam η κ hP (S i) hs hx (xt i) (hT.supp_sub i hlt.le)
      (hT.solve i hlt.le)
    set Ti := (bdry G (S i)).filter fun v => (lam + κ) * deg G v < resid G α s (xt i) v
    have hexp : S (i + 1) = S i ∪ Ti := by rw [hnext]; rfl
    have hTi : ∀ v ∈ Ti, (lam + 0.9 * κ) * deg G v < resid G α s (exactX G s α lam S i) v := by
      intro v hv
      simp only [Ti, Finset.mem_filter] at hv
      have := herr v
      have hd := deg_pos G hG v
      have hm := min_le_right lam κ
      rw [abs_le] at this
      unfold exactX
      nlinarith [mul_le_mul_of_nonneg_right hm hd.le]
    have hmono := mono G hG s α lam hα0 hα1 (S i) Ti hs (Finset.filter_subset _ _)
      (fun v hv => by
        have := hTi v hv; unfold exactX at this; have hd := deg_pos G hG v; nlinarith [hP.kappa_pos])
    refine ⟨by rw [hexp]; exact Finset.mem_union_left _ hs, fun v => ?_, fun v hv => ?_⟩
    · unfold exactX; rw [hexp]; exact le_trans (hx v) (hmono.1 v)
    · unfold exactX; rw [hexp]
      rw [hexp] at hv
      rcases Finset.mem_union.mp hv with h | h
      · exact lt_of_lt_of_le (hxk v h) (hmono.1 v)
      · refine lt_of_lt_of_le ?_ (hmono.2 v h)
        have := hTi v h
        have hd := deg_pos G hG v
        rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
        unfold exactX at this
        nlinarith

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem traj_err (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i ≤ N) :
    (∀ v, |xt i v - exactX G s α lam S i v| ≤ mu α lam κ) ∧
    (∀ v, |resid G α s (xt i) v - exactR G s α lam S i v| ≤ 0.02 * min lam κ * deg G v) := by
  obtain ⟨hs, hx, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT i hi
  exact solve_err G hG s α lam η κ hP (S i) hs hx (xt i) (hT.supp_sub i hi) (hT.solve i hi)

theorem exactR_on (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (S : ℕ → Finset V) (i : ℕ) (v : V) (hv : v ∈ S i) :
    exactR G s α lam S i v = lam * deg G v :=
  resid_xS G hG s α lam hP.alpha_pos hP.alpha_lt_one (S i) v hv

theorem exactX_zero (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α lam : ℝ)
    (S : ℕ → Finset V) (i : ℕ) (v : V) (hv : v ∉ S i) : exactX G s α lam S i v = 0 :=
  xS_zero G s α lam (S i) v hv

theorem exactR_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i ≤ N) : ∀ v, 0 ≤ exactR G s α lam S i v := by
  obtain ⟨hs, hx, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT i hi
  exact resid_nonneg_xS G hG s α lam hP.alpha_pos hP.alpha_lt_one hP.lam_pos.le (S i) hs _
    (xS_zero G s α lam (S i)) hx (fun v hv => by
      unfold exactX
      rw [resid_xS G hG s α lam hP.alpha_pos hP.alpha_lt_one (S i) v hv]
      exact mul_nonneg hP.lam_pos.le (deg_pos G hG v).le)

theorem traj_step (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i < N) :
    S i ⊆ S (i + 1) ∧ S (i + 1) \ S i ⊆ bdry G (S i) ∧
    (∀ v, exactX G s α lam S i v ≤ exactX G s α lam S (i + 1) v) ∧
    (∀ v ∈ S (i + 1) \ S i, (lam + 0.9 * κ) * deg G v < exactR G s α lam S i v) ∧
    (∀ v ∈ S (i + 1) \ S i, α / deg G v * (exactR G s α lam S i v - lam * deg G v) ≤
        exactX G s α lam S (i + 1) v) ∧
    (∀ v ∉ S (i + 1), exactR G s α lam S i v ≤ (lam + 1.1 * κ) * deg G v) ∧
    (∃ v, v ∈ S (i + 1) \ S i ∧ (lam + η - 0.02 * κ) * deg G v < exactR G s α lam S i v) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  obtain ⟨hη1, hκη, -⟩ := params_facts hG hP
  obtain ⟨hs, hx, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT i hi.le
  obtain ⟨-, herr⟩ := traj_err G hG s α lam η κ hP N S xt hT i hi.le
  set Ti := (bdry G (S i)).filter fun v => (lam + κ) * deg G v < resid G α s (xt i) v
  have hexp : S (i + 1) = S i ∪ Ti := by rw [hT.next i hi]; rfl
  have hTS : ∀ v ∈ Ti, v ∉ S i := by
    intro v hv; simp only [Ti, Finset.mem_filter, bdry, Finset.mem_univ, true_and] at hv; exact hv.1.1
  have hdiff : S (i + 1) \ S i = Ti := by
    rw [hexp]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩; · exact absurd h1 h2
      · exact h1
    · intro h; exact ⟨Or.inr h, hTS v h⟩
  have hm := min_le_right lam κ
  have hTi : ∀ v ∈ Ti, (lam + 0.9 * κ) * deg G v < exactR G s α lam S i v := by
    intro v hv
    simp only [Ti, Finset.mem_filter] at hv
    have := herr v
    have hd := deg_pos G hG v
    rw [abs_le] at this
    nlinarith [mul_le_mul_of_nonneg_right hm hd.le]
  have hmono := mono G hG s α lam hα0 hα1 (S i) Ti hs (Finset.filter_subset _ _)
    (fun v hv => by have := hTi v hv; unfold exactR exactX at this; have hd := deg_pos G hG v; nlinarith [hP.kappa_pos])
  refine ⟨by rw [hexp]; exact Finset.subset_union_left, by rw [hdiff]; exact Finset.filter_subset _ _,
    fun v => ?_, by rw [hdiff]; exact hTi, ?_, fun v hv => ?_, ?_⟩
  · unfold exactX; rw [hexp]; exact hmono.1 v
  · rw [hdiff]; intro v hv; unfold exactX exactR; rw [hexp]; exact hmono.2 v hv
  · have hvS : v ∉ S i := fun h => hv (by rw [hexp]; exact Finset.mem_union_left _ h)
    by_cases hb : v ∈ bdry G (S i)
    · have hnT : ¬ (lam + κ) * deg G v < resid G α s (xt i) v := by
        intro h; apply hv; rw [hexp]; apply Finset.mem_union_right
        simp only [Ti, Finset.mem_filter]; exact ⟨hb, h⟩
      push Not at hnT
      have := herr v
      have hd := deg_pos G hG v
      rw [abs_le] at this
      nlinarith [mul_le_mul_of_nonneg_right hm hd.le, hP.kappa_pos]
    · unfold exactR exactX
      rw [resid_far G s α _ (S i) (xS_zero G s α lam (S i)) hs v hvS hb]
      have hd := deg_pos G hG v
      nlinarith [hP.kappa_pos, hP.lam_pos]
  · have hns := hT.no_stop i hi
    unfold StopRule at hns; push Not at hns
    obtain ⟨v, hvb, hv⟩ := hns
    have hd := deg_pos G hG v
    have hvT : v ∈ Ti := by
      simp only [Ti, Finset.mem_filter]; exact ⟨hvb, by nlinarith [hP.kappa_pos]⟩
    refine ⟨v, by rw [hdiff]; exact hvT, ?_⟩
    have := herr v
    rw [abs_le] at this
    nlinarith [mul_le_mul_of_nonneg_right hm hd.le]

theorem traj_mono (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    S a ⊆ S b ∧ ∀ v, exactX G s α lam S a v ≤ exactX G s α lam S b v := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨subset_refl _, fun v => le_refl _⟩
  | succ b hab ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, -, h4, -⟩ := traj_step G hG s α lam η κ hP N S xt hT b (by omega)
    exact ⟨h1.trans h3, fun v => (h2 v).trans (h4 v)⟩

theorem traj_card (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) : ∀ i ≤ N, i + 1 ≤ (S i).card := by
  intro i
  induction i with
  | zero => intro _; rw [hT.start]; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    obtain ⟨hsub, -, -, -, -, -, ⟨v, hv, -⟩⟩ := traj_step G hG s α lam η κ hP N S xt hT i (by omega)
    have : (S i).card < (S (i + 1)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨v, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
    omega

theorem traj_vol (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i ≤ N) : vol G (S i) ≤ 1 / lam := by
  have hα0 := hP.alpha_pos
  obtain ⟨hs, hx, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT i hi
  have hr := exactR_nonneg G hG s α lam η κ hP N S xt hT i hi
  have hm := mass_identity G s α hα0 (exactX G s α lam S i)
  have h1 : 0 ≤ ∑ v, deg G v * exactX G s α lam S i v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (deg_pos G hG v).le (hx v)
  have h2 : ∑ v ∈ S i, resid G α s (exactX G s α lam S i) v ≤ ∑ v, resid G α s (exactX G s α lam S i) v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hr v)
  have h3 : ∑ v ∈ S i, resid G α s (exactX G s α lam S i) v = lam * vol G (S i) := by
    rw [vol, Finset.mul_sum]; apply Finset.sum_congr rfl; intro v hv
    exact exactR_on G hG s α lam η κ hP S i v hv
  rw [le_div_iff₀ hP.lam_pos]
  linarith

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Lα_dot_symm (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (x y : V → ℝ) :
    x ⬝ᵥ (Lα G α *ᵥ y) = y ⬝ᵥ (Lα G α *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Lα_symm, dotProduct_comm]

theorem cross_xS (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S S' : Finset V) (h : S ⊆ S') :
    xS G s α lam S ⬝ᵥ (Lα G α *ᵥ xS G s α lam S') = xS G s α lam S ⬝ᵥ (Lα G α *ᵥ xS G s α lam S) := by
  simp only [dotProduct]
  apply Finset.sum_congr rfl; intro v _
  by_cases hv : v ∈ S
  · rw [xS_eq G hG s α lam hα0 hα1 S' v (h hv), xS_eq G hG s α lam hα0 hα1 S v hv]
  · rw [xS_zero G s α lam S v hv]; simp

theorem psi_xS (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : Finset V) (hx : ∀ v, 0 ≤ xS G s α lam S v) :
    psi G s α lam (xS G s α lam S) = -(1 / 2) * (xS G s α lam S ⬝ᵥ (Lα G α *ᵥ xS G s α lam S)) := by
  rw [psi, quad_xS G hG s α lam hα0 hα1 S]
  have : ∑ v, deg G v * |xS G s α lam S v| = ∑ v, deg G v * xS G s α lam S v := by
    apply Finset.sum_congr rfl; intro v _; rw [abs_of_nonneg (hx v)]
  rw [this]; ring

/-- `∆ψ(a,b) = ½(x_b−x_a)ᵀL(x_b−x_a)` for `S_a ⊆ S_b`, nonnegative states. -/
theorem dpsi_quad (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (S : ℕ → Finset V) (a b : ℕ) (hS : S a ⊆ S b)
    (ha : ∀ v, 0 ≤ exactX G s α lam S a v) (hb : ∀ v, 0 ≤ exactX G s α lam S b v) :
    dPsi G s α lam S a b = (1 / 2) * ((exactX G s α lam S b - exactX G s α lam S a) ⬝ᵥ
      (Lα G α *ᵥ (exactX G s α lam S b - exactX G s α lam S a))) := by
  unfold dPsi exactX at *
  rw [psi_xS G hG s α lam hα0 hα1 _ ha, psi_xS G hG s α lam hα0 hα1 _ hb]
  have hc := cross_xS G hG s α lam hα0 hα1 (S a) (S b) hS
  have hsym := Lα_dot_symm G α (xS G s α lam (S b)) (xS G s α lam (S a))
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

theorem dot_resid (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 < α) (s : V)
    (xa xb : V → ℝ) :
    -(1 / 2) * α * ∑ v, (xb v - xa v) * (resid G α s xb v - resid G α s xa v) =
      (1 / 2) * ((xb - xa) ⬝ᵥ (Lα G α *ᵥ (xb - xa))) := by
  simp only [resid_sub, dotProduct, Pi.sub_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  field_simp

/-- General orthogonality: `(x_q − x_p) ⟂ (r_l − r_k)` when `p ≤ q ≤ k ≤ l` (as sets). -/
theorem orth_gen (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V) (α lam : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (Sp Sq Sk Sl : Finset V) (hpq : Sp ⊆ Sq) (hqk : Sq ⊆ Sk)
    (hkl : Sk ⊆ Sl) :
    ∑ v, (xS G s α lam Sq v - xS G s α lam Sp v) *
      (resid G α s (xS G s α lam Sl) v - resid G α s (xS G s α lam Sk) v) = 0 := by
  apply Finset.sum_eq_zero; intro v _
  by_cases hv : v ∈ Sq
  · rw [resid_xS G hG s α lam hα0 hα1 _ v (hkl (hqk hv)), resid_xS G hG s α lam hα0 hα1 _ v (hqk hv)]
    ring
  · rw [xS_zero G s α lam _ v hv, xS_zero G s α lam _ v (fun h => hv (hpq h))]; ring

theorem orth_swap (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 < α) (s : V)
    (a b c d : V → ℝ) :
    ∑ v, (b v - a v) * (resid G α s d v - resid G α s c v) =
      ∑ v, (d v - c v) * (resid G α s b v - resid G α s a v) := by
  simp only [resid_sub]
  have h := Lα_dot_symm G α (b - a) (d - c)
  simp only [dotProduct, Pi.sub_apply] at h
  have e1 : ∑ v, (b v - a v) * -(α⁻¹ * (Lα G α *ᵥ (d - c)) v) =
      -α⁻¹ * ∑ v, (b v - a v) * (Lα G α *ᵥ (d - c)) v := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
  have e2 : ∑ v, (d v - c v) * -(α⁻¹ * (Lα G α *ᵥ (b - a)) v) =
      -α⁻¹ * ∑ v, (d v - c v) * (Lα G α *ᵥ (b - a)) v := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
  rw [e1, e2, h]

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem traj_dpsi (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    dPsi G s α lam S a b =
        -(1 / 2) * α * ∑ v, (exactX G s α lam S b v - exactX G s α lam S a v) *
          (exactR G s α lam S b v - exactR G s α lam S a v) ∧
    -(1 / 2) * α * ∑ v, (exactX G s α lam S b v - exactX G s α lam S a v) *
          (exactR G s α lam S b v - exactR G s α lam S a v) =
      (1 / 2) * ((exactX G s α lam S b - exactX G s α lam S a) ⬝ᵥ
          (Lα G α *ᵥ (exactX G s α lam S b - exactX G s α lam S a))) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  have h2 : -(1 / 2) * α * ∑ v, (exactX G s α lam S b v - exactX G s α lam S a v) *
          (exactR G s α lam S b v - exactR G s α lam S a v) =
      (1 / 2) * ((exactX G s α lam S b - exactX G s α lam S a) ⬝ᵥ
          (Lα G α *ᵥ (exactX G s α lam S b - exactX G s α lam S a))) :=
    dot_resid G α hα0 s (exactX G s α lam S a) (exactX G s α lam S b)
  refine ⟨?_, h2⟩
  rw [h2]
  exact dpsi_quad G hG s α lam hα0 hα1 S a b (traj_mono G hG s α lam η κ hP N S xt hT a b hab hb).1
    (traj_basic G hG s α lam η κ hP N S xt hT a (by omega)).2.1
    (traj_basic G hG s α lam η κ hP N S xt hT b hb).2.1

theorem traj_step_lower (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i < N) :
    (1 / 2) * α ^ 2 * ∑ v ∈ S (i + 1) \ S i,
        (exactR G s α lam S (i + 1) v - exactR G s α lam S i v) ^ 2 / deg G v ≤
      dPsi G s α lam S i (i + 1) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  obtain ⟨hsub, -, -, hT1, hT2, -, -⟩ := traj_step G hG s α lam η κ hP N S xt hT i hi
  rw [(traj_dpsi G hG s α lam η κ hP N S xt hT i (i + 1) (by omega) (by omega)).1]
  have hsplit : ∑ v, (exactX G s α lam S (i + 1) v - exactX G s α lam S i v) *
      (exactR G s α lam S (i + 1) v - exactR G s α lam S i v) =
      ∑ v ∈ S (i + 1) \ S i, (exactX G s α lam S (i + 1) v - exactX G s α lam S i v) *
      (exactR G s α lam S (i + 1) v - exactR G s α lam S i v) := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    simp only [Finset.mem_sdiff, not_and, not_not] at hv
    by_cases h1 : v ∈ S (i + 1)
    · have h2 := hv h1
      rw [exactR_on G hG s α lam η κ hP S (i + 1) v h1, exactR_on G hG s α lam η κ hP S i v h2]; ring
    · rw [exactX_zero G s α lam S (i + 1) v h1, exactX_zero G s α lam S i v (fun h => h1 (hsub h))]
      ring
  rw [hsplit, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hv' := Finset.mem_sdiff.mp hv
  have hd := deg_pos G hG v
  rw [exactR_on G hG s α lam η κ hP S (i + 1) v hv'.1, exactX_zero G s α lam S i v hv'.2]
  have h1 := hT2 v hv
  set g := exactR G s α lam S i v - lam * deg G v
  have hg : 0 < g := by have := hT1 v hv; simp only [g]; nlinarith [hP.kappa_pos]
  have h3 : α * g ≤ deg G v * exactX G s α lam S (i + 1) v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h1; linarith
  have e : (lam * deg G v - exactR G s α lam S i v) = -g := by simp only [g]; ring
  rw [e]
  rw [show (1 / 2 * α ^ 2 * ((-g) ^ 2 / deg G v)) = (1/2) * α * g * (α * g / deg G v) by
    field_simp]
  rw [show -(1 / 2) * α * ((exactX G s α lam S (i + 1) v - 0) * -g) =
    (1/2) * α * g * exactX G s α lam S (i + 1) v by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hd]; linarith

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Step A of Lemma 5.7: for every `j < a`, `∆ψ(a,b) ≤ ½α(∑_{T_j} u g_j + 1.1κ ∑ d u)`. -/
theorem block_stepA (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (j a b : ℕ) (hja : j < a) (hab : a ≤ b) (hb : b ≤ N) :
    dPsi G s α lam S a b ≤ (1 / 2) * α * (∑ v ∈ S (j + 1) \ S j,
        (exactX G s α lam S b v - exactX G s α lam S a v) * (exactR G s α lam S j v - lam * deg G v) +
      1.1 * κ * ∑ v, deg G v * (exactX G s α lam S b v - exactX G s α lam S a v)) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  set x := exactX G s α lam S
  set r := exactR G s α lam S
  set u : V → ℝ := fun v => x b v - x a v
  have hu : ∀ v, 0 ≤ u v := fun v => by
    have := (traj_mono G hG s α lam η κ hP N S xt hT a b hab hb).2 v; simp only [u]; linarith
  have hSja : S (j + 1) ⊆ S a := (traj_mono G hG s α lam η κ hP N S xt hT (j + 1) a hja (hab.trans hb) |>.1)
  have hSjj : S j ⊆ S (j + 1) := (traj_mono G hG s α lam η κ hP N S xt hT j (j + 1) (by omega) (by omega)).1
  have hSab : S a ⊆ S b := (traj_mono G hG s α lam η κ hP N S xt hT a b hab hb).1
  obtain ⟨-, -, -, -, -, h17, -⟩ := traj_step G hG s α lam η κ hP N S xt hT j (by omega)
  -- orthogonality
  have hQ : ∑ v, u v * (r a v - r j v) = 0 := by
    have h1 := orth_swap G α hα0 s (x a) (x b) (x j) (x a)
    have h2 := orth_gen G hG s α lam hα0 hα1 (S j) (S a) (S a) (S b)
      (hSjj.trans hSja) (subset_refl _) hSab
    simp only [u, r, exactR]
    rw [h1]; exact h2
  rw [(traj_dpsi G hG s α lam η κ hP N S xt hT a b hab hb).1]
  have hpt0 : ∀ v, -(u v * (r b v - r a v)) ≤
      (u v * (r a v - r j v) +
        (if v ∈ S (j + 1) \ S j then u v * (r j v - lam * deg G v) else 0) +
        1.1 * κ * (deg G v * u v)) := by
    intro v
    have hd := deg_pos G hG v
    have huv := hu v
    have hk := hP.kappa_pos
    by_cases hvj : v ∈ S j
    · have e1 := exactR_on G hG s α lam η κ hP S b v (hSab (hSja (hSjj hvj)))
      have e2 := exactR_on G hG s α lam η κ hP S a v (hSja (hSjj hvj))
      have e3 := exactR_on G hG s α lam η κ hP S j v hvj
      have : v ∉ S (j + 1) \ S j := fun h => (Finset.mem_sdiff.mp h).2 hvj
      simp only [r] at *; rw [if_neg this, e1, e2, e3]
      nlinarith [mul_nonneg hd.le huv]
    · by_cases hvj1 : v ∈ S (j + 1)
      · have e1 := exactR_on G hG s α lam η κ hP S b v (hSab (hSja hvj1))
        have e2 := exactR_on G hG s α lam η κ hP S a v (hSja hvj1)
        have : v ∈ S (j + 1) \ S j := Finset.mem_sdiff.mpr ⟨hvj1, hvj⟩
        simp only [r] at *; rw [if_pos this, e1, e2]
        nlinarith [mul_nonneg hd.le huv]
      · have hc := h17 v hvj1
        have : v ∉ S (j + 1) \ S j := fun h => hvj1 (Finset.mem_sdiff.mp h).1
        simp only [r] at *; rw [if_neg this]
        by_cases hva : v ∈ S a
        · have e1 := exactR_on G hG s α lam η κ hP S b v (hSab hva)
          have e2 := exactR_on G hG s α lam η κ hP S a v hva
          rw [e1, e2]
          nlinarith [mul_nonneg huv (by nlinarith : (0:ℝ) ≤ (lam + 1.1 * κ) * deg G v - exactR G s α lam S j v)]
        · by_cases hvb : v ∈ S b
          · have e1 := exactR_on G hG s α lam η κ hP S b v hvb
            rw [e1]
            nlinarith [mul_nonneg huv (by nlinarith : (0:ℝ) ≤ (lam + 1.1 * κ) * deg G v - exactR G s α lam S j v)]
          · have : u v = 0 := by
              simp only [u, x, exactX_zero G s α lam S b v hvb, exactX_zero G s α lam S a v hva]; ring
            rw [this]; simp
  have hpt : ∀ v, -(1 / 2) * α * (u v * (r b v - r a v)) ≤
      (1 / 2) * α * (u v * (r a v - r j v) +
        (if v ∈ S (j + 1) \ S j then u v * (r j v - lam * deg G v) else 0) +
        1.1 * κ * (deg G v * u v)) := by
    intro v
    have := mul_le_mul_of_nonneg_left (hpt0 v) (by positivity : (0:ℝ) ≤ 1 / 2 * α)
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ univ) => hpt v
  rw [← Finset.mul_sum] at hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hQ, ← Finset.mul_sum,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, zero_add] at hsum
  have hfil : (univ.filter fun v => v ∈ S (j + 1) \ S j) = S (j + 1) \ S j := by
    ext v; simp
  rw [hfil] at hsum
  have e : -(1 / 2) * α * ∑ v, (x b v - x a v) * (r b v - r a v) =
      -(1 / 2) * α * ∑ v, u v * (r b v - r a v) := rfl
  rw [e]; exact hsum

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dPsi_telescope (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (α lam : ℝ)
    (S : ℕ → Finset V) (c m : ℕ) :
    ∑ j ∈ Finset.Ico c (c + m), dPsi G s α lam S j (j + 1) = dPsi G s α lam S c (c + m) := by
  induction m with
  | zero => simp [dPsi]
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    simp only [dPsi]; ring

theorem disjoint_sum (S : ℕ → Finset V) (I : Finset ℕ)
    (hmono : ∀ j ∈ I, ∀ k ∈ I, j < k → S (j + 1) ⊆ S k)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ j ∈ I, ∑ v ∈ S (j + 1) \ S j, f v ≤ ∑ v, f v := by
  have h1 : ∀ j ∈ I, ∑ v ∈ S (j + 1) \ S j, f v = ∑ v, if v ∈ S (j + 1) \ S j then f v else 0 := by
    intro j _; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext v; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_le_sum; intro v _
  rw [← Finset.sum_filter]
  have hcard : (I.filter fun j => v ∈ S (j + 1) \ S j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hj hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hk.2.2 (hmono j hj.1 k hk.1 h hj.2.1)
    · exact hj.2.2 (hmono k hk.1 j hj.1 h hk.2.1)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((I.filter fun j => v ∈ S (j + 1) \ S j).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith [hf v]

theorem lemma57 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (a L : ℕ) (hLa : L ≤ a) (hL1 : 1 ≤ L) (haL : a + L ≤ N) :
    dPsi G s α lam S a (a + L) ≤
      1 / (α * (L : ℝ) ^ 2) * dPsi G s α lam S (a - L) a + 1.1 * α * κ := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  have hk := hP.kappa_pos
  set x := exactX G s α lam S
  set r := exactR G s α lam S
  set b := a + L
  set u : V → ℝ := fun v => x b v - x a v
  set X := dPsi G s α lam S a b
  set Y := dPsi G s α lam S (a - L) a
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hu : ∀ v, 0 ≤ u v := fun v => by
    have := (traj_mono G hG s α lam η κ hP N S xt hT a b (by omega) haL).2 v; simp only [u]; linarith
  -- Σ d u ≤ 1
  have hdu : ∑ v, deg G v * u v ≤ 1 := by
    obtain ⟨hsb, hxb, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT b haL
    obtain ⟨-, hxa, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT a (by omega)
    have := xS_s_le G hG s α lam hα0 hα1 hP.lam_pos.le (S b) hsb hxb
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) this
    exact mul_le_mul_of_nonneg_left (by have := hxa v; simp only [u, x, exactX] at *; linarith)
      (deg_pos G hG v).le
  -- step A for each j
  set I := Finset.Ico (a - L) a
  have hIcard : (I.card : ℝ) = L := by
    simp only [I, Nat.card_Ico]; rw [show a - (a - L) = L by omega]
  set g : ℕ → V → ℝ := fun j v => r j v - lam * deg G v
  have hA : ∀ j ∈ I, X ≤ (1 / 2) * α * ∑ v ∈ S (j + 1) \ S j, u v * g j v + 0.55 * α * κ := by
    intro j hj
    simp only [I, Finset.mem_Ico] at hj
    have h := block_stepA G hG s α lam η κ hP N S xt hT j a b (by omega) (by omega) haL
    have : (1 / 2) * α * (1.1 * κ * ∑ v, deg G v * u v) ≤ 0.55 * α * κ := by
      have := mul_le_mul_of_nonneg_left hdu (by positivity : (0:ℝ) ≤ 0.55 * α * κ)
      nlinarith
    have e : (∑ v ∈ S (j + 1) \ S j, (exactX G s α lam S b v - exactX G s α lam S a v) *
        (exactR G s α lam S j v - lam * deg G v)) = ∑ v ∈ S (j + 1) \ S j, u v * g j v := rfl
    rw [e] at h
    have e2 : ∑ v, deg G v * (exactX G s α lam S b v - exactX G s α lam S a v) =
      ∑ v, deg G v * u v := rfl
    rw [e2] at h
    nlinarith
  have hsumA := Finset.sum_le_sum hA
  rw [Finset.sum_const, nsmul_eq_mul, hIcard, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hIcard] at hsumA
  -- AM-GM
  have hLpos : (0 : ℝ) < L := by linarith
  have hAM : ∀ j ∈ I, ∑ v ∈ S (j + 1) \ S j, u v * g j v ≤
      (L / 2) * ∑ v ∈ S (j + 1) \ S j, deg G v * u v ^ 2 +
        1 / (2 * L) * ∑ v ∈ S (j + 1) \ S j, g j v ^ 2 / deg G v := by
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro v _
    have hd := deg_pos G hG v
    have key : u v * g j v ≤ L / 2 * (deg G v * u v ^ 2) + 1 / (2 * L) * (g j v ^ 2 / deg G v) := by
      have h0 : 0 ≤ (L * deg G v * u v - g j v) ^ 2 := sq_nonneg _
      have e : L / 2 * (deg G v * u v ^ 2) + 1 / (2 * L) * (g j v ^ 2 / deg G v) - u v * g j v =
          (L * deg G v * u v - g j v) ^ 2 / (2 * L * deg G v) := by
        field_simp; ring
      have : 0 ≤ (L * deg G v * u v - g j v) ^ 2 / (2 * L * deg G v) := by positivity
      linarith
    exact key
  have hsumAM := Finset.sum_le_sum hAM
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumAM
  -- disjointness
  have hmonoI : ∀ j ∈ I, ∀ k ∈ I, j < k → S (j + 1) ⊆ S k := by
    intro j hj k hk hjk
    simp only [I, Finset.mem_Ico] at hj hk
    exact (traj_mono G hG s α lam η κ hP N S xt hT (j + 1) k hjk (by omega)).1
  have hD1 := disjoint_sum S I hmonoI (fun v => deg G v * u v ^ 2)
    (fun v => mul_nonneg (deg_pos G hG v).le (sq_nonneg _))
  -- energy
  have hE : α * ∑ v, deg G v * u v ^ 2 ≤ 2 * X := by
    have h1 := quad_lower G α hα1 (x b - x a)
    have h2 := (traj_dpsi G hG s α lam η κ hP N S xt hT a b (by omega) haL)
    have e : X = (1 / 2) * ((x b - x a) ⬝ᵥ (Lα G α *ᵥ (x b - x a))) := by
      simp only [X]; rw [h2.1, h2.2]
    have e2 : ∑ v, deg G v * u v ^ 2 = ∑ v, deg G v * (x b - x a) v ^ 2 := rfl
    rw [e2]; linarith
  -- steps
  have hstep : ∀ j ∈ I, ∑ v ∈ S (j + 1) \ S j, g j v ^ 2 / deg G v ≤
      2 / α ^ 2 * dPsi G s α lam S j (j + 1) := by
    intro j hj
    simp only [I, Finset.mem_Ico] at hj
    have h := traj_step_lower G hG s α lam η κ hP N S xt hT j (by omega)
    have e : ∑ v ∈ S (j + 1) \ S j, (exactR G s α lam S (j + 1) v - exactR G s α lam S j v) ^ 2 / deg G v
        = ∑ v ∈ S (j + 1) \ S j, g j v ^ 2 / deg G v := by
      apply Finset.sum_congr rfl; intro v hv
      rw [exactR_on G hG s α lam η κ hP S (j + 1) v (Finset.mem_sdiff.mp hv).1]
      simp only [g, r]; ring
    rw [e] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hsumStep := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsumStep
  have htel : ∑ j ∈ I, dPsi G s α lam S j (j + 1) = Y := by
    have := dPsi_telescope G s α lam S (a - L) L
    rw [show a - L + L = a by omega] at this
    exact this
  rw [htel] at hsumStep
  -- combine
  have hX0 : 0 ≤ X := by
    have := quad_lower G α hα1 (x b - x a)
    have hq := quad_nonneg G hG α hα0 hα1 (x b - x a)
    have h2 := (traj_dpsi G hG s α lam η κ hP N S xt hT a b (by omega) haL)
    simp only [X]; rw [h2.1, h2.2]; linarith
  set P := ∑ j ∈ I, ∑ v ∈ S (j + 1) \ S j, u v * g j v
  set Q1 := ∑ j ∈ I, ∑ v ∈ S (j + 1) \ S j, deg G v * u v ^ 2
  set Q2 := ∑ j ∈ I, ∑ v ∈ S (j + 1) \ S j, g j v ^ 2 / deg G v
  have hQ1 : Q1 ≤ 2 * X / α := by
    rw [le_div_iff₀ hα0]; nlinarith
  have hP' : P ≤ L / 2 * (2 * X / α) + 1 / (2 * L) * (2 / α ^ 2 * Y) := by
    have := mul_le_mul_of_nonneg_left hQ1 (by positivity : (0:ℝ) ≤ L / 2)
    have := mul_le_mul_of_nonneg_left hsumStep (by positivity : (0:ℝ) ≤ 1 / (2 * L))
    linarith
  -- L X ≤ ½α P + 0.55 L α κ
  have h1 : L * X ≤ 1 / 2 * α * P + L * (0.55 * α * κ) := hsumA
  have h2 : 1 / 2 * α * P ≤ L / 2 * X + Y / (2 * L * α) := by
    have := mul_le_mul_of_nonneg_left hP' (by positivity : (0:ℝ) ≤ 1 / 2 * α)
    have e : 1 / 2 * α * (L / 2 * (2 * X / α) + 1 / (2 * L) * (2 / α ^ 2 * Y)) =
        L / 2 * X + Y / (2 * L * α) := by field_simp
    linarith
  have h3 : X ≤ Y / (α * L ^ 2) + 1.1 * α * κ := by
    have h4 : L / 2 * X ≤ Y / (2 * L * α) + L * (0.55 * α * κ) := by linarith
    have e : Y / (α * L ^ 2) + 1.1 * α * κ = (2 / L) * (Y / (2 * L * α) + L * (0.55 * α * κ)) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2 / L)
    have e2 : 2 / (L:ℝ) * (L / 2 * X) = X := by field_simp
    linarith
  rw [one_div_mul_eq_div]
  exact h3

end LocalPush.Aux


namespace LocalPush.Aux
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem step_low (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (i : ℕ) (hi : i < N) :
    0.4 * α ^ 2 * η ^ 2 < dPsi G s α lam S i (i + 1) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  obtain ⟨hη1, hκη, -⟩ := params_facts hG hP
  have hlow := traj_step_lower G hG s α lam η κ hP N S xt hT i hi
  obtain ⟨-, -, -, -, -, -, ⟨v, hv, hrv⟩⟩ := traj_step G hG s α lam η κ hP N S xt hT i hi
  have hv' := Finset.mem_sdiff.mp hv
  have hd := deg_pos G hG v
  have hsingle := Finset.single_le_sum (f := fun v =>
      (exactR G s α lam S (i + 1) v - exactR G s α lam S i v) ^ 2 / deg G v)
    (fun w _ => div_nonneg (sq_nonneg _) (deg_pos G hG w).le) hv
  rw [exactR_on G hG s α lam η κ hP S (i + 1) v hv'.1] at hsingle
  have hk := hP.kappa_pos
  have hη := hP.eta_pos
  have h1 : (η - 0.02 * κ) * deg G v < exactR G s α lam S i v - lam * deg G v := by linarith
  have h2 : 0 < η - 0.02 * κ := by linarith
  have h3 : ((η - 0.02 * κ) * deg G v) ^ 2 < (exactR G s α lam S i v - lam * deg G v) ^ 2 := by
    apply pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have hd1 := deg_ge_one G hG v
  have h4 : (η - 0.02 * κ) ^ 2 ≤ (lam * deg G v - exactR G s α lam S i v) ^ 2 / deg G v := by
    rw [le_div_iff₀ hd]
    have : (lam * deg G v - exactR G s α lam S i v) ^ 2 =
        (exactR G s α lam S i v - lam * deg G v) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (η - 0.02 * κ)]
  have h5 : 0.96 * η ^ 2 ≤ (η - 0.02 * κ) ^ 2 := by nlinarith
  have hα2 : 0 < α ^ 2 := by positivity
  nlinarith [mul_pos hα2 (sq_pos_of_pos hη)]

theorem block_low (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) (c L : ℕ) (hL : 1 ≤ L) (hcL : c + L ≤ N) :
    (L : ℝ) * (0.4 * α ^ 2 * η ^ 2) < dPsi G s α lam S c (c + L) := by
  rw [← dPsi_telescope G s α lam S c L]
  have hI : (Finset.Ico c (c + L)).Nonempty := ⟨c, by simp; omega⟩
  have := Finset.sum_lt_sum_of_nonempty hI (f := fun _ => 0.4 * α ^ 2 * η ^ 2)
    (fun j hj => step_low G hG s α lam η κ hP N S xt hT j (by simp at hj; omega))
  simpa [Finset.sum_const, nsmul_eq_mul] using this

theorem lemma_58_26 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) :
    ∀ b : ℕ, 1 ≤ b → b ≤ N → dPsi G s α lam S 0 b ≤ (1 / 2) * α := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  intro b hb1 hb
  obtain ⟨hs0, hx0, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT 0 (by omega)
  obtain ⟨hsb, hxb, -⟩ := traj_basic G hG s α lam η κ hP N S xt hT b hb
  unfold dPsi exactX at *
  rw [psi_xS G hG s α lam hα0 hα1 _ hx0, psi_xS G hG s α lam hα0 hα1 _ hxb]
  have := quad_nonneg G hG α hα0 hα1 (xS G s α lam (S 0))
  have := quad_xS_le G hG s α lam hα0 hα1 hP.lam_pos.le (S b) hsb hxb
  linarith

theorem lemma59 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (s : V)
    (α lam η κ : ℝ) (hP : Params G s α lam η κ) (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ)
    (hT : GoodTraj G s α lam η κ N S xt) :
    (N : ℝ) < (⌈2 / Real.sqrt α⌉₊ : ℝ) * (2 + Real.logb 4 (10 / (α * η ^ 2))) := by
  have hα0 := hP.alpha_pos; have hα1 := hP.alpha_lt_one
  obtain ⟨hη1, hκη, -⟩ := params_facts hG hP
  have hk := hP.kappa_pos; have hη := hP.eta_pos; have hkle := hP.kappa_le
  set L := ⌈2 / Real.sqrt α⌉₊
  have hsq : Real.sqrt α < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hα1
  have hsq0 : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have h2s : 2 < 2 / Real.sqrt α := by rw [lt_div_iff₀ hsq0]; linarith
  have hLr : 2 / Real.sqrt α ≤ (L : ℝ) := Nat.le_ceil _
  have hL3 : (2 : ℝ) < L := lt_of_lt_of_le h2s hLr
  have hL1 : 1 ≤ L := by exact_mod_cast (show (1:ℝ) ≤ L by linarith)
  have hαL : 4 ≤ α * (L : ℝ) ^ 2 := by
    have h1 : 2 ≤ Real.sqrt α * L := by rw [div_le_iff₀ hsq0] at hLr; linarith
    have h2 : (Real.sqrt α * L) ^ 2 = α * L ^ 2 := by rw [mul_pow, Real.sq_sqrt hα0.le]
    nlinarith
  have hpos : 0 < α * η ^ 2 := by positivity
  have hlog_pos : 0 < Real.logb 4 (10 / (α * η ^ 2)) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ hpos]
    have : α * η ^ 2 < 1 := by nlinarith
    linarith
  set c0 : ℝ := 4 / 3 * (1.1 * α * κ)
  -- block recursion
  have hrec : ∀ m : ℕ, (m + 1) * L ≤ N →
      dPsi G s α lam S (m * L) ((m + 1) * L) ≤ (1 / 4) ^ m * (α / 2) + c0 := by
    intro m
    induction m with
    | zero =>
      intro h
      have := (lemma_58_26 G hG s α lam η κ hP N S xt hT) L hL1 (by simpa using h)
      simp only [zero_mul, zero_add, one_mul, pow_zero]
      have : 0 ≤ c0 := by positivity
      linarith
    | succ m ih =>
      intro h
      have h1 := ih (by nlinarith)
      have h7 := lemma57 G hG s α lam η κ hP N S xt hT ((m + 1) * L) L (by nlinarith) hL1
        (by nlinarith)
      have e1 : (m + 1) * L + L = (m + 1 + 1) * L := by ring
      have e2 : (m + 1) * L - L = m * L := by
        rw [add_mul, one_mul, Nat.add_sub_cancel]
      rw [e1, e2] at h7
      have hY0 : 0 ≤ dPsi G s α lam S (m * L) ((m + 1) * L) := by
        have := block_low G hG s α lam η κ hP N S xt hT (m * L) L hL1 (by nlinarith)
        rw [show m * L + L = (m + 1) * L by ring] at this
        have : 0 ≤ (L : ℝ) * (0.4 * α ^ 2 * η ^ 2) := by positivity
        linarith
      have hq : 1 / (α * (L : ℝ) ^ 2) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num) hαL
      have h8 : 1 / (α * (L : ℝ) ^ 2) * dPsi G s α lam S (m * L) ((m + 1) * L) ≤
          1 / 4 * ((1 / 4) ^ m * (α / 2) + c0) := by
        calc _ ≤ 1 / 4 * dPsi G s α lam S (m * L) ((m + 1) * L) :=
              mul_le_mul_of_nonneg_right hq hY0
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
      rw [pow_succ]
      have : 1 / 4 * c0 + 1.1 * α * κ = c0 := by simp only [c0]; ring

      nlinarith
  -- conclude
  set M := N / L
  have hNM : N < (M + 1) * L := by
    have := Nat.lt_div_mul_add (a := N) (b := L) (by omega)
    simp only [M]; nlinarith
  have hNr : (N : ℝ) < ((M : ℝ) + 1) * L := by exact_mod_cast hNM
  rcases Nat.eq_zero_or_pos M with hM | hM
  · rw [hM] at hNr
    have : (L : ℝ) ≤ L * (2 + Real.logb 4 (10 / (α * η ^ 2))) := by nlinarith
    push_cast at hNr; linarith
  · obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hmL : (m + 1) * L ≤ N := by
      rw [← hm]; exact Nat.div_mul_le_self N L
    have hup := hrec m hmL
    have hlow := block_low G hG s α lam η κ hP N S xt hT (m * L) L hL1 (by nlinarith)
    rw [show m * L + L = (m + 1) * L by ring] at hlow
    have h4 : (L : ℝ) * (0.4 * α ^ 2 * η ^ 2) < (1 / 4) ^ m * (α / 2) + c0 := lt_of_lt_of_le hlow hup
    have hc0 : c0 ≤ 4.4 / 3 * 0.4 * α ^ 2 * η ^ 2 := by
      simp only [c0]; nlinarith
    have hL3n : 3 ≤ L := by
      have : 2 < L := by exact_mod_cast hL3
      omega
    have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3n
    have hα2 : 0 < α ^ 2 * η ^ 2 := by positivity
    have h5 : 0.6 * (α * η ^ 2) * α < (1 / 4) ^ m * (1 / 2) * α := by
      have : (L : ℝ) * (0.4 * α ^ 2 * η ^ 2) ≥ 3 * (0.4 * α ^ 2 * η ^ 2) := by
        nlinarith
      nlinarith
    have h6 : 0.6 * (α * η ^ 2) < (1 / 4) ^ m * (1 / 2) := lt_of_mul_lt_mul_right h5 hα0.le
    have h7 : (4 : ℝ) ^ m < 10 / (α * η ^ 2) := by
      rw [lt_div_iff₀ hpos]
      have e : ((1:ℝ) / 4) ^ m * 4 ^ m = 1 := by rw [← mul_pow]; norm_num
      have h4m : (0:ℝ) < 4 ^ m := by positivity
      nlinarith
    have h8 : (m : ℝ) < Real.logb 4 (10 / (α * η ^ 2)) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
      exact h7
    rw [hm] at hNr
    have hLpos : (0:ℝ) < L := by linarith only [hL3r]
    have h9 := mul_lt_mul_of_pos_right (show (m:ℝ) + 2 < 2 + Real.logb 4 (10 / (α * η ^ 2)) by linarith only [h8])
      hLpos
    have e : (((m + 1 : ℕ) : ℝ) + 1) * L = ((m:ℝ) + 2) * L := by push_cast; ring
    rw [e] at hNr
    rw [mul_comm (L : ℝ)]
    linarith only [hNr, h9]

end LocalPush.Aux

open LocalPush LocalPush.Aux in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolated G) (s : V) (α lam η κ : ℝ) (hP : Params G s α lam η κ)
    (N : ℕ) (S : ℕ → Finset V) (xt : ℕ → V → ℝ) (hT : GoodTraj G s α lam η κ N S xt) :
    (N : ℝ) < (⌈2 / Real.sqrt α⌉₊ : ℝ) * (2 + Real.logb 4 (10 / (α * η ^ 2))) :=
  lemma59 G hG s α lam η κ hP N S xt hT

