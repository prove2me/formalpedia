-- Prove2me | solution 1 for WernerNondistill.corollary_10_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:07:02.609521+00:00
-- url     : https://prove2.me/submissions/b67b9884-518f-411a-8261-1373b7f4681f

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Theorems.hex_ec.hex_cb.Thm_WernerNondistill_lemma_2_1
import Theorems.hex_16.hex_d7.Thm_WernerNondistill_corollary_6_3

open Matrix
open scoped ComplexOrder

namespace C101aux

open WernerNondistill WernerTwoCopy
open WernerNondistill

/-! ### Coordinates in an orthonormal basis -/

section coords

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Coordinates of `f` in an orthonormal basis: `⟨b i, f⟩`. -/
noncomputable def cf (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i : X) (f : X → ℂ) : ℂ :=
  ∑ j, star ((b i : X → ℂ) j) * f j

omit [DecidableEq X] in
lemma parseval_inner (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f g : X → ℂ) :
    ∑ i, star (cf b i f) * cf b i g = ∑ j, star (f j) * g j := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  rw [show (∑ j, star (f j) * g j) = ∑ x, g x * (starRingEnd ℂ) (f x) by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cf, star_sum, star_mul', star_star]
  congr 1
  all_goals (refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm]; rfl)

omit [DecidableEq X] in
lemma parseval_norm (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f : X → ℂ) :
    ∑ i, ‖cf b i f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  have h := parseval_inner b f f
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

lemma basis_orth (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i j : X) :
    cf b i (b j : X → ℂ) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← h, cf, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]; rfl

lemma basis_norm (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (i : X) :
    ∑ x, ‖(b i : X → ℂ) x‖ ^ 2 = 1 := by
  rw [← parseval_norm b]
  simp only [basis_orth]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj]; simp)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

end coords

/-! ### The knapsack bound for sorted eigenvalues -/

lemma knapsack (n : ℕ) (lam : Fin n → ℝ) (hanti : Antitone lam) (hpos : ∀ j, 0 ≤ lam j)
    (c : Fin n → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1) (hcs : ∑ j, c j ≤ 2) :
    ∑ j, lam j * c j ≤ ∑ j : Fin n, if (j : ℕ) < 2 then lam j else 0 := by
  set μ : ℝ := if h : 1 < n then lam ⟨1, h⟩ else 0 with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; split_ifs <;> simp [hpos]
  have hterm : ∀ j, lam j * c j ≤ (if (j : ℕ) < 2 then lam j - μ else 0) + μ * c j := by
    intro j
    by_cases h1 : 1 < n
    · have hμe : μ = lam ⟨1, h1⟩ := by rw [hμ, dif_pos h1]
      by_cases hj : (j : ℕ) < 2
      · rw [if_pos hj]
        have hle : lam ⟨1, h1⟩ ≤ lam j ∨ (j : ℕ) = 1 := by
          rcases Nat.lt_succ_iff.mp hj |>.lt_or_eq with h | h
          · left; apply hanti; show (j : ℕ) ≤ 1; omega
          · right; exact h
        rcases hle with hle | hj1
        · have := hc1 j; have := hc0 j
          rw [hμe]; nlinarith
        · have : j = ⟨1, h1⟩ := Fin.ext hj1
          subst this; rw [hμe]; nlinarith [hc0 ⟨1, h1⟩]
      · rw [if_neg hj]
        have : lam j ≤ lam ⟨1, h1⟩ := hanti (show (1 : ℕ) ≤ j by omega)
        rw [hμe]; nlinarith [hc0 j]
    · have hμe : μ = 0 := by rw [hμ, dif_neg h1]
      have hj : (j : ℕ) < 2 := by have := j.2; omega
      rw [if_pos hj, hμe]
      nlinarith [hc1 j, hpos j]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases h1 : 1 < n
  · have hcount : ∑ j : Fin n, (if (j : ℕ) < 2 then lam j - μ else 0) =
        (∑ j : Fin n, if (j : ℕ) < 2 then lam j else 0) - 2 * μ := by
      have e : ∀ j : Fin n, (if (j : ℕ) < 2 then lam j - μ else 0) =
          (if (j : ℕ) < 2 then lam j else 0) - (if (j : ℕ) < 2 then μ else 0) := by
        intro j; split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < 2)) = {⟨0, by omega⟩, ⟨1, h1⟩} := by
        ext j; simp [Fin.ext_iff]; omega
      rw [hf, Finset.sum_pair (by simp [Fin.ext_iff])]; ring
    rw [hcount]; nlinarith
  · have hμe : μ = 0 := by rw [hμ, dif_neg h1]
    rw [hμe]
    have e : ∀ j : Fin n, (if (j : ℕ) < 2 then lam j - 0 else 0) =
        (if (j : ℕ) < 2 then lam j else 0) := by intro j; split_ifs <;> ring
    simp only [e]; linarith

/-! ### Spectral facts -/

section spec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma completeness (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x z : ι) :
    ∑ i, (b i : ι → ℂ) x * star ((b i : ι → ℂ) z) = if x = z then 1 else 0 := by
  -- Parseval for the standard basis vectors
  have h := parseval_inner b (fun j => if j = x then 1 else 0) (fun j => if j = z then 1 else 0)
  have e1 : ∀ i, cf b i (fun j => if j = x then 1 else 0) = star ((b i : ι → ℂ) x) := by
    intro i; simp [cf]
  have e2 : ∀ i, cf b i (fun j => if j = z then 1 else 0) = star ((b i : ι → ℂ) z) := by
    intro i; simp [cf]
  simp only [e1, e2, star_star] at h
  rw [h]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [if_neg hxz]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = x
    · subst hj; simp [hxz]
    · simp [hj]

/-- `‖M‖₂² = ∑_i ‖M v_i‖²` for an orthonormal basis `v`. -/
lemma frob_basis (M : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i, ∑ x, ‖(M *ᵥ (b i : ι → ℂ)) x‖ ^ 2 = frobSq M := by
  rw [Finset.sum_comm]
  unfold frobSq
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ i, ‖(M *ᵥ (b i : ι → ℂ)) x‖ = ‖cf b i (fun y => star (M x y))‖ := by
    intro i
    have : (M *ᵥ (b i : ι → ℂ)) x = star (cf b i (fun y => star (M x y))) := by
      simp only [Matrix.mulVec, dotProduct, cf, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this, norm_star]
  simp only [e, parseval_norm, norm_star]

lemma hs_sum (S : Finset ι) (a w : ι → ι → ℂ) (X : Matrix ι ι ℂ) :
    hsInner (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) X =
      ∑ j ∈ S, star (a j) ⬝ᵥ (X *ᵥ w j) := by
  have lhs : hsInner (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) X =
      ∑ x, ∑ y, ∑ j ∈ S, star (a j y) * w j x * X y x := by
    simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_sum, star_mul', star_star, Finset.sum_mul]
  have rhs : ∑ j ∈ S, star (a j) ⬝ᵥ (X *ᵥ w j) = ∑ j ∈ S, ∑ y, ∑ x, star (a j y) * w j x * X y x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [lhs, rhs]
  calc ∑ x, ∑ y, ∑ j ∈ S, star (a j y) * w j x * X y x
      = ∑ y, ∑ x, ∑ j ∈ S, star (a j y) * w j x * X y x := Finset.sum_comm
    _ = ∑ y, ∑ j ∈ S, ∑ x, star (a j y) * w j x * X y x :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ j ∈ S, ∑ y, ∑ x, star (a j y) * w j x * X y x := Finset.sum_comm

lemma norm_dot_le (a c : ι → ℂ) :
    ‖star a ⬝ᵥ c‖ ≤ Real.sqrt (∑ x, ‖a x‖ ^ 2) * Real.sqrt (∑ x, ‖c x‖ ^ 2) := by
  calc ‖star a ⬝ᵥ c‖ ≤ ∑ x, ‖a x‖ * ‖c x‖ := by
        unfold dotProduct
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable (X : Matrix ι ι ℂ)

lemma eig_nonneg : ∀ i, 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i :=
  (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg

lemma cf_A (k : ι) (f : ι → ℂ) :
    cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k ((Xᴴ * X) *ᵥ f) =
      ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues k : ℂ) *
        cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k f := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  have hw := hA.mulVec_eigenvectorBasis k
  have e1 : ∀ g : ι → ℂ, cf hA.eigenvectorBasis k g =
      star (⇑(hA.eigenvectorBasis k) : ι → ℂ) ⬝ᵥ g := fun g => rfl
  rw [e1, e1, Matrix.dotProduct_mulVec]
  have e2 : star (⇑(hA.eigenvectorBasis k) : ι → ℂ) ᵥ* (Xᴴ * X) =
      star ((Xᴴ * X) *ᵥ (⇑(hA.eigenvectorBasis k) : ι → ℂ)) := by
    rw [Matrix.star_mulVec, hA.eq]
  rw [e2, hw, star_smul, RCLike.star_def, smul_dotProduct]
  simp

lemma quad_expand (f : ι → ℂ) :
    (star f ⬝ᵥ ((Xᴴ * X) *ᵥ f)).re =
      ∑ k, (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues k *
        ‖cf (Matrix.isHermitian_conjTranspose_mul_self X).eigenvectorBasis k f‖ ^ 2 := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  have h := parseval_inner hA.eigenvectorBasis f ((Xᴴ * X) *ᵥ f)
  simp only [cf_A] at h
  have : star f ⬝ᵥ ((Xᴴ * X) *ᵥ f) = ∑ j, star (f j) * ((Xᴴ * X) *ᵥ f) j := rfl
  rw [this, ← h, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show star (cf hA.eigenvectorBasis k f) * ((hA.eigenvalues k : ℂ) * cf hA.eigenvectorBasis k f) =
      (hA.eigenvalues k : ℂ) * (star (cf hA.eigenvectorBasis k f) * cf hA.eigenvectorBasis k f) by ring]
  rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma eig_E (j : Fin (Fintype.card ι)) :
    (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues
        ((Fintype.equivOfCardEq (Fintype.card_fin _)) j) =
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ j := by
  simp [Matrix.IsHermitian.eigenvalues]

/-- Ky Fan's maximum principle for at most two orthonormal vectors from a basis. -/
lemma kyfan_family (T : Finset ι) (hT : T.card ≤ 2) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i ∈ T, (star (v i : ι → ℂ) ⬝ᵥ ((Xᴴ * X) *ᵥ (v i : ι → ℂ))).re ≤ kyFan2Sq X := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X with hhA
  set w := hA.eigenvectorBasis
  set c : ι → ℝ := fun k => ∑ i ∈ T, ‖cf w k (v i : ι → ℂ)‖ ^ 2 with hc
  have hsym : ∀ k i, ‖cf w k (v i : ι → ℂ)‖ = ‖cf v i (w k : ι → ℂ)‖ := by
    intro k i
    have : cf w k (v i : ι → ℂ) = star (cf v i (w k : ι → ℂ)) := by
      simp only [cf, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, norm_star]
  have hc0 : ∀ k, 0 ≤ c k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc1 : ∀ k, c k ≤ 1 := by
    intro k
    calc c k = ∑ i ∈ T, ‖cf v i (w k : ι → ℂ)‖ ^ 2 := by simp only [hc, hsym]
      _ ≤ ∑ i, ‖cf v i (w k : ι → ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
      _ = 1 := by rw [parseval_norm, basis_norm]
  have hcs : ∑ k, c k ≤ 2 := by
    simp only [hc]
    rw [Finset.sum_comm]
    simp only [parseval_norm, basis_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hT
  have hlhs : ∑ i ∈ T, (star (v i : ι → ℂ) ⬝ᵥ ((Xᴴ * X) *ᵥ (v i : ι → ℂ))).re =
      ∑ k, hA.eigenvalues k * c k := by
    simp only [quad_expand, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlhs]
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (α := Fin (Fintype.card ι)) (β := ι)
    (Fintype.card_fin _))]
  simp only [hhA, eig_E]
  unfold kyFan2Sq
  exact knapsack _ _ (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀_antitone
    (fun j => by rw [← eig_E]; exact eig_nonneg X _) _ (fun j => hc0 _) (fun j => hc1 _)
    (by rw [Equiv.sum_comp _ c]; exact hcs)

lemma rank_sum_le (S : Finset ι) (a w : ι → ι → ℂ) :
    (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)).rank ≤ S.card := by
  have h : (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) =
      (Matrix.of fun x (j : S) => a j x) * (Matrix.of fun (j : S) y => star (w j y)) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact (Finset.sum_coe_sort S (fun j => a j x * star (w j y))).symm
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (by simp)

lemma sum_mulVec_basis (S : Finset ι) (a w : ι → ι → ℂ) (f : ι → ℂ) :
    (Matrix.of fun x y => ∑ j ∈ S, a j x * star (w j y)) *ᵥ f =
      fun x => ∑ j ∈ S, a j x * (∑ y, star (w j y) * f y) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma frob_smul (c : ℂ) (M : Matrix ι ι ℂ) : frobSq (c • M) = ‖c‖ ^ 2 * frobSq M := by
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma normsq_X (f : ι → ℂ) :
    ∑ x, ‖(X *ᵥ f) x‖ ^ 2 = (star f ⬝ᵥ ((Xᴴ * X) *ᵥ f)).re := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

end spec

section kyfanpair

variable {N : Type} [Fintype N] [DecidableEq N]

lemma dot_conj (u v : N → ℂ) : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma bessel (f1 f2 w : N → ℂ) (h1 : star f1 ⬝ᵥ f1 = 1) (h2 : star f2 ⬝ᵥ f2 = 1)
    (h12 : star f1 ⬝ᵥ f2 = 0) :
    ‖star f1 ⬝ᵥ w‖ ^ 2 + ‖star f2 ⬝ᵥ w‖ ^ 2 ≤ (star w ⬝ᵥ w).re := by
  set a := star f1 ⬝ᵥ w with ha
  set b := star f2 ⬝ᵥ w with hb
  have h21 : star f2 ⬝ᵥ f1 = 0 := by rw [dot_conj, h12, star_zero]
  have hw1 : star w ⬝ᵥ f1 = star a := by rw [dot_conj, ha]
  have hw2 : star w ⬝ᵥ f2 = star b := by rw [dot_conj, hb]
  set r := w - a • f1 - b • f2 with hr
  have hrr : star r ⬝ᵥ r = star w ⬝ᵥ w - star a * a - star b * b := by
    rw [hr]
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hw1, hw2, ← ha, ← hb, h1, h2, h12, h21]
    ring
  have hnn : 0 ≤ (star r ⬝ᵥ r).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp [Complex.normSq_nonneg]
  have e : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := by
    intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [hrr, Complex.sub_re, Complex.sub_re, e, e] at hnn
  linarith

lemma kyfan_pair (X : Matrix N N ℂ) (f1 f2 : N → ℂ) (h1 : star f1 ⬝ᵥ f1 = 1)
    (h2 : star f2 ⬝ᵥ f2 = 1) (h12 : star f1 ⬝ᵥ f2 = 0) :
    vecNormSq (X *ᵥ f1) + vecNormSq (X *ᵥ f2) ≤ kyFan2Sq X := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self X with hhA
  set w := hA.eigenvectorBasis
  have hv : ∀ f : N → ℂ, vecNormSq (X *ᵥ f) = ∑ k, hA.eigenvalues k * ‖cf w k f‖ ^ 2 := by
    intro f
    unfold vecNormSq
    rw [normsq_X, quad_expand]
  set c : N → ℝ := fun k => ‖cf w k f1‖ ^ 2 + ‖cf w k f2‖ ^ 2 with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc1 : ∀ k, c k ≤ 1 := by
    intro k
    have hb := bessel f1 f2 (w k : N → ℂ) h1 h2 h12
    have e1 : ∀ f : N → ℂ, ‖cf w k f‖ = ‖star f ⬝ᵥ (w k : N → ℂ)‖ := by
      intro f
      have : cf w k f = star (star f ⬝ᵥ (w k : N → ℂ)) := by
        rw [← dot_conj]; rfl
      rw [this, norm_star]
    have e2 : (star (w k : N → ℂ) ⬝ᵥ (w k : N → ℂ)).re = 1 := by
      have := basis_orth w k k
      rw [if_pos rfl] at this
      rw [show star (w k : N → ℂ) ⬝ᵥ (w k : N → ℂ) = cf w k (w k : N → ℂ) from rfl, this]
      simp
    simp only [hc, e1]
    linarith
  have hcs : ∑ k, c k ≤ 2 := by
    simp only [hc, Finset.sum_add_distrib, parseval_norm]
    have e : ∀ f : N → ℂ, star f ⬝ᵥ f = 1 → ∑ j, ‖f j‖ ^ 2 = 1 := by
      intro f hf
      have := congrArg Complex.re hf
      rw [Complex.one_re] at this
      rw [← this]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [e f1 h1, e f2 h2]; norm_num
  rw [hv, hv, ← Finset.sum_add_distrib]
  have hlhs : ∑ k, (hA.eigenvalues k * ‖cf w k f1‖ ^ 2 + hA.eigenvalues k * ‖cf w k f2‖ ^ 2) =
      ∑ k, hA.eigenvalues k * c k := by
    refine Finset.sum_congr rfl fun k _ => ?_; simp only [hc]; ring
  rw [hlhs]
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (α := Fin (Fintype.card N)) (β := N)
    (Fintype.card_fin _))]
  simp only [hhA, eig_E]
  unfold kyFan2Sq
  exact knapsack _ _ (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀_antitone
    (fun j => by rw [← eig_E]; exact eig_nonneg X _) _ (fun j => hc0 _) (fun j => hc1 _)
    (by rw [Equiv.sum_comp _ c]; exact hcs)

end kyfanpair

section decomp

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A rank-at-most-two operator on a space of dimension at least two is `∑_r |e_r⟩⟨d_r|` with
`e_1, e_2` orthonormal. -/
lemma decomp2 (C : Matrix X X ℂ) (hC : C.rank ≤ 2) (hX : 2 ≤ Fintype.card X) :
    ∃ e d : Fin 2 → X → ℂ, (∀ r s, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) ∧
      C = Matrix.of fun x y => ∑ r, e r x * star (d r y) := by
  have hA : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis with hb
  set μ := hA.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  set T := Finset.univ.filter (fun i => μ i ≠ 0) with hT
  have hTc : T.card ≤ 2 := by
    have : T.card = Fintype.card {i // μ i ≠ 0} := by rw [Fintype.card_subtype]
    rw [this, hμ, ← hA.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_conjTranspose]
    exact hC
  obtain ⟨F, hTF, hF2⟩ := Finset.exists_superset_card_eq hTc hX
  obtain ⟨t1, t2, hne, hFeq⟩ := Finset.card_eq_two.mp hF2
  have horth : ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; rfl
  have hcomp : ∀ x z, ∑ i, u i x * star (u i z) = if x = z then 1 else 0 := by
    intro x z
    have hU : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have h := congrFun (congrFun hU x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hker : ∀ i, μ i = 0 → ∀ y, ∑ z, C z y * star (u i z) = 0 := by
    intro i hi y
    have hv : Cᴴ *ᵥ u i = 0 := by
      have hn : (star (Cᴴ *ᵥ u i) ⬝ᵥ (Cᴴ *ᵥ u i)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hu]
        simp only
        rw [Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hμ, hi, zero_smul, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.mp (by rw [← hn]) |> fun h => by
        simpa using (dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hn))
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at this
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star]
  refine ⟨![u t1, u t2], ![Cᴴ *ᵥ u t1, Cᴴ *ᵥ u t2], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s
    · show ∑ x, star (u t1 x) * u t1 x = _; rw [horth]; simp
    · show ∑ x, star (u t1 x) * u t2 x = _; rw [horth, if_neg hne]; simp
    · show ∑ x, star (u t2 x) * u t1 x = _; rw [horth, if_neg (Ne.symm hne)]; simp
    · show ∑ x, star (u t2 x) * u t2 x = _; rw [horth]; simp
  · ext x y
    have hstar : ∀ v : X → ℂ, star ((Cᴴ *ᵥ v) y) = ∑ z, C z y * star (v z) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp only [Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hstar]
    have h1 : C x y = ∑ i, u i x * ∑ z, C z y * star (u i z) := by
      have : C x y = ∑ z, (∑ i, u i x * star (u i z)) * C z y := by
        simp only [hcomp]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos rfl, one_mul]
      rw [this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ F)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ F), u i x * ∑ z, C z y * star (u i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiF : i ∉ F := (Finset.mem_filter.mp hi).2
      have hi' : μ i = 0 := by
        by_contra h
        exact hiF (hTF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hker i hi' y, mul_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, hFeq, Finset.sum_pair hne]

end decomp

section trace

lemma perm4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, g a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, g a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm


variable {X : Type} [Fintype X] [DecidableEq X]

/-- `|Tr C|² ≤ 2‖C‖²` for `rank C ≤ 2` (eq. (18)). -/
lemma trace_bound (C : Matrix X X ℂ) (hC : C.rank ≤ 2) : ‖C.trace‖ ^ 2 ≤ 2 * frobSq C := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨e, d, he, rfl⟩ := decomp2 C hC hX
    have hfro : frobSq (Matrix.of fun x y => ∑ r, e r x * star (d r y)) = ∑ r, ∑ y, ‖d r y‖ ^ 2 := by
      have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
        intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      apply Complex.ofReal_injective
      unfold frobSq
      push_cast
      simp only [← Complex.ofReal_pow, hc, Matrix.of_apply]
      have : ∀ x y, star (∑ r, e r x * star (d r y)) * (∑ r, e r x * star (d r y)) =
          ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) := by
        intro x y
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [star_mul', star_star]; ring
      simp only [this]
      have h4 : ∑ x, ∑ y, ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) =
          ∑ r, ∑ r', (∑ x, star (e r x) * e r' x) * (∑ y, d r y * star (d r' y)) := by
        rw [perm4, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_mul_sum]
      rw [h4]
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm]
    have htr : (Matrix.of fun x y => ∑ r, e r x * star (d r y)).trace =
        ∑ r, ∑ x, e r x * star (d r x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
    rw [hfro, htr]
    -- |∑_r ⟨d_r, e_r⟩| ≤ ∑_r ‖d_r‖
    have hcs : ∀ r, ‖∑ x, e r x * star (d r x)‖ ^ 2 ≤ ∑ x, ‖d r x‖ ^ 2 := by
      intro r
      have h1 : ‖∑ x, e r x * star (d r x)‖ ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_star]
      have h2 : (∑ x, ‖e r x‖ * ‖d r x‖) ^ 2 ≤ (∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : ∑ x, ‖e r x‖ ^ 2 = 1 := by
        have := he r r
        rw [if_pos rfl] at this
        have h' : ∑ x, star (e r x) * e r x = ((∑ x, ‖e r x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [h'] at this
        exact_mod_cast this
      rw [h3, one_mul] at h2
      have h0 : 0 ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := Finset.sum_nonneg fun x _ => by positivity
      nlinarith [norm_nonneg (∑ x, e r x * star (d r x))]
    have hsum : ‖∑ r, ∑ x, e r x * star (d r x)‖ ≤
        ‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖ := by
      rw [Fin.sum_univ_two]; exact norm_add_le _ _
    have hF : ∑ r, ∑ y, ‖d r y‖ ^ 2 = ∑ y, ‖d 0 y‖ ^ 2 + ∑ y, ‖d 1 y‖ ^ 2 := Fin.sum_univ_two _
    rw [hF]
    have h0 := hcs 0
    have h1 := hcs 1
    have hn0 := norm_nonneg (∑ x, e 0 x * star (d 0 x))
    have hn1 := norm_nonneg (∑ x, e 1 x * star (d 1 x))
    have hs0 := norm_nonneg (∑ r, ∑ x, e r x * star (d r x))
    have hsq : ‖∑ r, ∑ x, e r x * star (d r x)‖ ^ 2 ≤
        (‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖) ^ 2 :=
      pow_le_pow_left₀ hs0 hsum 2
    nlinarith [sq_nonneg (‖∑ x, e 0 x * star (d 0 x)‖ - ‖∑ x, e 1 x * star (d 1 x)‖)]
  · -- `X` has at most one element
    have hsub : Subsingleton X := by
      rw [← Fintype.card_le_one_iff_subsingleton]; omega
    rcases isEmpty_or_nonempty X with hE | hNE
    · have h0 : C.trace = 0 := by simp [Matrix.trace]
      have hf : 0 ≤ frobSq C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      rw [h0, norm_zero]; nlinarith
    · obtain ⟨x0⟩ := hNE
      have ht : C.trace = C x0 x0 := by
        simp only [Matrix.trace, Matrix.diag]; rw [Fintype.sum_subsingleton _ x0]
      have hf : frobSq C = ‖C x0 x0‖ ^ 2 := by
        unfold frobSq; rw [Fintype.sum_subsingleton _ x0, Fintype.sum_subsingleton _ x0]
      rw [ht, hf]; nlinarith [sq_nonneg ‖C x0 x0‖]

end trace

section kron

variable {m n : ℕ}

lemma hs_kron (Z : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner Z (kronSum A B) = hsInner (tr2 Z) A + hsInner (tr1 Z) B := by
  unfold hsInner kronSum
  rw [Matrix.mul_add, Matrix.trace_add]
  congr 1
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, tr2]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    have : ∀ b : Fin n, ∑ a' : Fin m, ∑ b' : Fin n,
        (if b' = b then star (Z (a', b') (a, b)) * A a' a else 0) =
        ∑ a' : Fin m, star (Z (a', b) (a, b)) * A a' a := by
      intro b
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_ite_eq']; simp
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_sum, Finset.sum_mul]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, tr1]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    have : ∀ a : Fin m, ∑ a' : Fin m, ∑ b' : Fin n,
        (if a' = a then star (Z (a', b') (a, b)) * B b' b else 0) =
        ∑ b' : Fin n, star (Z (a, b') (a, b)) * B b' b := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [star_sum, Finset.sum_mul]

lemma hs_traceless {k : Type} [Fintype k] [DecidableEq k] (W A : Matrix k k ℂ) (hA : A.trace = 0) :
    hsInner (tracelessPart W) A = hsInner W A := by
  unfold hsInner tracelessPart
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hA, smul_zero, sub_zero]

lemma cs_vec {N : Type} [Fintype N] (a b : N → ℂ) :
    ‖∑ q, star (a q) * b q‖ ^ 2 ≤ (∑ q, ‖a q‖ ^ 2) * (∑ q, ‖b q‖ ^ 2) := by
  have h1 : ‖∑ q, star (a q) * b q‖ ≤ ∑ q, ‖a q‖ * ‖b q‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, norm_star]
  have h3 : (∑ q, ‖a q‖ * ‖b q‖) ^ 2 ≤ (∑ q, ‖a q‖ ^ 2) * (∑ q, ‖b q‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h0 := norm_nonneg (∑ q, star (a q) * b q)
  have h4 : 0 ≤ ∑ q, ‖a q‖ * ‖b q‖ := Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [h1, h3]

lemma hs_flat {k : Type} [Fintype k] (X Y : Matrix k k ℂ) :
    hsInner X Y = ∑ p : k × k, star (X p.1 p.2) * Y p.1 p.2 := by
  unfold hsInner
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

lemma frob_flat {k : Type} [Fintype k] (W : Matrix k k ℂ) :
    frobSq W = ∑ p : k × k, ‖W p.1 p.2‖ ^ 2 := by
  unfold frobSq; rw [Fintype.sum_prod_type]

lemma hs_cs {k : Type} [Fintype k] (X Y : Matrix k k ℂ) :
    ‖hsInner X Y‖ ^ 2 ≤ frobSq X * frobSq Y := by
  have h := cs_vec (N := k × k) (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  rw [← hs_flat, ← frob_flat X, ← frob_flat Y] at h
  exact h

lemma kyFan2Sq_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ kyFan2Sq X := by
  unfold kyFan2Sq
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · rw [← eig_E X j]; exact eig_nonneg X _
  · exact le_refl 0

/-- The upper bound (97). -/
lemma upper (hm : 2 ≤ m) (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    kyFan2Sq (kronSum A B) ≤ kappa m n * (frobSq A + frobSq B) := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨Z, hZr, hZ1, hk⟩ := (WernerNondistill.lemma_2_1 (kronSum A B)).1
  have hsq : kyFan2Sq (kronSum A B) = ‖hsInner Z (kronSum A B)‖ ^ 2 := by
    rw [← hk, kyFan2, Real.sq_sqrt (kyFan2Sq_nonneg' _)]
  rw [hsq, hs_kron, ← hs_traceless (tr2 Z) A hA, ← hs_traceless (tr1 Z) B hB]
  set h1 := hsInner (tracelessPart (tr2 Z)) A with hh1
  set h2 := hsInner (tracelessPart (tr1 Z)) B with hh2
  set G1 := frobSq (tracelessPart (tr1 Z)) with hG1
  set G2 := frobSq (tracelessPart (tr2 Z)) with hG2
  set FA := frobSq A with hFA
  set FB := frobSq B with hFB
  have c1 : ‖h1‖ ^ 2 ≤ G2 * FA := hs_cs _ _
  have c2 : ‖h2‖ ^ 2 ≤ G1 * FB := hs_cs _ _
  have h63 := (WernerNondistill.corollary_6_3 (U := Fin m) (V := Fin n)).1 Z hZr
  rw [hZ1, Fintype.card_fin, Fintype.card_fin, ← hG1, ← hG2] at h63
  have htb := trace_bound Z hZr
  rw [hZ1] at htb
  have hG : G1 + G2 ≤ kappa m n := by
    unfold kappa
    split_ifs with hc
    · have : (1 / 2 - 1 / (m : ℝ) - 1 / (n : ℝ)) * ‖Z.trace‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    · have hc' : 0 < 1 / 2 - 1 / (m : ℝ) - 1 / (n : ℝ) := by push Not at hc; linarith
      have := mul_le_mul_of_nonneg_left htb hc'.le
      have e1 : (2 : ℝ) / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
      have e2 : (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
      rw [e1, e2]
      linarith
  have hFA0 : 0 ≤ FA := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hFB0 : 0 ≤ FB := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hG10 : 0 ≤ G1 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hG20 : 0 ≤ G2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have key : ‖h1 + h2‖ ^ 2 ≤ (G1 + G2) * (FA + FB) := by
    have t := norm_add_le h1 h2
    set a := ‖h1‖ with ha_def
    set b := ‖h2‖ with hb_def
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hab : 2 * a * b ≤ G2 * FB + G1 * FA := by
      have hsq2 : (2 * a * b) ^ 2 ≤ (G2 * FB + G1 * FA) ^ 2 := by
        have e : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        rw [e]
        have h4 : 4 * a ^ 2 * b ^ 2 ≤ 4 * (G2 * FA) * (G1 * FB) :=
          mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num)) c2 (sq_nonneg _) (by positivity)
        nlinarith [sq_nonneg (G2 * FB - G1 * FA)]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq2
    calc ‖h1 + h2‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      _ = a ^ 2 + b ^ 2 + 2 * a * b := by ring
      _ ≤ G2 * FA + G1 * FB + (G2 * FB + G1 * FA) := by linarith
      _ = (G1 + G2) * (FA + FB) := by ring
  calc ‖h1 + h2‖ ^ 2 ≤ (G1 + G2) * (FA + FB) := key
    _ ≤ kappa m n * (FA + FB) := mul_le_mul_of_nonneg_right hG (by positivity)

end kron

lemma hcast' (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖Π⁰X‖² = ‖X‖² − |Tr X|²/n`. -/
lemma frob_traceless {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    frobSq (tracelessPart X) = frobSq X - ‖X.trace‖ ^ 2 / (Fintype.card m : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | hpos
  · have hE : IsEmpty m := Fintype.card_eq_zero_iff.mp h0
    simp [frobSq, h0]
  apply Complex.ofReal_injective
  set n : ℂ := (Fintype.card m : ℂ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast hpos.ne'
  set c : ℂ := X.trace / n with hc
  unfold frobSq tracelessPart
  push_cast
  simp only [← Complex.ofReal_pow, hcast', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [← hn, ← hc]
  have e : ∀ i j : m, star (X i j - c * (if i = j then 1 else 0)) * (X i j - c * (if i = j then 1 else 0)) =
      star (X i j) * X i j - (if i = j then 1 else 0) * (star c * X i j + c * star (X i j) - star c * c) := by
    intro i j
    by_cases h : i = j
    · simp only [h, if_true, mul_one, star_sub, star_mul', star_one]; ring
    · simp only [h, if_false, mul_zero, sub_zero, star_zero, zero_mul]
  simp only [e, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum]
  have hT : ∑ i, X i i = X.trace := rfl
  rw [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  rw [hc, star_div₀]
  have hsn : star n = n := by rw [hn]; simp
  rw [hsn]
  field_simp
  ring


section examples

variable {k : Type} [Fintype k] [DecidableEq k]

/-- Standard basis vector. -/
def ev (x : k) : k → ℂ := fun y => if y = x then 1 else 0

lemma ev_norm (x : k) : star (ev x) ⬝ᵥ ev x = 1 := by
  simp only [dotProduct, Pi.star_apply, ev]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ev_orth (x y : k) (hxy : x ≠ y) : star (ev x) ⬝ᵥ ev y = 0 := by
  simp only [dotProduct, Pi.star_apply, ev]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : z = x
  · subst h; simp [hxy]
  · simp [h]

lemma mulVec_ev (M : Matrix k k ℂ) (x : k) : M *ᵥ ev x = fun y => M y x := by
  ext y
  simp only [Matrix.mulVec, dotProduct, ev, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

lemma vec_scaled (c : ℂ) (x : k) : vecNormSq (fun y => c * (if y = x then 1 else 0)) = ‖c‖ ^ 2 := by
  unfold vecNormSq
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_traceless (X : Matrix k k ℂ) (hk : 0 < Fintype.card k) : (tracelessPart X).trace = 0 := by
  unfold tracelessPart
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

lemma frob_smul2 (X : Matrix k k ℂ) : frobSq ((2 : ℂ) • X) = 4 * frobSq X := by
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]; ring

end examples

section ex

variable {m n : ℕ}

/-- `P = |u₀⟩⟨u₀| + |u₁⟩⟨u₁|`. -/
def Pm (u0 u1 : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i = j ∧ (i = u0 ∨ i = u1) then 1 else 0

/-- `Q = |v₀⟩⟨v₀|`. -/
def Qm (v0 : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = v0 ∧ j = v0 then 1 else 0

lemma Pm_trace (u0 u1 : Fin m) (hu : u0 ≠ u1) : (Pm u0 u1).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag, Pm, Matrix.of_apply, true_and]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun i : Fin m => i = u0 ∨ i = u1)) = {u0, u1} := by
    ext i; simp
  rw [this, Finset.card_pair hu]; norm_num

lemma Pm_frob (u0 u1 : Fin m) (hu : u0 ≠ u1) : frobSq (Pm u0 u1) = 2 := by
  unfold frobSq
  simp only [Pm, Matrix.of_apply]
  have e : ∀ i : Fin m, ∑ j : Fin m, ‖(if i = j ∧ (i = u0 ∨ i = u1) then (1 : ℂ) else 0)‖ ^ 2 =
      if i = u0 ∨ i = u1 then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases h : i = u0 ∨ i = u1 <;> simp [h]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun i : Fin m => i = u0 ∨ i = u1)) = {u0, u1} := by
    ext i; simp
  rw [this, Finset.card_pair hu]; norm_num

lemma Qm_trace (v0 : Fin n) : (Qm v0).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Qm, Matrix.of_apply, and_self]
  rw [Finset.sum_ite_eq']; simp

lemma Qm_frob (v0 : Fin n) : frobSq (Qm v0) = 1 := by
  unfold frobSq
  simp only [Qm, Matrix.of_apply]
  rw [Finset.sum_eq_single v0, Finset.sum_eq_single v0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ex2_entry (u0 u1 : Fin m) (hu : u0 ≠ u1) (v0 : Fin n) (u : Fin m) (hu' : u = u0 ∨ u = u1)
    (y : Fin m × Fin n) :
    kronSum (tracelessPart (Pm u0 u1)) ((2 : ℂ) • tracelessPart (Qm v0)) y (u, v0) =
      (((3 - 2 / (m : ℝ) - 2 / (n : ℝ)) : ℝ) : ℂ) * (if y = (u, v0) then 1 else 0) := by
  simp only [kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, tracelessPart, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Pm_trace u0 u1 hu, Qm_trace, Fintype.card_fin, smul_eq_mul]
  simp only [Pm, Qm, Matrix.of_apply]
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq]
  by_cases h1 : y1 = u
  · subst h1
    have hp : (y1 = u0 ∨ y1 = u1) := hu'
    by_cases h2 : y2 = v0
    · subst h2; simp [hp]; push_cast; ring
    · simp [h2]
  · by_cases h2 : y2 = v0
    · subst h2; simp [h1]
    · simp [h1, h2]

end ex

end C101aux

open WernerNondistill WernerTwoCopy C101aux in
/-- **Corollary 10.1** (sharp dimension-dependent Kronecker-sum bound). -/
theorem solution (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), A.trace = 0 → B.trace = 0 →
      kyFan2Sq (kronSum A B) ≤ kappa m n * (frobSq A + frobSq B)) ∧
    ∃ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), A.trace = 0 ∧ B.trace = 0 ∧
      (A ≠ 0 ∨ B ≠ 0) ∧ kyFan2Sq (kronSum A B) = kappa m n * (frobSq A + frobSq B) := by
  refine ⟨fun A B hA hB => upper hm hn A B hA hB, ?_⟩
  set u0 : Fin m := ⟨0, by omega⟩ with hu0
  set u1 : Fin m := ⟨1, by omega⟩ with hu1
  set v0 : Fin n := ⟨0, by omega⟩ with hv0
  set v1 : Fin n := ⟨1, by omega⟩ with hv1
  have hu : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [hu0, hu1] at this
  have hv : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [hv0, hv1] at this
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hc : (1 : ℝ) / 2 ≤ 1 / (m : ℝ) + 1 / (n : ℝ)
  · have hk : kappa m n = 2 := by unfold kappa; rw [if_pos hc]
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = v0 ∧ j = v1 then 1 else 0 with hB
    have hBt : B.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, hB, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; rintro ⟨h1, h2⟩; exact hv (h1.symm.trans h2)
    have hBf : frobSq B = 1 := by
      unfold frobSq
      simp only [hB, Matrix.of_apply]
      rw [Finset.sum_eq_single v0, Finset.sum_eq_single v1]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h0f : frobSq (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by unfold frobSq; simp
    refine ⟨0, B, Matrix.trace_zero _ _, hBt, Or.inr ?_, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 v0) v1
      simp [hB] at this
    · apply le_antisymm (upper hm hn 0 B (Matrix.trace_zero _ _) hBt)
      rw [hk, h0f, hBf]
      have hne : ((u0, v1) : Fin m × Fin n) ≠ (u1, v1) := by
        intro h; exact hu (congrArg Prod.fst h)
      have hp := kyfan_pair (kronSum 0 B) (ev (u0, v1)) (ev (u1, v1)) (ev_norm _) (ev_norm _)
        (ev_orth _ _ hne)
      rw [mulVec_ev, mulVec_ev] at hp
      have hcol : ∀ u : Fin m, (fun y : Fin m × Fin n => kronSum 0 B y (u, v1)) =
          fun y => (1 : ℂ) * (if y = (u, v0) then 1 else 0) := by
        intro u
        funext y
        obtain ⟨y1, y2⟩ := y
        simp only [kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul,
          zero_add, Matrix.one_apply, hB, Matrix.of_apply, Prod.mk.injEq, one_mul]
        by_cases h1 : y1 = u <;> by_cases h2 : y2 = v0 <;> simp [h1, h2]
      rw [hcol, hcol, vec_scaled, vec_scaled] at hp
      simp at hp
      linarith
  · have hk : kappa m n = 3 - 2 / (m : ℝ) - 2 / (n : ℝ) := by unfold kappa; rw [if_neg hc]
    set A := tracelessPart (Pm u0 u1) with hA
    set B := (2 : ℂ) • tracelessPart (Qm v0) with hB
    have hmpos : 0 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
    have hnpos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hAt : A.trace = 0 := trace_traceless _ hmpos
    have hBt : B.trace = 0 := by rw [hB, Matrix.trace_smul, trace_traceless _ hnpos, smul_zero]
    have hAf : frobSq A = 2 - 4 / (m : ℝ) := by
      rw [hA, frob_traceless, Pm_frob _ _ hu, Pm_trace _ _ hu, Fintype.card_fin]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; ring
    have hBf : frobSq B = 4 * (1 - 1 / (n : ℝ)) := by
      rw [hB, frob_smul2, frob_traceless, Qm_frob, Qm_trace, Fintype.card_fin]
      simp
    refine ⟨A, B, hAt, hBt, Or.inr ?_, ?_⟩
    · intro h0
      have h1 : frobSq B = 0 := by rw [h0]; unfold frobSq; simp
      rw [hBf] at h1
      have h2 : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · apply le_antisymm (upper hm hn A B hAt hBt)
      rw [hk, hAf, hBf]
      have hne : ((u0, v0) : Fin m × Fin n) ≠ (u1, v0) := by
        intro h; exact hu (congrArg Prod.fst h)
      have hp := kyfan_pair (kronSum A B) (ev (u0, v0)) (ev (u1, v0)) (ev_norm _) (ev_norm _)
        (ev_orth _ _ hne)
      rw [mulVec_ev, mulVec_ev] at hp
      have hcol : ∀ u : Fin m, (u = u0 ∨ u = u1) → (fun y : Fin m × Fin n => kronSum A B y (u, v0)) =
          fun y => (((3 - 2 / (m : ℝ) - 2 / (n : ℝ)) : ℝ) : ℂ) * (if y = (u, v0) then 1 else 0) := by
        intro u hu'
        funext y
        exact ex2_entry u0 u1 hu v0 u hu' y
      rw [hcol u0 (Or.inl rfl), hcol u1 (Or.inr rfl), vec_scaled, vec_scaled, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at hp
      have e : (3 - 2 / (m : ℝ) - 2 / (n : ℝ)) * (2 - 4 / (m : ℝ) + 4 * (1 - 1 / (n : ℝ))) =
          (3 - 2 / (m : ℝ) - 2 / (n : ℝ)) ^ 2 + (3 - 2 / (m : ℝ) - 2 / (n : ℝ)) ^ 2 := by ring
      rw [e]; exact hp
