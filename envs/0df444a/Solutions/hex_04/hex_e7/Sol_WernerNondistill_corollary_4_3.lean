-- Prove2me | solution 1 for WernerNondistill.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:03:23.498732+00:00
-- url     : https://prove2.me/submissions/3987b03b-c622-475e-a1bc-34236a4b32fd

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew
import Theorems.hex_82.hex_78.Thm_WernerNondistill_lemma_4_1
import Theorems.hex_ec.hex_cb.Thm_WernerNondistill_lemma_2_1

open Matrix
open scoped ComplexOrder

namespace C43aux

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


/-! ### The double-skew subspace -/

section alt

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def swU (p : (U × V) × (U × V)) : (U × V) × (U × V) := ((p.2.1, p.1.2), (p.1.1, p.2.2))
def swV (p : (U × V) × (U × V)) : (U × V) × (U × V) := ((p.1.1, p.2.2), (p.2.1, p.1.2))

/-- Symmetric, and antisymmetric under both swaps. -/
def IsAA (K : Matrix (U × V) (U × V) ℂ) : Prop :=
  Kᵀ = K ∧ (∀ p, coeffVec K (swU p) = -coeffVec K p) ∧ (∀ p, coeffVec K (swV p) = -coeffVec K p)

lemma swU_inv : Function.Involutive (swU (U := U) (V := V)) := fun p => rfl
lemma swV_inv : Function.Involutive (swV (U := U) (V := V)) := fun p => rfl
lemma swUV_inv : Function.Involutive (fun p : (U × V) × (U × V) => swV (swU p)) := fun p => rfl

lemma alt_props (K : Matrix (U × V) (U × V) ℂ) (hK : K ∈ altTensor U V) :
    Kᵀ = K ∧ (∀ p, coeffVec K (swU p) = -coeffVec K p) ∧
      (∀ p, coeffVec K (swV p) = -coeffVec K p) := by
  induction hK using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hM
    have hA' : ∀ a b, A b a = -A a b := fun a b => by
      have := congrFun (congrFun hA a) b; simpa using this
    have hB' : ∀ a b, B b a = -B a b := fun a b => by
      have := congrFun (congrFun hB a) b; simpa using this
    refine ⟨?_, ?_, ?_⟩
    · ext x y
      simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, hA' y.1, hB' y.2]
      ring
    · intro p
      simp only [coeffVec, swU, Matrix.kroneckerMap_apply, hA' p.1.1]
      ring
    · intro p
      simp only [coeffVec, swV, Matrix.kroneckerMap_apply, hB' p.1.2]
      ring
  | zero => exact ⟨by simp, fun p => by simp [coeffVec], fun p => by simp [coeffVec]⟩
  | add x y _ _ hx hy =>
    refine ⟨by rw [Matrix.transpose_add, hx.1, hy.1], fun p => ?_, fun p => ?_⟩
    · simp only [coeffVec, Matrix.add_apply] at *
      rw [hx.2.1 p, hy.2.1 p]; ring
    · simp only [coeffVec, Matrix.add_apply] at *
      rw [hx.2.2 p, hy.2.2 p]; ring
  | smul c x _ hx =>
    refine ⟨by rw [Matrix.transpose_smul, hx.1], fun p => ?_, fun p => ?_⟩
    · simp only [coeffVec, Matrix.smul_apply, smul_eq_mul] at *
      rw [hx.2.1 p]; ring
    · simp only [coeffVec, Matrix.smul_apply, smul_eq_mul] at *
      rw [hx.2.2 p]; ring

lemma flipU_mulVec (v : (U × V) × (U × V) → ℂ) : flipU U V *ᵥ v = fun p => v (swU p) := by
  funext p
  simp only [flipU, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (swU p)]
  · simp [swU]
  · intro q _ hq
    rw [if_neg]
    rintro ⟨h1, h2, h3, h4⟩
    apply hq
    obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := q
    simp only [swU] at *
    simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma flipV_mulVec (v : (U × V) × (U × V) → ℂ) : flipV U V *ᵥ v = fun p => v (swV p) := by
  funext p
  simp only [flipV, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (swV p)]
  · simp [swV]
  · intro q _ hq
    rw [if_neg]
    rintro ⟨h1, h2, h3, h4⟩
    apply hq
    obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := q
    simp only [swV] at *
    simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Paa_mulVec (v : (U × V) × (U × V) → ℂ) :
    Paa U V *ᵥ v = fun p => (1 / 4 : ℂ) * (v p - v (swV p) - v (swU p) + v (swV (swU p))) := by
  have h1 : ∀ w : (U × V) × (U × V) → ℂ, (1 - flipV U V) *ᵥ w = fun p => w p - w (swV p) := by
    intro w; rw [Matrix.sub_mulVec, Matrix.one_mulVec, flipV_mulVec]; rfl
  have h2 : ∀ w : (U × V) × (U × V) → ℂ, (1 - flipU U V) *ᵥ w = fun p => w p - w (swU p) := by
    intro w; rw [Matrix.sub_mulVec, Matrix.one_mulVec, flipU_mulVec]; rfl
  unfold Paa
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma Paa_alt (K : Matrix (U × V) (U × V) ℂ) (hK : IsAA K) :
    Paa U V *ᵥ coeffVec K = coeffVec K := by
  obtain ⟨_, hU, hV⟩ := hK
  rw [Paa_mulVec]
  funext p
  rw [hV p, hU p, hV (swU p), hU p]
  ring

lemma sum_invol (σ : (U × V) × (U × V) → (U × V) × (U × V)) (hσ : Function.Involutive σ)
    (f : (U × V) × (U × V) → ℂ) : ∑ p, f (σ p) = ∑ p, f p :=
  Fintype.sum_equiv (hσ.toPerm σ) _ _ (fun p => rfl)

lemma Paa_symm (x y : (U × V) × (U × V) → ℂ) :
    star x ⬝ᵥ (Paa U V *ᵥ y) = star (Paa U V *ᵥ x) ⬝ᵥ y := by
  rw [Paa_mulVec, Paa_mulVec]
  simp only [dotProduct, Pi.star_apply, star_mul', star_add, star_sub]
  have e1 : ∑ p, star (x p) * y (swV p) = ∑ p, star (x (swV p)) * y p := by
    rw [← sum_invol swV swV_inv (fun p => star (x p) * y (swV p))]; rfl
  have e2 : ∑ p, star (x p) * y (swU p) = ∑ p, star (x (swU p)) * y p := by
    rw [← sum_invol swU swU_inv (fun p => star (x p) * y (swU p))]; rfl
  have e3 : ∑ p, star (x p) * y (swV (swU p)) = ∑ p, star (x (swV (swU p))) * y p := by
    rw [← sum_invol _ swUV_inv (fun p => star (x p) * y (swV (swU p)))]; rfl
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hf : ∀ p, star (x p) * ((1 / 4 : ℂ) * (y p - y (swV p) - y (swU p) + y (swV (swU p)))) -
      star (1 / 4 : ℂ) * (star (x p) - star (x (swV p)) - star (x (swU p)) +
        star (x (swV (swU p)))) * y p =
      (1 / 4 : ℂ) * ((star (x (swV p)) * y p - star (x p) * y (swV p)) +
        (star (x (swU p)) * y p - star (x p) * y (swU p)) +
        (star (x p) * y (swV (swU p)) - star (x (swV (swU p))) * y p)) := by
    intro p
    rw [show star (1 / 4 : ℂ) = 1 / 4 by simp]; ring
  simp only [hf]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2, e3]
  ring

lemma hs_coeff (Z K : Matrix (U × V) (U × V) ℂ) :
    hsInner Z K = star (coeffVec Z) ⬝ᵥ coeffVec K := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Pi.star_apply, coeffVec]
  rw [Fintype.sum_prod_type' (fun a b => star (Z a b) * K a b), Finset.sum_comm]

lemma frob_coeff (Z : Matrix (U × V) (U × V) ℂ) : frobSq Z = vecNormSq (coeffVec Z) := by
  unfold frobSq vecNormSq coeffVec
  rw [Fintype.sum_prod_type' (fun a b => ‖Z a b‖ ^ 2)]

/-- The Lemma 4.1 step: `|⟨Z, K⟩| ≤ ‖K‖₂/√2 · ‖Z‖₂` for symmetric rank-two `Z`. -/
lemma pair_bound (K : Matrix (U × V) (U × V) ℂ) (hK : IsAA K)
    (Z : Matrix (U × V) (U × V) ℂ) (hZ : Zᵀ = Z) (hZr : Z.rank ≤ 2) :
    ‖hsInner Z K‖ ^ 2 ≤ 1 / 2 * frobSq Z * frobSq K := by
  rw [hs_coeff, ← Paa_alt K hK, Paa_symm]
  have h1 := norm_dot_le (Paa U V *ᵥ coeffVec Z) (coeffVec K)
  have h41 := WernerNondistill.lemma_4_1 Z hZ hZr
  have e1 : ∑ x, ‖(Paa U V *ᵥ coeffVec Z) x‖ ^ 2 = vecNormSq (Paa U V *ᵥ coeffVec Z) := rfl
  have e2 : ∑ x, ‖coeffVec K x‖ ^ 2 = frobSq K := by rw [frob_coeff]; rfl
  rw [e1, e2] at h1
  have hn1 : 0 ≤ vecNormSq (Paa U V *ᵥ coeffVec Z) :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hn2 : 0 ≤ frobSq K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h2 : ‖star (Paa U V *ᵥ coeffVec Z) ⬝ᵥ coeffVec K‖ ^ 2 ≤
      vecNormSq (Paa U V *ᵥ coeffVec Z) * frobSq K := by
    have h0 := norm_nonneg (star (Paa U V *ᵥ coeffVec Z) ⬝ᵥ coeffVec K)
    calc _ ≤ (Real.sqrt (vecNormSq (Paa U V *ᵥ coeffVec Z)) * Real.sqrt (frobSq K)) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn1, Real.sq_sqrt hn2]
  calc _ ≤ vecNormSq (Paa U V *ᵥ coeffVec Z) * frobSq K := h2
    _ ≤ 1 / 2 * frobSq Z * frobSq K := mul_le_mul_of_nonneg_right h41 hn2

end alt

/-! ### Takagi vectors for the two largest singular values of a symmetric matrix -/

section takagi

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The antilinear map `Θ v = conj (K v)`. -/
def Th (K : Matrix N N ℂ) (v : N → ℂ) : N → ℂ := star (K *ᵥ v)

variable (K : Matrix N N ℂ) (hK : Kᵀ = K)

include hK in
lemma mulVec_star (u : N → ℂ) : K *ᵥ star u = star (Kᴴ *ᵥ u) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hK j) i
  simp only [Matrix.transpose_apply] at this
  rw [this]

include hK in
lemma conjT_mulVec_star (u : N → ℂ) : Kᴴ *ᵥ star u = star (K *ᵥ u) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul']
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hK j) i
  simp only [Matrix.transpose_apply] at this
  rw [this]

include hK in
lemma Th_Th (v : N → ℂ) : Th K (Th K v) = (Kᴴ * K) *ᵥ v := by
  simp only [Th]
  rw [mulVec_star K hK, star_star, Matrix.mulVec_mulVec]

include hK in
lemma A_Th (v : N → ℂ) : (Kᴴ * K) *ᵥ Th K v = Th K ((Kᴴ * K) *ᵥ v) := by
  simp only [Th]
  rw [← Matrix.mulVec_mulVec, mulVec_star K hK, Matrix.mulVec_mulVec, conjT_mulVec_star K hK]

lemma Th_add (v w : N → ℂ) : Th K (v + w) = Th K v + Th K w := by
  simp [Th, Matrix.mulVec_add]

lemma Th_real_smul (c : ℝ) (v : N → ℂ) : Th K ((c : ℂ) • v) = (c : ℂ) • Th K v := by
  simp only [Th, Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

lemma Th_I_smul (v : N → ℂ) : Th K (Complex.I • v) = (-Complex.I) • Th K v := by
  simp only [Th, Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_I]

include hK in
lemma dot_Th (u v : N → ℂ) (s : ℝ) (hu : Th K u = (s : ℂ) • u) (huv : star u ⬝ᵥ v = 0) :
    star u ⬝ᵥ Th K v = 0 := by
  have hKu : K *ᵥ u = (s : ℂ) • star u := by
    have := congrArg star hu
    simp only [Th, star_star, star_smul, Complex.star_def, Complex.conj_ofReal] at this
    rw [this]
  have e : star u ⬝ᵥ Th K v = star (u ⬝ᵥ (K *ᵥ v)) := by
    simp only [Th, dotProduct, Pi.star_apply, star_sum, star_mul']
  rw [e, Matrix.dotProduct_mulVec]
  have e2 : u ᵥ* K = K *ᵥ u := by
    rw [← Matrix.mulVec_transpose, hK]
  rw [e2, hKu, smul_dotProduct, huv]
  simp

lemma eigen_dot_real {l0 : ℝ} (u w : N → ℂ) (hu : (Kᴴ * K) *ᵥ u = (l0 : ℂ) • u) {l1 : ℝ}
    (hw : (Kᴴ * K) *ᵥ w = (l1 : ℂ) • w) : ((l0 : ℂ) - l1) * (star u ⬝ᵥ w) = 0 := by
  have hH : (Kᴴ * K).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self K
  have e1 : star u ⬝ᵥ ((Kᴴ * K) *ᵥ w) = (l1 : ℂ) * (star u ⬝ᵥ w) := by
    rw [hw, dotProduct_smul, smul_eq_mul]
  have e2 : star u ⬝ᵥ ((Kᴴ * K) *ᵥ w) = (l0 : ℂ) * (star u ⬝ᵥ w) := by
    rw [Matrix.dotProduct_mulVec]
    rw [show star u ᵥ* (Kᴴ * K) = star ((Kᴴ * K)ᴴ *ᵥ u) by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hH.eq, hu, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  rw [sub_mul, ← e1, ← e2, sub_self]

/-- Normalization of a nonzero vector. -/
lemma normalize (y : N → ℂ) (hy : y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ star ((c : ℂ) • y) ⬝ᵥ ((c : ℂ) • y) = 1 := by
  set r := (star y ⬝ᵥ y).re with hr
  have hyy : star y ⬝ᵥ y = (r : ℂ) := by
    rw [hr]
    have : (star y ⬝ᵥ y).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    exact (Complex.ext rfl (by simp [this]))
  have hr0 : 0 < r := by
    rw [hr]
    have h1 : ∀ i, 0 ≤ (star (y i) * y i).re := by
      intro i; rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp [Complex.normSq_nonneg]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hy (funext h)
    have h2 : 0 < (star (y i) * y i).re := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr hi
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i))
  refine ⟨(Real.sqrt r)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hr0), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hyy, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
  rw [this]; simp

include hK in
/-- Takagi vector in an eigenspace of `K* K`, orthogonal to a given Takagi vector. -/
lemma takagi_vec (v : N → ℂ) (hv : v ≠ 0) (lam : ℝ) (hlam : 0 ≤ lam)
    (hAv : (Kᴴ * K) *ᵥ v = (lam : ℂ) • v) (u' : N → ℂ) (s' : ℝ)
    (hu' : Th K u' = (s' : ℂ) • u') (horth : star u' ⬝ᵥ v = 0) :
    ∃ u : N → ℂ, star u ⬝ᵥ u = 1 ∧ (Kᴴ * K) *ᵥ u = (lam : ℂ) • u ∧
      Th K u = ((Real.sqrt lam : ℝ) : ℂ) • u ∧ star u' ⬝ᵥ u = 0 := by
  -- the candidate vectors
  have key : ∀ y : N → ℂ, y ≠ 0 → (Kᴴ * K) *ᵥ y = (lam : ℂ) • y →
      Th K y = ((Real.sqrt lam : ℝ) : ℂ) • y → star u' ⬝ᵥ y = 0 →
      ∃ u : N → ℂ, star u ⬝ᵥ u = 1 ∧ (Kᴴ * K) *ᵥ u = (lam : ℂ) • u ∧
        Th K u = ((Real.sqrt lam : ℝ) : ℂ) • u ∧ star u' ⬝ᵥ u = 0 := by
    intro y hy h1 h2 h3
    obtain ⟨c, _, hc⟩ := normalize y hy
    refine ⟨(c : ℂ) • y, hc, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, h1, smul_comm]
    · rw [Th_real_smul, h2, smul_comm]
    · rw [dotProduct_smul, h3, smul_zero]
  rcases eq_or_lt_of_le hlam with h0 | hpos
  · -- `lam = 0`: `K v = 0`
    subst h0
    have hKv : K *ᵥ v = 0 := by
      have hn := normsq_X K v
      rw [hAv] at hn
      simp only [Complex.ofReal_zero, zero_smul, dotProduct_zero, Complex.zero_re] at hn
      funext x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖(K *ᵥ v) y‖)).mp hn x
        (Finset.mem_univ _)
      simpa using this
    refine key v hv hAv ?_ horth
    simp [Th, hKv]
  · set sl := Real.sqrt lam with hsl
    have hs : 0 < sl := Real.sqrt_pos.mpr hpos
    have hss : sl * sl = lam := Real.mul_self_sqrt hlam
    have mk : ∀ x : N → ℂ, (Kᴴ * K) *ᵥ x = (lam : ℂ) • x → star u' ⬝ᵥ x = 0 →
        (Kᴴ * K) *ᵥ (x + ((sl⁻¹ : ℝ) : ℂ) • Th K x) = (lam : ℂ) • (x + ((sl⁻¹ : ℝ) : ℂ) • Th K x) ∧
        Th K (x + ((sl⁻¹ : ℝ) : ℂ) • Th K x) = (sl : ℂ) • (x + ((sl⁻¹ : ℝ) : ℂ) • Th K x) ∧
        star u' ⬝ᵥ (x + ((sl⁻¹ : ℝ) : ℂ) • Th K x) = 0 := by
      intro x hx hxo
      have hAT : (Kᴴ * K) *ᵥ Th K x = (lam : ℂ) • Th K x := by
        rw [A_Th K hK, hx, Th_real_smul]
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx, hAT, smul_add, smul_comm]
      · rw [Th_add, Th_real_smul, Th_Th K hK, hx, smul_add, smul_smul, smul_smul]
        rw [show ((sl⁻¹ : ℝ) : ℂ) * (lam : ℂ) = (sl : ℂ) by
          rw [← hss]; push_cast; field_simp]
        rw [show (sl : ℂ) * ((sl⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp]
        rw [one_smul, add_comm]
      · rw [dotProduct_add, dotProduct_smul, hxo, dot_Th K hK u' x s' hu' hxo, smul_zero, add_zero]
    have hIv : (Kᴴ * K) *ᵥ (Complex.I • v) = (lam : ℂ) • (Complex.I • v) := by
      rw [Matrix.mulVec_smul, hAv, smul_comm]
    have hIo : star u' ⬝ᵥ (Complex.I • v) = 0 := by rw [dotProduct_smul, horth, smul_zero]
    obtain ⟨a1, a2, a3⟩ := mk v hAv horth
    obtain ⟨b1, b2, b3⟩ := mk (Complex.I • v) hIv hIo
    by_cases hy1 : v + ((sl⁻¹ : ℝ) : ℂ) • Th K v = 0
    · have hy2 : Complex.I • v + ((sl⁻¹ : ℝ) : ℂ) • Th K (Complex.I • v) ≠ 0 := by
        intro h
        apply hv
        have e : (2 : ℂ) • v = (v + ((sl⁻¹ : ℝ) : ℂ) • Th K v) +
            (-Complex.I) • (Complex.I • v + ((sl⁻¹ : ℝ) : ℂ) • Th K (Complex.I • v)) := by
          rw [Th_I_smul]
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf
          rw [Complex.I_sq]; ring
        rw [hy1, h, smul_zero, add_zero] at e
        have := congrArg (fun w => (1 / 2 : ℂ) • w) e
        simpa [smul_smul] using this
      exact key _ hy2 b1 b2 b3
    · exact key _ hy1 a1 a2 a3

include hK in
lemma takagi_pair (hn : 2 ≤ Fintype.card N) :
    ∃ u1 u2 : N → ℂ, star u1 ⬝ᵥ u1 = 1 ∧ star u2 ⬝ᵥ u2 = 1 ∧ star u1 ⬝ᵥ u2 = 0 ∧
      Th K u1 = ((Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self K).eigenvalues₀
        ⟨0, by omega⟩) : ℝ) : ℂ) • u1 ∧
      Th K u2 = ((Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self K).eigenvalues₀
        ⟨1, by omega⟩) : ℝ) : ℂ) • u2 := by
  set hA := Matrix.isHermitian_conjTranspose_mul_self K with hhA
  set E := Fintype.equivOfCardEq (α := Fin (Fintype.card N)) (β := N) (Fintype.card_fin _)
    with hE
  set j0 : Fin (Fintype.card N) := ⟨0, by omega⟩
  set j1 : Fin (Fintype.card N) := ⟨1, by omega⟩
  set l0 := hA.eigenvalues₀ j0 with hl0
  set l1 := hA.eigenvalues₀ j1 with hl1
  set w0 : N → ℂ := ⇑(hA.eigenvectorBasis (E j0)) with hw0
  set w1 : N → ℂ := ⇑(hA.eigenvectorBasis (E j1)) with hw1
  have hev : ∀ j, (Kᴴ * K) *ᵥ (⇑(hA.eigenvectorBasis (E j)) : N → ℂ) =
      ((hA.eigenvalues₀ j : ℝ) : ℂ) • (⇑(hA.eigenvectorBasis (E j)) : N → ℂ) := by
    intro j
    rw [hA.mulVec_eigenvectorBasis, ← eig_E K j]
    rfl
  have hw0e : (Kᴴ * K) *ᵥ w0 = (l0 : ℂ) • w0 := hev j0
  have hw1e : (Kᴴ * K) *ᵥ w1 = (l1 : ℂ) • w1 := hev j1
  have hl0n : 0 ≤ l0 := by rw [hl0, ← eig_E]; exact eig_nonneg K _
  have hl1n : 0 ≤ l1 := by rw [hl1, ← eig_E]; exact eig_nonneg K _
  have horth : ∀ i j, star (⇑(hA.eigenvectorBasis i) : N → ℂ) ⬝ᵥ ⇑(hA.eigenvectorBasis j) =
      if i = j then 1 else 0 := by
    intro i j
    rw [← basis_orth hA.eigenvectorBasis i j]; rfl
  have hE01 : E j0 ≠ E j1 := by
    intro h; have := E.injective h; simp [j0, j1, Fin.ext_iff] at this
  have hw0n : w0 ≠ 0 := by
    intro h; have := horth (E j0) (E j0); rw [if_pos rfl, ← hw0, h] at this; simp at this
  have hw1n : w1 ≠ 0 := by
    intro h; have := horth (E j1) (E j1); rw [if_pos rfl, ← hw1, h] at this; simp at this
  have hw01 : star w0 ⬝ᵥ w1 = 0 := by rw [hw0, hw1, horth, if_neg hE01]
  -- first Takagi vector
  obtain ⟨u1, hu1n, hu1A, hu1T, -⟩ := takagi_vec K hK w0 hw0n l0 hl0n hw0e 0 0
    (by simp [Th]) (by simp)
  -- the second eigenvector, orthogonalized
  have hc : ((l0 : ℂ) - l1) * (star u1 ⬝ᵥ w1) = 0 := eigen_dot_real K u1 w1 hu1A hw1e
  set c1 := star u1 ⬝ᵥ w1 with hc1
  have proj_orth : ∀ x : N → ℂ, star u1 ⬝ᵥ (x - (star u1 ⬝ᵥ x) • u1) = 0 := by
    intro x
    rw [dotProduct_sub, dotProduct_smul, hu1n, smul_eq_mul, mul_one, sub_self]
  obtain ⟨v2, hv2n, hv2A, hv2o⟩ : ∃ v2 : N → ℂ, v2 ≠ 0 ∧ (Kᴴ * K) *ᵥ v2 = (l1 : ℂ) • v2 ∧
      star u1 ⬝ᵥ v2 = 0 := by
    by_cases h : w1 - c1 • u1 = 0
    · -- `w1 ∥ u1`, so `l0 = l1`
      have hc1n : c1 ≠ 0 := by
        intro h0; rw [h0, zero_smul, sub_zero] at h; exact hw1n h
      have hll : (l0 : ℂ) = l1 := by
        have := (mul_eq_zero.mp hc).resolve_right hc1n
        exact sub_eq_zero.mp this
      set c0 := star u1 ⬝ᵥ w0
      refine ⟨w0 - c0 • u1, ?_, ?_, proj_orth w0⟩
      · intro h2
        have e0 : w0 = c0 • u1 := sub_eq_zero.mp h2
        have e1 : w1 = c1 • u1 := sub_eq_zero.mp h
        have : star w0 ⬝ᵥ w1 = star c0 * c1 := by
          rw [e0, e1, star_smul, smul_dotProduct, dotProduct_smul, hu1n, smul_eq_mul,
            smul_eq_mul, mul_one]
        rw [hw01] at this
        have hc0 : c0 = 0 := by
          have := (mul_eq_zero.mp this.symm).resolve_right hc1n
          simpa using this
        rw [hc0, zero_smul] at e0
        exact hw0n e0
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw0e, hu1A, ← hll, smul_sub, smul_comm]
    · refine ⟨w1 - c1 • u1, h, ?_, proj_orth w1⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw1e, hu1A, smul_sub, smul_comm (l1 : ℂ) c1]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      have := hc
      rw [sub_mul] at this
      have h2 : (l0 : ℂ) * c1 = l1 * c1 := sub_eq_zero.mp this
      rw [mul_comm c1, h2, mul_comm]
  obtain ⟨u2, hu2n, -, hu2T, hu12⟩ := takagi_vec K hK v2 hv2n l1 hl1n hv2A u1 (Real.sqrt l0)
    hu1T hv2o
  exact ⟨u1, u2, hu1n, hu2n, hu12, hu1T, hu2T⟩

end takagi

/-! ### Assembling (44) -/

section assemble

variable {N : Type} [Fintype N] [DecidableEq N]

lemma kyfan_two (X : Matrix N N ℂ) (hn : 2 ≤ Fintype.card N) :
    kyFan2Sq X = (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ ⟨0, by omega⟩ +
      (Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues₀ ⟨1, by omega⟩ := by
  unfold kyFan2Sq
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun j : Fin (Fintype.card N) => (j : ℕ) < 2)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext j; simp [Fin.ext_iff]; omega
  rw [hf, Finset.sum_pair (by simp [Fin.ext_iff])]

lemma kyfan_zero : kyFan2Sq (0 : Matrix N N ℂ) = 0 := by
  unfold kyFan2Sq
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · have h0 : (Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix N N ℂ)).eigenvalues = 0 := by
      rw [Matrix.IsHermitian.eigenvalues_eq_zero_iff]; simp
    rw [← eig_E, h0]; rfl
  · rfl

lemma frob_two (x y : N → ℂ) (α β : ℝ) (hx : ∑ a, star (x a) * x a = 1)
    (hy : ∑ a, star (y a) * y a = 1) (hxy : ∑ a, star (x a) * y a = 0) :
    ∑ a, ∑ b, ‖(α : ℂ) * (x a * x b) + (β : ℂ) * (y a * y b)‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have hyx : ∑ a, star (y a) * x a = 0 := by
    have := congrArg star hxy
    rw [star_sum, star_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul', star_star, mul_comm]
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
    intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp only [e]
  simp only [← Complex.re_sum]
  have key : ∑ a, ∑ b, star ((α : ℂ) * (x a * x b) + (β : ℂ) * (y a * y b)) *
      ((α : ℂ) * (x a * x b) + (β : ℂ) * (y a * y b)) =
      (α : ℂ) ^ 2 * ((∑ a, star (x a) * x a) * (∑ b, star (x b) * x b)) +
      (α : ℂ) * β * ((∑ a, star (x a) * y a) * (∑ b, star (x b) * y b)) +
      (α : ℂ) * β * ((∑ a, star (y a) * x a) * (∑ b, star (y b) * x b)) +
      (β : ℂ) ^ 2 * ((∑ a, star (y a) * y a) * (∑ b, star (y b) * y b)) := by
    have hterm : ∀ a b, star ((α : ℂ) * (x a * x b) + (β : ℂ) * (y a * y b)) *
        ((α : ℂ) * (x a * x b) + (β : ℂ) * (y a * y b)) =
        (α : ℂ) ^ 2 * ((star (x a) * x a) * (star (x b) * x b)) +
        (α : ℂ) * β * ((star (x a) * y a) * (star (x b) * y b)) +
        (α : ℂ) * β * ((star (y a) * x a) * (star (y b) * x b)) +
        (β : ℂ) ^ 2 * ((star (y a) * y a) * (star (y b) * y b)) := by
      intro a b
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have hss : ∀ (c : ℂ) (f : N → ℂ), ∑ a, ∑ b, c * (f a * f b) = c * ((∑ a, f a) * (∑ b, f b)) := by
      intro c f
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    simp only [hterm, Finset.sum_add_distrib, hss]
  rw [key, hx, hy, hxy, hyx]
  simp [sq]

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Equation (44). -/
lemma part44 (K : Matrix (U × V) (U × V) ℂ) (hK : IsAA K) :
    kyFan2Sq K ≤ 1 / 2 * frobSq K := by
  have hK' := hK
  obtain ⟨hKT, hsw, -⟩ := hK'
  have hF0 : 0 ≤ frobSq K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  by_cases hn : 2 ≤ Fintype.card (U × V)
  · obtain ⟨u1, u2, h1, h2, h12, hT1, hT2⟩ := takagi_pair K hKT hn
    rw [kyfan_two K hn]
    set l0 := (Matrix.isHermitian_conjTranspose_mul_self K).eigenvalues₀ ⟨0, by omega⟩ with hl0
    set l1 := (Matrix.isHermitian_conjTranspose_mul_self K).eigenvalues₀ ⟨1, by omega⟩ with hl1
    have hl0n : 0 ≤ l0 := by rw [hl0, ← eig_E]; exact eig_nonneg K _
    have hl1n : 0 ≤ l1 := by rw [hl1, ← eig_E]; exact eig_nonneg K _
    rcases eq_or_lt_of_le (add_nonneg hl0n hl1n) with hs0 | hspos
    · rw [← hs0]; positivity
    set sv := Real.sqrt (l0 + l1) with hsv
    have hsv0 : 0 < sv := Real.sqrt_pos.mpr hspos
    have hsvsq : sv ^ 2 = l0 + l1 := Real.sq_sqrt (add_nonneg hl0n hl1n)
    set c1 := Real.sqrt l0
    set c2 := Real.sqrt l1
    have hc1 : c1 ^ 2 = l0 := Real.sq_sqrt hl0n
    have hc2 : c2 ^ 2 = l1 := Real.sq_sqrt hl1n
    set α := sv⁻¹ * c1 with hα
    set β := sv⁻¹ * c2 with hβ
    set Z : Matrix (U × V) (U × V) ℂ := Matrix.of fun a b =>
      (α : ℂ) * (star (u1 a) * star (u1 b)) + (β : ℂ) * (star (u2 a) * star (u2 b)) with hZ
    have hZT : Zᵀ = Z := by
      ext a b; simp only [hZ, Matrix.transpose_apply, Matrix.of_apply]; ring
    have hZr : Z.rank ≤ 2 := by
      have h : Z = (Matrix.of fun a (i : Fin 2) =>
          ![(α : ℂ) * star (u1 a), (β : ℂ) * star (u2 a)] i) *
          (Matrix.of fun (i : Fin 2) b => ![star (u1 b), star (u2 b)] i) := by
        ext a b
        simp only [hZ, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      rw [h]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
    have hu1s : ∑ a, star (star (u1 a)) * star (u1 a) = 1 := by
      rw [← h1]; simp only [dotProduct, Pi.star_apply, star_star]
      first | done | (refine Finset.sum_congr rfl fun a _ => ?_; ring)
    have hu2s : ∑ a, star (star (u2 a)) * star (u2 a) = 1 := by
      rw [← h2]; simp only [dotProduct, Pi.star_apply, star_star]
      first | done | (refine Finset.sum_congr rfl fun a _ => ?_; ring)
    have hu12s : ∑ a, star (star (u1 a)) * star (u2 a) = 0 := by
      have := congrArg star h12
      rw [star_zero] at this
      rw [← this]
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      first | done | (refine Finset.sum_congr rfl fun a _ => ?_; ring)
    have hZf : frobSq Z = 1 := by
      unfold frobSq
      simp only [hZ, Matrix.of_apply]
      rw [frob_two (fun a => star (u1 a)) (fun a => star (u2 a)) α β hu1s hu2s hu12s]
      rw [hα, hβ, mul_pow, mul_pow, hc1, hc2, ← mul_add, inv_pow, hsvsq,
        inv_mul_cancel₀ hspos.ne']
    have hKu : ∀ (u : U × V → ℂ) (c : ℝ), Th K u = (c : ℂ) • u → K *ᵥ u = (c : ℂ) • star u := by
      intro u c hu
      have := congrArg star hu
      simp only [Th, star_star, star_smul, Complex.star_def, Complex.conj_ofReal] at this
      exact this
    have hdot : ∀ (u : (U × V) → ℂ) (c : ℝ), star u ⬝ᵥ u = 1 → Th K u = (c : ℂ) • u →
        u ⬝ᵥ (K *ᵥ u) = c := by
      intro u c hn hu
      rw [hKu u c hu, dotProduct_smul, dotProduct_comm, hn, smul_eq_mul, mul_one]
    have hZK : hsInner Z K = (sv : ℂ) := by
      rw [hs_coeff]
      have e : star (coeffVec Z) ⬝ᵥ coeffVec K =
          (α : ℂ) * (u1 ⬝ᵥ (K *ᵥ u1)) + (β : ℂ) * (u2 ⬝ᵥ (K *ᵥ u2)) := by
        rw [show star (coeffVec Z) ⬝ᵥ coeffVec K = ∑ a, ∑ b, star (Z a b) * K a b from by
          simp only [dotProduct, coeffVec, Pi.star_apply]
          exact Fintype.sum_prod_type' (fun a b => star (Z a b) * K a b)]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [hZ, Matrix.of_apply, star_add, star_mul', star_star, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_conj]
        ring
      rw [e, hdot u1 c1 h1 hT1, hdot u2 c2 h2 hT2]
      rw [hα, hβ]
      push_cast
      have hsv' : (sv : ℂ) ≠ 0 := by exact_mod_cast hsv0.ne'
      field_simp
      have : (c1 : ℂ) ^ 2 + (c2 : ℂ) ^ 2 = (sv : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hc1, hc2, hsvsq]
        push_cast; ring
      linear_combination this
    have hb := pair_bound K hK Z hZT hZr
    rw [hZK, hZf, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsvsq] at hb
    linarith
  · -- at most one basis vector: `K = 0`
    have hsub : Subsingleton (U × V) := by
      rw [← Fintype.card_le_one_iff_subsingleton]; omega
    have hK0 : K = 0 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      have h := hsw (x, x)
      have hp : swU ((x, x) : (U × V) × (U × V)) = (x, x) := rfl
      rw [hp] at h
      simp only [coeffVec] at h
      simp only [Matrix.zero_apply]
      linear_combination h / 2
    rw [hK0, kyfan_zero]
    simp [frobSq]

end assemble

/-! ### Ky Fan for an arbitrary orthonormal pair -/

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

/-! ### Sharpness -/

section sharp

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The skew matrix `|w0⟩⟨w1| − |w1⟩⟨w0|`. -/
def Lmat (w0 w1 : W) : Matrix W W ℂ :=
  Matrix.of fun a b => (if a = w0 ∧ b = w1 then 1 else 0) - (if a = w1 ∧ b = w0 then 1 else 0)

lemma Lmat_skew (w0 w1 : W) : (Lmat w0 w1)ᵀ = -Lmat w0 w1 := by
  ext a b
  simp only [Lmat, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  have e1 : (if b = w0 ∧ a = w1 then (1 : ℂ) else 0) = if a = w1 ∧ b = w0 then 1 else 0 :=
    if_congr and_comm rfl rfl
  have e2 : (if b = w1 ∧ a = w0 then (1 : ℂ) else 0) = if a = w0 ∧ b = w1 then 1 else 0 :=
    if_congr and_comm rfl rfl
  rw [e1, e2]; ring

lemma Lmat_col1 (w0 w1 : W) (h : w0 ≠ w1) : ∑ a, ‖Lmat w0 w1 a w1‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single w0]
  · simp [Lmat, h]
  · intro a _ ha
    simp [Lmat, ha, Ne.symm h]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma Lmat_col0 (w0 w1 : W) (h : w0 ≠ w1) : ∑ a, ‖Lmat w0 w1 a w0‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single w1]
  · simp [Lmat, h, Ne.symm h]
  · intro a _ ha
    simp [Lmat, ha, h]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma Lmat_frob (w0 w1 : W) (h : w0 ≠ w1) : frobSq (Lmat w0 w1) = 2 := by
  unfold frobSq
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ a, ‖Lmat w0 w1 a b‖ ^ 2 = (if b = w1 then 1 else 0) + (if b = w0 then 1 else 0) := by
    intro b
    by_cases hb1 : b = w1
    · rw [hb1, Lmat_col1 w0 w1 h]; simp [Ne.symm h]
    · by_cases hb0 : b = w0
      · rw [hb0, Lmat_col0 w0 w1 h]; simp [h]
      · rw [if_neg hb1, if_neg hb0, add_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [Lmat, hb1, hb0]
  simp only [e, Finset.sum_add_distrib]
  simp
  norm_num

end sharp

section sharp2

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma frob_kron (A : Matrix U U ℂ) (B : Matrix V V ℂ) :
    frobSq (Matrix.kroneckerMap (· * ·) A B) = frobSq A * frobSq B := by
  unfold frobSq
  calc ∑ p : U × V, ∑ q : U × V, ‖Matrix.kroneckerMap (· * ·) A B p q‖ ^ 2
      = ∑ a, ∑ b, ∑ a', ∑ b', ‖A a a'‖ ^ 2 * ‖B b b'‖ ^ 2 := by
        simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, norm_mul, mul_pow]
    _ = ∑ a, ∑ a', ∑ b, ∑ b', ‖A a a'‖ ^ 2 * ‖B b b'‖ ^ 2 :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = (∑ a, ∑ a', ‖A a a'‖ ^ 2) * (∑ b, ∑ b', ‖B b b'‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]

lemma col_norm (A : Matrix U U ℂ) (B : Matrix V V ℂ) (j : U × V) :
    vecNormSq (Matrix.kroneckerMap (· * ·) A B *ᵥ Pi.single j 1) =
      (∑ a, ‖A a j.1‖ ^ 2) * (∑ b, ‖B b j.2‖ ^ 2) := by
  have hcol : Matrix.kroneckerMap (· * ·) A B *ᵥ Pi.single j 1 = fun x => A x.1 j.1 * B x.2 j.2 := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.kroneckerMap_apply]
  rw [hcol]
  unfold vecNormSq
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [norm_mul, mul_pow]

end sharp2

end C43aux


namespace C43aux

open WernerNondistill

section cor

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma coeff_schmidt (φ : (U × V) × (U × V) → ℂ) : coeffVec (schmidtMatrix φ) = φ := by
  funext p; rfl

lemma Paa_isAA (ψ : (U × V) × (U × V) → ℂ) : IsAA (schmidtMatrix (Paa U V *ᵥ ψ)) := by
  have hφ := Paa_mulVec (U := U) (V := V) ψ
  have hU : ∀ p, coeffVec (schmidtMatrix (Paa U V *ᵥ ψ)) (swU p) =
      -coeffVec (schmidtMatrix (Paa U V *ᵥ ψ)) p := by
    intro p
    rw [coeff_schmidt, hφ]
    show (1 / 4 : ℂ) * (ψ (swU p) - ψ (swV (swU p)) - ψ (swU (swU p)) + ψ (swV (swU (swU p)))) =
      -((1 / 4 : ℂ) * (ψ p - ψ (swV p) - ψ (swU p) + ψ (swV (swU p))))
    have e1 : swU (swU p) = p := rfl
    rw [e1]; ring
  have hV : ∀ p, coeffVec (schmidtMatrix (Paa U V *ᵥ ψ)) (swV p) =
      -coeffVec (schmidtMatrix (Paa U V *ᵥ ψ)) p := by
    intro p
    rw [coeff_schmidt, hφ]
    show (1 / 4 : ℂ) * (ψ (swV p) - ψ (swV (swV p)) - ψ (swU (swV p)) + ψ (swV (swU (swV p)))) =
      -((1 / 4 : ℂ) * (ψ p - ψ (swV p) - ψ (swU p) + ψ (swV (swU p))))
    have e1 : swV (swV p) = p := rfl
    have e2 : swU (swV p) = swV (swU p) := rfl
    have e3 : swV (swU (swV p)) = swU p := rfl
    rw [e3, e1, e2]; ring
  refine ⟨?_, hU, hV⟩
  ext a b
  simp only [Matrix.transpose_apply]
  have h1 := hU (a, b)
  have h2 := hV (swU (a, b))
  have e : swV (swU ((a, b) : (U × V) × (U × V))) = (b, a) := rfl
  rw [e] at h2
  simp only [coeffVec] at h1 h2
  rw [h2, h1, neg_neg]

lemma upper (ψ : (U × V) × (U × V) → ℂ) (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1)
    (hr : (schmidtMatrix ψ).rank ≤ 2) : (star ψ ⬝ᵥ (Paa U V *ᵥ ψ)).re ≤ 1 / 2 := by
  set φ := Paa U V *ᵥ ψ with hφdef
  set K := schmidtMatrix φ with hKdef
  set Z := schmidtMatrix ψ with hZdef
  have hAA : IsAA K := Paa_isAA ψ
  have hPP : Paa U V *ᵥ φ = φ := by
    have := Paa_alt K hAA
    rwa [hKdef, coeff_schmidt] at this
  have hpos : star ψ ⬝ᵥ φ = star φ ⬝ᵥ φ := by
    conv_rhs => rw [hφdef]
    rw [← Paa_symm, ← hφdef, hPP]
  have hz : hsInner Z K = star ψ ⬝ᵥ φ := by
    rw [hs_coeff, hZdef, hKdef, coeff_schmidt, coeff_schmidt]
  haveI : Nonempty (U × V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ p : (U × V) × (U × V), ‖ψ p‖ ^ 2 = 0 := by
      haveI : IsEmpty ((U × V) × (U × V)) := inferInstance
      simp
    rw [hψ] at this; norm_num at this
  have hZf : frobSq Z = 1 := by
    rw [frob_coeff, hZdef, coeff_schmidt]; exact hψ
  have hl21 := (WernerNondistill.lemma_2_1 K).2 ⟨Z, hr, hZf, rfl⟩
  have hk := part44 K hAA
  set a := (star φ ⬝ᵥ φ).re with ha
  have hFa : frobSq K = a := by
    rw [frob_coeff, hKdef, coeff_schmidt, ha]
    unfold vecNormSq
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hreal : star φ ⬝ᵥ φ = (a : ℂ) := by
    rw [ha]
    have : (star φ ⬝ᵥ φ).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    exact Complex.ext rfl (by simp [this])
  have ha0 : 0 ≤ a := by rw [← hFa]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  rw [hz, hpos, hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at hl21
  have h2 : a ≤ Real.sqrt (1 / 2 * a) := by
    refine hl21.trans ?_
    unfold kyFan2
    exact Real.sqrt_le_sqrt (by rw [← hFa]; exact hk)
  have h3 : a ^ 2 ≤ 1 / 2 * a := by
    have := pow_le_pow_left₀ ha0 h2 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [hpos, hreal, Complex.ofReal_re]
  nlinarith

lemma attained (hU : 2 ≤ Fintype.card U) (hV : 2 ≤ Fintype.card V) :
    ∃ ψ : (U × V) × (U × V) → ℂ, ∑ p, ‖ψ p‖ ^ 2 = 1 ∧ (schmidtMatrix ψ).rank ≤ 2 ∧
      (star ψ ⬝ᵥ (Paa U V *ᵥ ψ)).re = 1 / 2 := by
  obtain ⟨u0, u1, hu⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
  obtain ⟨v0, v1, hv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  set p1 : (U × V) × (U × V) := ((u0, v0), (u1, v1)) with hp1
  set p2 : (U × V) × (U × V) := ((u0, v1), (u1, v0)) with hp2
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hcc : star c * c = 1 / 2 := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  have h12 : p1 ≠ p2 := by
    intro h; simp [hp1, hp2] at h; exact hv h.1
  set A : Matrix (U × V) (Fin 2) ℂ := Matrix.of fun a i =>
    ![if a = (u0, v0) then c else 0, if a = (u0, v1) then -c else 0] i with hA
  set B : Matrix (Fin 2) (U × V) ℂ := Matrix.of fun i b =>
    ![if b = (u1, v1) then (1 : ℂ) else 0, if b = (u1, v0) then 1 else 0] i with hB
  set ψ : (U × V) × (U × V) → ℂ := fun q => (A * B) q.1 q.2 with hψ
  have hψe : ∀ a b, ψ (a, b) = (if a = (u0, v0) then c else 0) * (if b = (u1, v1) then 1 else 0) +
      (if a = (u0, v1) then -c else 0) * (if b = (u1, v0) then 1 else 0) := by
    intro a b
    simp only [hψ, hA, hB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hv' : (u0, v0) ≠ (u0, v1) := by intro h; simp at h; exact hv h
  have hψ1 : ψ p1 = c := by
    rw [hp1, hψe]; simp [hv, Ne.symm hv]
  have hψ2 : ψ p2 = -c := by
    rw [hp2, hψe]; simp [hv, Ne.symm hv]
  have hψ0 : ∀ q, q ≠ p1 → q ≠ p2 → ψ q = 0 := by
    intro q h1 h2
    obtain ⟨a, b⟩ := q
    rw [hψe]
    have t1 : (if a = (u0, v0) then c else 0) * (if b = (u1, v1) then (1 : ℂ) else 0) = 0 := by
      by_cases ha : a = (u0, v0)
      · by_cases hb : b = (u1, v1)
        · exact absurd (by rw [ha, hb]) h1
        · simp [hb]
      · simp [ha]
    have t2 : (if a = (u0, v1) then -c else 0) * (if b = (u1, v0) then (1 : ℂ) else 0) = 0 := by
      by_cases ha : a = (u0, v1)
      · by_cases hb : b = (u1, v0)
        · exact absurd (by rw [ha, hb]) h2
        · simp [hb]
      · simp [ha]
    rw [t1, t2, add_zero]
  have hsV1 : swV p1 = p2 := rfl
  have hsV2 : swV p2 = p1 := rfl
  have first : ∀ q q' : (U × V) × (U × V), q.1.1 = u1 → q'.1.1 = u0 → q ≠ q' := by
    intro q q' h1 h2 h; rw [h, h2] at h1; exact hu h1
  have hsU1a : swU p1 ≠ p1 := first _ _ rfl rfl
  have hsU1b : swU p1 ≠ p2 := first _ _ rfl rfl
  have hsU2a : swU p2 ≠ p1 := first _ _ rfl rfl
  have hsU2b : swU p2 ≠ p2 := first _ _ rfl rfl
  have hsUV1a : swV (swU p1) ≠ p1 := first _ _ rfl rfl
  have hsUV1b : swV (swU p1) ≠ p2 := first _ _ rfl rfl
  have hsUV2a : swV (swU p2) ≠ p1 := first _ _ rfl rfl
  have hsUV2b : swV (swU p2) ≠ p2 := first _ _ rfl rfl
  have hsum : ∀ f : (U × V) × (U × V) → ℂ, ∑ q, star (ψ q) * f q = star c * f p1 + star (-c) * f p2 := by
    intro f
    have e : ∀ q, star (ψ q) * f q = (if q = p1 then star c * f p1 else 0) +
        (if q = p2 then star (-c) * f p2 else 0) := by
      intro q
      by_cases h1 : q = p1
      · rw [h1, if_pos rfl, if_neg h12, hψ1, add_zero]
      · by_cases h2 : q = p2
        · rw [h2, if_neg (Ne.symm h12), if_pos rfl, hψ2, zero_add]
        · rw [if_neg h1, if_neg h2, hψ0 q h1 h2, star_zero, zero_mul, add_zero]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have e : ∀ q, ‖ψ q‖ ^ 2 = (star (ψ q) * ψ q).re := by
      intro q; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp only [e]
    rw [← Complex.re_sum, hsum, hψ1, hψ2, star_neg, neg_mul_neg, hcc]
    norm_num
  · have h : schmidtMatrix ψ = A * B := by
      ext a b; rfl
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · rw [show star ψ ⬝ᵥ (Paa U V *ᵥ ψ) = ∑ q, star (ψ q) * (Paa U V *ᵥ ψ) q from rfl, hsum,
      Paa_mulVec]
    simp only
    rw [hsV1, hsV2, hψ1, hψ2, hψ0 _ hsU1a hsU1b, hψ0 _ hsU2a hsU2b, hψ0 _ hsUV1a hsUV1b,
      hψ0 _ hsUV2a hsUV2b]
    have : star c * ((1 / 4 : ℂ) * (c - -c - 0 + 0)) + star (-c) * ((1 / 4 : ℂ) * (-c - c - 0 + 0)) =
        star c * c := by
      rw [star_neg]; ring
    rw [this, hcc]
    norm_num

end cor

end C43aux

open WernerNondistill C43aux in
/-- **Corollary 4.3.** If `dim U, dim V ≥ 2`, then `‖P_aa‖_S(2) = 1/2`: `1/2` is the least upper
bound of `⟨ψ, P_aa ψ⟩` over unit `ψ ∈ H ⊗ H` (`H = U ⊗ V`) of Schmidt rank at most two. -/
theorem solution {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hU : 2 ≤ Fintype.card U) (hV : 2 ≤ Fintype.card V) :
    IsLUB (sr2Values (Paa U V)) (1 / 2) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro x ⟨ψ, hψ, hr, rfl⟩
    exact upper ψ hψ hr
  · obtain ⟨ψ, hψ, hr, hval⟩ := attained (U := U) (V := V) hU hV
    have := hb ⟨ψ, hψ, hr, rfl⟩
    rwa [hval] at this
