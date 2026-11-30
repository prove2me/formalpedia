-- Prove2me | solution 1 for AgnosticTNS.Aux.S4.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:45.892607+00:00
-- url     : https://prove2.me/submissions/5d0a33f7-7886-427f-95e6-5b4f840677f7

import Mathlib
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_0e.hex_35.Def_AgnosticTNS_zeroProj
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.S4.L3

set_option linter.unusedSectionVars false

noncomputable def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

noncomputable def qf {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

variable {ι : Type} [Fintype ι]

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma star_dot_self (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma cs (p q : ι → ℂ) : ‖star p ⬝ᵥ q‖ ^ 2 ≤ nsq p * nsq q := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 p : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hp : ‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ ^ 2 = nsq p := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hq : ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖ ^ 2 = nsq q := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  calc ‖star p ⬝ᵥ q‖ ^ 2 ≤ (‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ *
        ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖) ^ 2 := by gcongr
    _ = nsq p * nsq q := by rw [mul_pow, hp, hq]

lemma dot_sum_vecMulVec {m : ℕ} (v : Fin m → ι → ℂ) (u w : ι → ℂ) :
    star u ⬝ᵥ ((∑ i, vecMulVec (v i) (star (v i))) *ᵥ w) =
      star (fun i => star (v i) ⬝ᵥ u) ⬝ᵥ (fun i => star (v i) ⬝ᵥ w) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma qf_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) : 0 ≤ qf A u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact nsq_nonneg _

lemma dot_conjT (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma qf_one [DecidableEq ι] (x : ι → ℂ) : qf (1 : Matrix ι ι ℂ) x = nsq x := by
  simp only [qf, one_mulVec, star_dot_self, Complex.ofReal_re]

lemma bessel {κ : Type} [Fintype κ] [DecidableEq κ] (y : κ → ι → ℂ)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) (w : ι → ℂ) :
    ∑ j, ‖star (y j) ⬝ᵥ w‖ ^ 2 ≤ nsq w := by
  have hon : Orthonormal ℂ (fun j => (WithLp.toLp 2 (y j) : EuclideanSpace ℂ ι)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hy]
  have h := hon.sum_inner_products_le (x := (WithLp.toLp 2 w : EuclideanSpace ℂ ι))
    (s := Finset.univ)
  simp only [EuclideanSpace.inner_toLp_toLp] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.trans (le_of_eq rfl))
  rw [dotProduct_comm]

/-! ### projectors are contractions; trace bound -/

open scoped MatrixOrder in
lemma proj_le_one [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) :
    Pᴴ * P ≤ 1 := by
  rw [Matrix.le_iff, hPh, hP]
  have h : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub, hP]; simp
  rw [← h]; exact posSemidef_conjTranspose_mul_self _

lemma tr_proj_le [DecidableEq ι] (X : Matrix ι ι ℂ) {P : Matrix ι ι ℂ} (hP : P * P = P)
    (hPh : Pᴴ = P) : |(X * P).trace.re| ≤ WildeQIT.traceNorm X :=
  (Complex.abs_re_le_norm _).trans ((BenyOreshkov.AQEC.traceNorm_dual X).2 P (proj_le_one hP hPh))

/-! ### Ky Fan -/

lemma decomp (A : Matrix ι ι ℂ) (hA : Aᴴ = A) {k : ℕ} (v : Fin k → ι → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i) (x : ι → ℂ) :
    qf A x = ∑ i, μ i * ‖star (v i) ⬝ᵥ x‖ ^ 2 +
      qf A (x - ∑ i, (star (v i) ⬝ᵥ x) • v i) := by
  set c : Fin k → ℂ := fun i => star (v i) ⬝ᵥ x with hc
  set y : ι → ℂ := ∑ i, c i • v i with hy
  set z : ι → ℂ := x - y with hzdef
  have hz : ∀ j, star (v j) ⬝ᵥ z = 0 := by
    intro j
    simp only [hzdef, hy, dotProduct_sub, dotProduct_sum, dotProduct_smul, hv, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc, sub_self]
  have hz' : ∀ j, star z ⬝ᵥ v j = 0 := by
    intro j; rw [star_dotProduct, hz, star_zero]
  have hxyz : x = y + z := by simp [hzdef]
  have h1 : star y ⬝ᵥ (A *ᵥ z) = 0 := by
    rw [hy, star_sum, sum_dotProduct]
    apply Finset.sum_eq_zero; intro i _
    rw [star_smul, smul_dotProduct]
    have : star (v i) ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [← hA, dot_conjT, hμ, star_smul, smul_dotProduct, hz, smul_zero]
    rw [this, smul_zero]
  have h2 : star z ⬝ᵥ (A *ᵥ y) = 0 := by
    rw [hy, mulVec_sum, dotProduct_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [mulVec_smul, hμ, dotProduct_smul, dotProduct_smul, hz', smul_zero, smul_zero]
  have h3 : star y ⬝ᵥ (A *ᵥ y) = ∑ i, ((μ i : ℂ) * (star (c i) * c i)) := by
    rw [hy, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, smul_dotProduct, mulVec_sum, dotProduct_sum]
    simp only [mulVec_smul, hμ, smul_smul, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have e : qf A x = qf A (y + z) := by rw [← hxyz]
  rw [e]
  simp only [qf, star_add, add_dotProduct, mulVec_add, dotProduct_add, h1, h2, h3, add_zero,
    zero_add, Complex.add_re]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma kf_one [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : Aᴴ = A) {k : ℕ} (v : Fin k → ι → ℂ)
    (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : ι → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ i * ∑ a, ‖x a‖ ^ 2)
    (i0 : Fin k) (x : ι → ℂ) :
    qf A x ≤ ∑ i, μ i * ‖star (v i) ⬝ᵥ x‖ ^ 2 +
      μ i0 * (nsq x - ∑ i, ‖star (v i) ⬝ᵥ x‖ ^ 2) := by
  have d1 := decomp A hA v μ hv hμ x
  have d2 := decomp (1 : Matrix ι ι ℂ) conjTranspose_one v (fun _ => 1) hv
    (fun i => by simp) x
  rw [qf_one, qf_one] at d2
  simp only [one_mul] at d2
  set z := x - ∑ i, (star (v i) ⬝ᵥ x) • v i with hzdef
  have hz : ∀ j, star (v j) ⬝ᵥ z = 0 := by
    intro j
    simp only [hzdef, dotProduct_sub, dotProduct_sum, dotProduct_smul, hv, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have ht : qf A z ≤ μ i0 * nsq z := htop i0 z hz
  rw [d1]
  have : nsq z = nsq x - ∑ i, ‖star (v i) ⬝ᵥ x‖ ^ 2 := by linarith
  rw [← this]; linarith

lemma kyfan [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) {k : ℕ} (v : Fin k → ι → ℂ)
    (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, A *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : ι → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ i * ∑ a, ‖x a‖ ^ 2)
    {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι → ℂ)
    (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0)
    (hcard : Fintype.card κ ≤ k) :
    ∑ j, qf A (f j) ≤ ∑ i, μ i := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    simp
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ μ hne
  have hnv : ∀ i, nsq (v i) = 1 := by
    intro i
    have := hv i i
    rw [star_dot_self, if_pos rfl] at this
    exact_mod_cast this
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    have h := qf_nonneg hA (v i)
    have : qf A (v i) = μ i := by
      simp only [qf, hμ, dotProduct_smul, star_dot_self, hnv, smul_eq_mul, Complex.ofReal_one,
        mul_one, Complex.ofReal_re]
    linarith
  have hnf : ∀ j, nsq (f j) = 1 := by
    intro j
    have := hf j j
    rw [star_dot_self, if_pos rfl] at this
    exact_mod_cast this
  set a : Fin k → κ → ℝ := fun i j => ‖star (v i) ⬝ᵥ f j‖ ^ 2 with ha
  have hB : ∀ i, ∑ j, a i j ≤ 1 := by
    intro i
    have := bessel f hf (v i)
    rw [hnv] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
    simp only [ha]; rw [star_dotProduct, norm_star]
  have hj : ∀ j, qf A (f j) ≤ ∑ i, μ i * a i j + μ i0 * (1 - ∑ i, a i j) := by
    intro j
    have := kf_one A hA.1 v μ hv hμ htop i0 (f j)
    rw [hnf] at this; exact this
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  refine hsum.trans ?_
  set B : Fin k → ℝ := fun i => ∑ j, a i j with hBdef
  have e1 : ∑ j, (∑ i, μ i * a i j + μ i0 * (1 - ∑ i, a i j)) =
      ∑ i, μ i * B i + μ i0 * ((Fintype.card κ : ℝ) - ∑ i, B i) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun j i => a i j)]
    simp only [hBdef, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [e1]
  have e2 : ∑ i, μ i - (∑ i, μ i * B i + μ i0 * ((Fintype.card κ : ℝ) - ∑ i, B i)) =
      ∑ i, (μ i - μ i0) * (1 - B i) + μ i0 * ((k : ℝ) - Fintype.card κ) := by
    have : ∑ i, (μ i - μ i0) * (1 - B i) =
        ∑ i, μ i - ∑ i, μ i * B i - μ i0 * k + μ i0 * ∑ i, B i := by
      simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this]; ring
  have h3 : 0 ≤ ∑ i, (μ i - μ i0) * (1 - B i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hi0 i (Finset.mem_univ _)])
      (by linarith [hB i])
  have h4 : 0 ≤ μ i0 * ((k : ℝ) - Fintype.card κ) :=
    mul_nonneg (hμ0 i0) (by have : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcard
                            linarith)
  linarith


/-! ### projector algebra -/

lemma tr_mul_vecMulVec (X : Matrix ι ι ℂ) (u : ι → ℂ) :
    (X * vecMulVec u (star u)).trace = star u ⬝ᵥ (X *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma proj_sum [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι → ℂ)
    (hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) (s : Finset κ) :
    (∑ j ∈ s, vecMulVec (f j) (star (f j))) * (∑ j ∈ s, vecMulVec (f j) (star (f j))) =
      ∑ j ∈ s, vecMulVec (f j) (star (f j)) ∧
    (∑ j ∈ s, vecMulVec (f j) (star (f j)))ᴴ = ∑ j ∈ s, vecMulVec (f j) (star (f j)) := by
  constructor
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : ∀ j, vecMulVec (f i) (star (f i)) * vecMulVec (f j) (star (f j)) =
        if i = j then vecMulVec (f i) (star (f i)) else 0 := by
      intro j
      rw [vecMulVec_mul_vecMulVec, hf]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [this, Finset.sum_ite_eq, hi, if_true]
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_vecMulVec, star_star]

lemma mem_range_fix {P : Matrix ι ι ℂ} (hP : P * P = P) {v : ι → ℂ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨u, rfl⟩ := hv
  simp only [mulVecLin_apply, mulVec_mulVec, hP]

lemma proj_mul_of_range [DecidableEq ι] {P PW : Matrix ι ι ℂ} (hP : P * P = P)
    (hle : LinearMap.range PW.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * PW = PW := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro z
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
  exact mem_range_fix hP (hle ⟨z, rfl⟩)

lemma range_sum_vecMulVec {k : ℕ} (v : Fin k → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    LinearMap.range (∑ j, vecMulVec (v j) (star (v j))).mulVecLin =
      Submodule.span ℂ (Set.range v) := by
  have hmv : ∀ z, (∑ j, vecMulVec (v j) (star (v j))) *ᵥ z = ∑ j, (star (v j) ⬝ᵥ z) • v j := by
    intro z
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [mulVecLin_apply, hmv]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨v j, ?_⟩
    rw [mulVecLin_apply, hmv]
    simp only [hv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- the orthogonal projector onto `span v` is `∑ v v*` -/
lemma proj_eq_sum [DecidableEq ι] {k : ℕ} (v : Fin k → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (PW : Matrix ι ι ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = Submodule.span ℂ (Set.range v)) :
    PW = ∑ j, vecMulVec (v j) (star (v j)) := by
  obtain ⟨h0, h0h⟩ := proj_sum v hv Finset.univ
  set P0 := ∑ j, vecMulVec (v j) (star (v j))
  have hr0 := range_sum_vecMulVec v hv
  have e1 : P0 * PW = PW := proj_mul_of_range h0 (by rw [hr0, hPWW])
  have e2 : PW * P0 = P0 := proj_mul_of_range hPW (by rw [hr0, hPWW])
  have e3 : PW * P0 = PW := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul, h0h, hPWh] at this
  rw [← e3, e2]

theorem lem43 {α : Type} [Fintype α] [DecidableEq α] (τ τh : Matrix α α ℂ)
    (hτ : τ.PosSemidef) (hτh : τh.PosSemidef) (r : ℕ) (η : ℝ)
    (hrank : τ.rank ≤ r) (hη : WildeQIT.traceNorm (τ - τh) ≤ η)
    (W : Submodule ℂ (α → ℂ)) (hW : AgnosticTNS.IsTopSpan τh r W)
    (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) :
    ((1 - PW) * τ).trace.re ≤ 2 * η := by
  obtain ⟨v, μ, hv, hμ, hWeq, htop⟩ := hW
  have hPW0 := proj_eq_sum v hv PW hPW hPWh (hPWW.trans hWeq)
  -- eigenbasis of τ
  set hH := hτ.1
  set f : α → α → ℂ := fun j => ⇑(hH.eigenvectorBasis j) with hfdef
  set U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hf : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0 := by
    intro i j
    have : star (f i) ⬝ᵥ f j = (star U * U) i j := by
      simp only [mul_apply, star_apply, dotProduct, Pi.star_apply]; rfl
    rw [this, hU1, one_apply]
  have hcomp : ∑ j, vecMulVec (f j) (star (f j)) = 1 := by
    rw [← hU2]; ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, mul_apply, star_apply, Pi.star_apply]; rfl
  have hker : ∀ j, hH.eigenvalues j = 0 → τ *ᵥ f j = 0 := by
    intro j hj
    have := hH.mulVec_eigenvectorBasis j
    rw [hj, zero_smul] at this; exact this
  -- trace of τh in the eigenbasis of τ
  have htrh : τh.trace = ∑ j, star (f j) ⬝ᵥ (τh *ᵥ f j) := by
    have : τh.trace = (τh * ∑ j, vecMulVec (f j) (star (f j))).trace := by
      rw [hcomp, Matrix.mul_one]
    rw [this, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => tr_mul_vecMulVec _ _
  set Nc := Finset.univ.filter (fun j => hH.eigenvalues j = 0) with hNc
  set Pc := ∑ j ∈ Nc, vecMulVec (f j) (star (f j)) with hPc
  obtain ⟨hPc1, hPc2⟩ := proj_sum f hf Nc
  set E := τ - τh with hE
  have hEPc : (E * Pc).trace = - ∑ j ∈ Nc, star (f j) ⬝ᵥ (τh *ᵥ f j) := by
    rw [hPc, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tr_mul_vecMulVec, hE, sub_mulVec, hker j (Finset.mem_filter.mp hj).2, zero_sub,
      dotProduct_neg]
  have hc : ∑ j ∈ Nc, qf τh (f j) ≤ η := by
    have h1 := tr_proj_le E hPc1 hPc2
    rw [hEPc, Complex.neg_re, Complex.re_sum, abs_neg] at h1
    have : ∑ j ∈ Nc, qf τh (f j) ≤ |∑ j ∈ Nc, (star (f j) ⬝ᵥ (τh *ᵥ f j)).re| := le_abs_self _
    exact this.trans (h1.trans hη)
  -- Ky Fan on the support of τ
  set κ := {j // hH.eigenvalues j ≠ 0}
  have hcardκ : Fintype.card κ ≤ min r (Fintype.card α) := by
    refine le_min ?_ (Fintype.card_subtype_le _)
    rw [← hH.rank_eq_card_non_zero_eigs]; exact hrank
  have hkf := kyfan τh hτh v μ hv hμ htop (fun j : κ => f j.1)
    (fun i j => by
      rw [hf]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Subtype.ext h1) h2
      · exact absurd (congrArg Subtype.val h2) h1
      · rfl) hcardκ
  have hsplit : τh.trace.re = ∑ j : κ, qf τh (f j.1) + ∑ j ∈ Nc, qf τh (f j) := by
    rw [htrh, Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => hH.eigenvalues j ≠ 0)]
    congr 1
    · rw [Finset.sum_subtype (p := fun j => hH.eigenvalues j ≠ 0) _ (fun j => by simp)]; rfl
    · rw [hNc]; congr 1; ext j; simp
  -- trace of PW τh
  have hPWtr : (τh * PW).trace.re = ∑ i, μ i := by
    rw [hPW0, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : star (v i) ⬝ᵥ v i = 1 := by rw [hv, if_pos rfl]
    rw [tr_mul_vecMulVec, hμ, dotProduct_smul, hn, smul_eq_mul, mul_one, Complex.ofReal_re]
  -- assemble
  have hQ1 : (1 - PW) * (1 - PW) = 1 - PW := by rw [sub_mul, mul_sub, mul_sub, hPW]; simp
  have hQ2 : (1 - PW)ᴴ = 1 - PW := by rw [conjTranspose_sub, conjTranspose_one, hPWh]
  have hb : ((1 - PW) * E).trace.re ≤ η := by
    rw [Matrix.trace_mul_comm]
    exact (le_abs_self _).trans ((tr_proj_le E hQ1 hQ2).trans hη)
  have ha : ((1 - PW) * τh).trace.re = τh.trace.re - (τh * PW).trace.re := by
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm PW]
  have e : (1 - PW) * τ = (1 - PW) * τh + (1 - PW) * E := by rw [hE, ← mul_add]; abel_nf
  rw [e, Matrix.trace_add, Complex.add_re, ha, hPWtr]
  linarith


/-! ### Corollary 4.4 helpers -/

lemma nsq_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : star U * U = 1) (x : ι → ℂ) :
    nsq (U *ᵥ x) = nsq x := by
  have h1 : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU, one_mulVec]
  rw [star_dot_self, star_dot_self] at h1
  exact_mod_cast h1

lemma nsq_proj' [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) = qf P z := by
  have h1 : star (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = star z ⬝ᵥ (P *ᵥ z) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose]
    rw [show star P = P from by rw [star_eq_conjTranspose, hPh], hP]
  rw [star_dot_self] at h1
  have := congrArg Complex.re h1
  simpa [qf] using this

lemma pyth [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) + nsq ((1 - P) *ᵥ z) = nsq z := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, mul_sub, mul_sub, hP]; simp
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  rw [nsq_proj' hP hPh, nsq_proj' hQ hQh]
  simp only [qf, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, star_dot_self,
    Complex.ofReal_re]
  ring

lemma proj_contract' [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P)
    (z : ι → ℂ) : nsq (P *ᵥ z) ≤ nsq z := by
  have := pyth hP hPh z
  linarith [nsq_nonneg ((1 - P) *ᵥ z)]

section tensor
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- column `b` of a bipartite vector -/
def col (Ψ : α × β → ℂ) (b : β) : α → ℂ := fun a => Ψ (a, b)

lemma kron_col (X : Matrix α α ℂ) (Ψ : α × β → ℂ) (a : α) (b : β) :
    (Matrix.kronecker X (1 : Matrix β β ℂ) *ᵥ Ψ) (a, b) = (X *ᵥ col Ψ b) a := by
  simp only [mulVec, dotProduct, kronecker, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, col]

lemma nsq_split (Ψ : α × β → ℂ) : nsq Ψ = ∑ b, nsq (col Ψ b) := by
  simp only [nsq, col, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma nsq_kron (X : Matrix α α ℂ) (Ψ : α × β → ℂ) :
    nsq (Matrix.kronecker X (1 : Matrix β β ℂ) *ᵥ Ψ) = ∑ b, nsq (X *ᵥ col Ψ b) := by
  rw [nsq_split]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [nsq, col, kron_col]

lemma ptr_cols (Ψ : α × β → ℂ) :
    WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ)) =
      ∑ b, vecMulVec (col Ψ b) (star (col Ψ b)) := by
  ext a a'
  simp only [WildeQIT.partialTraceRight, of_apply, Matrix.sum_apply, vecMulVec_apply, col,
    Pi.star_apply]

lemma ptr_psd' (Ψ : α × β → ℂ) :
    (WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ))).PosSemidef := by
  rw [ptr_cols]
  refine Finset.sum_induction _ (fun M : Matrix α α ℂ => M.PosSemidef) (fun A B hA hB => hA.add hB)
    PosSemidef.zero (fun b _ => posSemidef_vecMulVec_self_star _)

end tensor


open scoped MatrixOrder in
lemma traceNorm_eq [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have conj_mul : ∀ d e : ι → ℂ, (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
    intro d e
    have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
        U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have trace_conj : ∀ d : ι → ℂ, Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
    intro d; rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  set B : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := ι)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← hspec]
    rw [e1, conj_mul, conj_mul]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj]
  simp [Complex.ofReal_re]

lemma trace_sq_eig [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ i, hX.eigenvalues i ^ 2 := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))
  have hspec : X = U * D * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have e1 : X * X = (U * D * star U) * (U * D * star U) := by rw [← hspec]
  have e2 : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
    have : U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, e2, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, pow_two]

lemma rank_le_two (a b : ι → ℂ) :
    (vecMulVec a (star a) - vecMulVec b (star b)).rank ≤ 2 := by
  have h1 := Matrix.rank_vecMulVec_le a (star a)
  have h2 := Matrix.rank_vecMulVec_le b (star b)
  unfold Matrix.rank at h1 h2 ⊢
  calc Module.finrank ℂ (LinearMap.range (vecMulVec a (star a) - vecMulVec b (star b)).mulVecLin)
      ≤ Module.finrank ℂ ↥(LinearMap.range (vecMulVec a (star a)).mulVecLin ⊔
          LinearMap.range (vecMulVec b (star b)).mulVecLin) := by
        apply Submodule.finrank_mono
        rintro _ ⟨z, rfl⟩
        rw [mulVecLin_apply, sub_mulVec]
        exact Submodule.sub_mem_sup ⟨z, rfl⟩ ⟨z, rfl⟩
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ 2 := by omega

lemma tr_vmv (u v : ι → ℂ) : (vecMulVec u v).trace = u ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]

lemma tn_rank2 [DecidableEq ι] (a b : ι → ℂ) (ha : nsq a = 1) (hb : nsq b = 1) :
    WildeQIT.traceNorm (vecMulVec a (star a) - vecMulVec b (star b)) ≤
      2 * Real.sqrt (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
  set X := vecMulVec a (star a) - vecMulVec b (star b) with hXdef
  have hX : X.IsHermitian := by
    unfold IsHermitian
    rw [hXdef, conjTranspose_sub, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star,
      star_star]
  set c := star a ⬝ᵥ b with hc
  have hc' : star b ⬝ᵥ a = star c := by rw [star_dotProduct]
  have haa : a ⬝ᵥ star a = 1 := by
    rw [dotProduct_comm, star_dot_self, ha]; simp
  have hbb : b ⬝ᵥ star b = 1 := by
    rw [dotProduct_comm, star_dot_self, hb]; simp
  have haa' : star a ⬝ᵥ a = 1 := by rw [star_dot_self, ha]; simp
  have hbb' : star b ⬝ᵥ b = 1 := by rw [star_dot_self, hb]; simp
  have hab : a ⬝ᵥ star b = star c := by rw [dotProduct_comm, hc']
  have hba : b ⬝ᵥ star a = c := by rw [dotProduct_comm]
  have htrC : (X * X).trace = 2 - (c * star c + star c * c) := by
    simp only [hXdef, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, Matrix.trace_sub, tr_vmv,
      dotProduct_smul, smul_eq_mul, haa, hbb, haa', hbb', hab, hba, hc', ← hc]
    ring
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  have htr : (X * X).trace.re = 2 * (1 - ‖c‖ ^ 2) := by
    rw [htrC, mul_comm (star c) c, hcc]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    norm_num; ring
  have hsq := trace_sq_eig X hX
  have htn := traceNorm_eq X hX
  -- nonzero eigenvalues are at most two
  set s := Finset.univ.filter (fun i => hX.eigenvalues i ≠ 0)
  have hs : s.card ≤ 2 := by
    have := hX.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at this
    rw [← this]; exact rank_le_two a b
  have hsum : ∑ i, |hX.eigenvalues i| = ∑ i ∈ s, |hX.eigenvalues i| := by
    rw [Finset.sum_filter_of_ne]; intro i _ hi; intro h; apply hi; rw [h, abs_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |hX.eigenvalues i|)
  have hsub : ∑ i ∈ s, |hX.eigenvalues i| ^ 2 ≤ ∑ i, hX.eigenvalues i ^ 2 := by
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)
  have hcsq : ‖c‖ ^ 2 ≤ 1 := by
    have := cs a b; rw [ha, hb] at this; linarith
  set t := Real.sqrt (1 - ‖c‖ ^ 2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (by linarith)
  set T := ∑ i ∈ s, |hX.eigenvalues i|
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hT2 : T ^ 2 ≤ (2 * t) ^ 2 := by
    have h1 : T ^ 2 ≤ (s.card : ℝ) * ∑ i, hX.eigenvalues i ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have h2 : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
    have h3 : 0 ≤ ∑ i, hX.eigenvalues i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← hsq, htr] at h1 h3
    nlinarith
  rw [htn, hsum]
  nlinarith [sq_nonneg (T - 2 * t), sq_nonneg (T + 2 * t)]

lemma topspan_proj' {A : Matrix ι ι ℂ} [DecidableEq ι] {Λ : ℕ} {W : Submodule ℂ (ι → ℂ)}
    (hW : AgnosticTNS.IsTopSpan A Λ W) :
    ∃ PW : Matrix ι ι ℂ, PW * PW = PW ∧ PWᴴ = PW ∧ LinearMap.range PW.mulVecLin = W := by
  obtain ⟨v, μ, hv, -, hWeq, -⟩ := hW
  obtain ⟨h1, h2⟩ := proj_sum v hv Finset.univ
  exact ⟨_, h1, h2, (range_sum_vecMulVec v hv).trans hWeq.symm⟩

lemma nsq_smul (c : ℂ) (x : ι → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma zp_proj {m d : ℕ} (A : Finset (Fin m)) :
    zeroProj (d := d) A * zeroProj A = zeroProj A ∧ (zeroProj (d := d) A)ᴴ = zeroProj A := by
  constructor
  · unfold zeroProj; rw [diagonal_mul_diagonal]; congr 1; funext x
    by_cases h : ∀ q ∈ A, (x q : ℕ) = 0 <;> simp [h]
  · unfold zeroProj; rw [diagonal_conjTranspose]; congr 1; funext x
    by_cases h : ∀ q ∈ A, (x q : ℕ) = 0 <;> simp [h]

lemma zp_fix {m d : ℕ} (A : Finset (Fin m)) (y : (Fin m → Fin d) → ℂ)
    (hy : ∀ x, (∃ q ∈ A, (x q : ℕ) ≠ 0) → y x = 0) : zeroProj A *ᵥ y = y := by
  funext x
  unfold zeroProj
  rw [mulVec_diagonal]
  by_cases h : ∀ q ∈ A, (x q : ℕ) = 0
  · rw [if_pos h, one_mul]
  · have h' := h
    push Not at h'
    rw [if_neg h, zero_mul, hy x h']

/-- the per-column estimate behind (4.33)–(4.37) -/
lemma col_bound {m d : ℕ} (A : Finset (Fin m)) (U PW : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (hU : star U * U = 1) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hUW : ∀ v ∈ LinearMap.range PW.mulVecLin, ∀ y : Fin m → Fin d,
      (∃ q ∈ A, (y q : ℕ) ≠ 0) → (U *ᵥ v) y = 0) (c : (Fin m → Fin d) → ℂ) :
    nsq c - nsq ((1 - PW) *ᵥ c) ≤ nsq (zeroProj A *ᵥ (U *ᵥ c)) := by
  obtain ⟨hP1, hP2⟩ := zp_proj (d := d) A
  set P := zeroProj (d := d) A
  have hQ1 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, mul_sub, mul_sub, hP1]; simp
  have hQ2 : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP2]
  have h0 : (1 - P) *ᵥ (U *ᵥ (PW *ᵥ c)) = 0 := by
    have := zp_fix A _ (hUW (PW *ᵥ c) ⟨c, rfl⟩)
    rw [sub_mulVec, one_mulVec, this, sub_self]
  have hsplit : (1 - P) *ᵥ (U *ᵥ c) = (1 - P) *ᵥ (U *ᵥ ((1 - PW) *ᵥ c)) := by
    have : c = (1 - PW) *ᵥ c + PW *ᵥ c := by rw [sub_mulVec, one_mulVec, sub_add_cancel]
    conv_lhs => rw [this]
    rw [mulVec_add, mulVec_add, h0, add_zero]
  have h1 := pyth hP1 hP2 (U *ᵥ c)
  rw [nsq_unitary hU] at h1
  have h2 : nsq ((1 - P) *ᵥ (U *ᵥ c)) ≤ nsq ((1 - PW) *ᵥ c) := by
    rw [hsplit]
    exact (proj_contract' hQ1 hQ2 _).trans (le_of_eq (nsq_unitary hU _))
  linarith

end AgnosticTNS.Aux.S4.L3

open AgnosticTNS
open AgnosticTNS.Aux.S4.L3 in
theorem solution {m d : ℕ} (hd : 2 ≤ d) {β : Type} [Fintype β] [DecidableEq β]
    (Ψ : (Fin m → Fin d) × β → ℂ) (μ : ℝ) (hμdef : μ = ∑ x, ‖Ψ x‖ ^ 2) (hμ : 0 < μ)
    (r : ℕ) (hrank : (WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ))).rank ≤ r)
    (τh : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) (hτh : τh.PosSemidef) (η : ℝ)
    (hη : WildeQIT.traceNorm (WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ)) - τh) ≤ η)
    (W : Submodule ℂ ((Fin m → Fin d) → ℂ)) (hW : IsTopSpan τh r W)
    (A : Finset (Fin m)) (hA : r ≤ d ^ (m - A.card))
    (U : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin m → Fin d) ℂ)
    (hUW : ∀ v ∈ W, ∀ y : Fin m → Fin d, (∃ q ∈ A, (y q : ℕ) ≠ 0) → (U *ᵥ v) y = 0)
    (ψ : (Fin m → Fin d) × β → ℂ) (hψ : ψ = ((Real.sqrt μ : ℂ))⁻¹ • Ψ)
    (p : ℝ) (hp : p = ∑ x, ‖(Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ ψ) x‖ ^ 2)
    (ψ' : (Fin m → Fin d) × β → ℂ)
    (hψ' : ψ' = ((Real.sqrt p : ℂ))⁻¹ •
      (Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ ψ)) :
    μ - 2 * η ≤ ∑ x, ‖(Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) *ᵥ Ψ) x‖ ^ 2 ∧
    1 - 2 * η / μ ≤ p ∧
    (η < μ / 2 → WildeQIT.traceNorm (vecMulVec (Matrix.kronecker U (1 : Matrix β β ℂ) *ᵥ ψ)
        (star (Matrix.kronecker U (1 : Matrix β β ℂ) *ᵥ ψ)) - vecMulVec ψ' (star ψ')) ≤
      2 * Real.sqrt (2 * η / μ)) := by
  have hU1 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  obtain ⟨PW, hPW, hPWh, hPWW⟩ := topspan_proj' hW
  set τS := WildeQIT.partialTraceRight (vecMulVec Ψ (star Ψ)) with hτS
  have h43 := lem43 τS τh (ptr_psd' Ψ) hτh r η hrank hη W hW PW hPW hPWh hPWW
  set K := Matrix.kronecker (zeroProj A * U) (1 : Matrix β β ℂ) with hK
  have hμn : μ = nsq Ψ := hμdef
  -- (4.26)
  have hcols : ∑ b, nsq ((1 - PW) *ᵥ col Ψ b) = ((1 - PW) * τS).trace.re := by
    obtain ⟨hQ1, hQ2⟩ : (1 - PW) * (1 - PW) = 1 - PW ∧ (1 - PW)ᴴ = 1 - PW :=
      ⟨by rw [sub_mul, mul_sub, mul_sub, hPW]; simp,
        by rw [conjTranspose_sub, conjTranspose_one, hPWh]⟩
    rw [hτS, ptr_cols, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tr_mul_vecMulVec, nsq_proj' hQ1 hQ2]; rfl
  have h426 : μ - 2 * η ≤ nsq (K *ᵥ Ψ) := by
    rw [hK, nsq_kron, hμn, nsq_split]
    have hb : ∀ b, nsq (col Ψ b) - nsq ((1 - PW) *ᵥ col Ψ b) ≤
        nsq ((zeroProj A * U) *ᵥ col Ψ b) := by
      intro b
      rw [← mulVec_mulVec]
      exact col_bound A U PW hU1 hPW hPWh (by rw [hPWW]; exact hUW) (col Ψ b)
    have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hb b)
    rw [Finset.sum_sub_distrib, hcols] at this
    linarith
  -- (4.29)
  have hsμ : ‖((Real.sqrt μ : ℂ))⁻¹‖ ^ 2 = 1 / μ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hμ.le, one_div]
  have hpK : p = nsq (K *ᵥ Ψ) / μ := by
    rw [hp, hψ, mulVec_smul]
    change nsq _ = _
    rw [nsq_smul, hsμ]; ring
  have h429 : 1 - 2 * η / μ ≤ p := by
    rw [hpK, le_div_iff₀ hμ]
    have : (1 - 2 * η / μ) * μ = μ - 2 * η := by field_simp
    linarith
  refine ⟨h426, h429, ?_⟩
  -- (4.31)
  intro hημ
  have hp0 : 0 < p := by
    have : 0 < 1 - 2 * η / μ := by
      rw [sub_pos, div_lt_one hμ]; linarith
    linarith
  set a := Matrix.kronecker U (1 : Matrix β β ℂ) *ᵥ ψ with ha
  set Pk := Matrix.kronecker (zeroProj (d := d) A) (1 : Matrix β β ℂ) with hPk
  obtain ⟨hP1, hP2⟩ := zp_proj (d := d) A
  have hPk1 : Pk * Pk = Pk := by
    rw [hPk]; unfold Matrix.kronecker; rw [← mul_kronecker_mul, hP1, Matrix.mul_one]
  have hPk2 : Pkᴴ = Pk := by
    rw [hPk]; unfold Matrix.kronecker; rw [conjTranspose_kronecker, hP2, conjTranspose_one]
  have hKa : K *ᵥ ψ = Pk *ᵥ a := by
    rw [ha, mulVec_mulVec, hPk, hK]; unfold Matrix.kronecker
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hψn : nsq ψ = 1 := by
    rw [hψ, nsq_smul, hsμ, ← hμn]; field_simp
  have hUk : star (Matrix.kronecker U (1 : Matrix β β ℂ)) * Matrix.kronecker U 1 = 1 := by
    unfold Matrix.kronecker
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← star_eq_conjTranspose, hU1, Matrix.mul_one, one_kronecker_one]
  have han : nsq a = 1 := by rw [ha, nsq_unitary hUk, hψn]
  have hpPa : p = nsq (Pk *ᵥ a) := by rw [hp, hKa]; rfl
  -- ⟨a, P a⟩ = p
  have hdot : star a ⬝ᵥ (Pk *ᵥ a) = (p : ℂ) := by
    have e1 : star a ⬝ᵥ (Pk *ᵥ a) = star (Pk *ᵥ a) ⬝ᵥ (Pk *ᵥ a) := by
      conv_lhs => rw [← hPk1, ← mulVec_mulVec]
      conv_lhs => rw [← hPk2]
      rw [dot_conjT, hPk2]
    rw [e1, star_dot_self, ← hpPa]
  set t : ℂ := ((Real.sqrt p : ℂ))⁻¹ with ht
  have htn : ‖t‖ ^ 2 = 1 / p := by
    rw [ht, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hp0.le, one_div]
  have hψ'eq : ψ' = t • (Pk *ᵥ a) := by rw [hψ', hKa]
  have hψ'n : nsq ψ' = 1 := by
    rw [hψ'eq, nsq_smul, htn, ← hpPa]; field_simp
  have hov : ‖star a ⬝ᵥ ψ'‖ ^ 2 = p := by
    rw [hψ'eq, dotProduct_smul, hdot, smul_eq_mul, norm_mul, mul_pow, htn, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    field_simp
  have hmain := tn_rank2 a ψ' han hψ'n
  rw [hov] at hmain
  refine hmain.trans ?_
  have : 1 - p ≤ 2 * η / μ := by linarith
  have := Real.sqrt_le_sqrt this
  linarith
