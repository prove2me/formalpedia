-- Prove2me | solution 1 for AgnosticTNS.Aux.P374.approx_top_subspace_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:48:12.184356+00:00
-- url     : https://prove2.me/submissions/89bf1430-13d9-4dea-abe0-7f545715c151

import Mathlib
import Definitions.hex_e0.hex_e7.Def_AgnosticTNS_expVal
import Definitions.hex_61.hex_0b.Def_AgnosticTNS_opNorm
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.P374pf

noncomputable def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

noncomputable def qf {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

variable {ι : Type} [Fintype ι]

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma star_dot_self (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma nsq_eq_zero {x : ι → ℂ} (h : nsq x = 0) : x = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h i (Finset.mem_univ _)
  simpa using this

lemma nsq_smul (c : ℂ) (x : ι → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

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

lemma psd_cs {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u w : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ w)‖ ^ 2 ≤ qf A u * qf A w := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have h1 := cs (fun i => star (v i) ⬝ᵥ u) (fun i => star (v i) ⬝ᵥ w)
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact h1

lemma qf_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) : 0 ≤ qf A u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  exact nsq_nonneg _

lemma qf_le_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι → ℂ) :
    qf A u ≤ A.trace.re * nsq u := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  have htr : (∑ i, vecMulVec (v i) (star (v i))).trace.re = ∑ i, nsq (v i) := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ v i := by
      simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, star_dot_self, Complex.ofReal_re]
  rw [htr, Finset.sum_mul]
  unfold nsq
  refine Finset.sum_le_sum fun i _ => ?_
  have := cs (v i) u
  rw [← norm_pow] at this
  calc ‖star (v i) ⬝ᵥ u‖ ^ 2 ≤ nsq (v i) * nsq u := cs (v i) u
    _ = _ := rfl

lemma qf_smul (A : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) : qf A (c • x) = ‖c‖ ^ 2 * qf A x := by
  simp only [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.re_ofReal_mul]

lemma dot_conjT (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

lemma psd_sq {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, qf A x ≤ b * nsq x) (x : ι → ℂ) : nsq (A *ᵥ x) ≤ b ^ 2 * nsq x := by
  have hN : nsq (A *ᵥ x) ^ 2 ≤ qf A (A *ᵥ x) * qf A x := by
    have h1 := psd_cs hA (A *ᵥ x) x
    rwa [star_dot_self, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 := h (A *ᵥ x)
  have h3 := h x
  have q0 := qf_nonneg hA x
  have n0 := nsq_nonneg (A *ᵥ x)
  rcases n0.lt_or_eq with hpos | hzero
  · have : nsq (A *ᵥ x) ≤ b * qf A x := by
      have := hN.trans (mul_le_mul_of_nonneg_right h2 q0)
      nlinarith
    nlinarith
  · rw [← hzero]; have := nsq_nonneg x; positivity


lemma nsq_mulVec_le_frob {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) (x : ι → ℂ) :
    nsq (M *ᵥ x) ≤ (∑ i, nsq (star (M i))) * nsq x := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := cs (star (M i)) x
  rw [star_star] at this
  exact this

lemma opNorm_bdd {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) :
    BddAbove ((fun x : ι → ℂ => Real.sqrt (∑ i, ‖(M *ᵥ x) i‖ ^ 2)) '' {x | ∑ j, ‖x j‖ ^ 2 ≤ 1}) := by
  refine ⟨Real.sqrt (∑ i, nsq (star (M i))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply Real.sqrt_le_sqrt
  have h := nsq_mulVec_le_frob M x
  have h0 : 0 ≤ ∑ i, nsq (star (M i)) := Finset.sum_nonneg fun i _ => nsq_nonneg _
  calc (∑ i, ‖(M *ᵥ x) i‖ ^ 2) = nsq (M *ᵥ x) := rfl
    _ ≤ _ := h
    _ ≤ (∑ i, nsq (star (M i))) * 1 := mul_le_mul_of_nonneg_left hx h0
    _ = _ := mul_one _

lemma opNorm_nonneg {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) : 0 ≤ opNorm M := by
  unfold opNorm
  refine le_trans ?_ (le_csSup (opNorm_bdd M) ⟨0, by simp, rfl⟩)
  exact Real.sqrt_nonneg _

lemma opNorm_le_of {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, nsq (M *ᵥ x) ≤ c ^ 2 * nsq x) : opNorm M ≤ c := by
  unfold opNorm
  apply csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩)
  rintro _ ⟨x, hx, rfl⟩
  calc Real.sqrt (∑ i, ‖(M *ᵥ x) i‖ ^ 2) ≤ Real.sqrt (c ^ 2 * 1) := by
        apply Real.sqrt_le_sqrt
        exact (h x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    _ = c := by rw [mul_one, Real.sqrt_sq hc]

lemma nsq_mulVec_le_opNorm {κ : Type} [Fintype κ] (M : Matrix κ ι ℂ) (x : ι → ℂ) :
    nsq (M *ᵥ x) ≤ opNorm M ^ 2 * nsq x := by
  rcases (nsq_nonneg x).lt_or_eq with hpos | hzero
  · set t := Real.sqrt (nsq x) with ht
    have tpos : 0 < t := Real.sqrt_pos.mpr hpos
    have htt : t ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)
    set y : ι → ℂ := ((t⁻¹ : ℝ) : ℂ) • x
    have hy : nsq y = 1 := by
      rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr tpos),
        inv_pow, htt, inv_mul_cancel₀ hpos.ne']
    have hle : Real.sqrt (nsq (M *ᵥ y)) ≤ opNorm M :=
      le_csSup (opNorm_bdd M) ⟨y, by show nsq y ≤ 1; rw [hy], rfl⟩
    have hMy : nsq (M *ᵥ y) = t⁻¹ ^ 2 * nsq (M *ᵥ x) := by
      rw [mulVec_smul, nsq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr tpos)]
    have h2 : nsq (M *ᵥ y) ≤ opNorm M ^ 2 := by
      have := Real.sqrt_le_sqrt (le_refl (nsq (M *ᵥ y)))
      calc nsq (M *ᵥ y) = Real.sqrt (nsq (M *ᵥ y)) ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
        _ ≤ opNorm M ^ 2 := by gcongr
    rw [hMy] at h2
    rw [← htt]
    have : nsq (M *ᵥ x) = t ^ 2 * (t⁻¹ ^ 2 * nsq (M *ᵥ x)) := by
      field_simp
    rw [this]
    nlinarith [sq_nonneg t]
  · have hx : x = 0 := nsq_eq_zero hzero.symm
    subst hx
    simp [nsq]

lemma abs_qf_le_opNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) : |qf A x| ≤ opNorm A * nsq x := by
  have h1 := cs x (A *ᵥ x)
  have h2 := nsq_mulVec_le_opNorm A x
  have h0 := opNorm_nonneg A
  have hn := nsq_nonneg x
  have h3 : ‖star x ⬝ᵥ (A *ᵥ x)‖ ^ 2 ≤ (opNorm A * nsq x) ^ 2 := by
    calc _ ≤ nsq x * nsq (A *ᵥ x) := h1
      _ ≤ nsq x * (opNorm A ^ 2 * nsq x) := mul_le_mul_of_nonneg_left h2 hn
      _ = _ := by ring
  have h4 : ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ opNorm A * nsq x :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  exact (Complex.abs_re_le_norm _).trans h4

open scoped MatrixOrder in
lemma nsq_mulVec_le_traceNorm [DecidableEq ι] (E : Matrix ι ι ℂ) (x : ι → ℂ) :
    nsq (E *ᵥ x) ≤ WildeQIT.traceNorm E ^ 2 * nsq x := by
  set S := CFC.sqrt (Eᴴ * E) with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hEE : (0 : Matrix ι ι ℂ) ≤ Eᴴ * E :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self E)
  have hSS : S * S = Eᴴ * E := CFC.sqrt_mul_sqrt_self _ hEE
  have htn : WildeQIT.traceNorm E = S.trace.re := rfl
  have hEx : nsq (E *ᵥ x) = nsq (S *ᵥ x) := by
    have e1 : ((nsq (E *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ ((Eᴴ * E) *ᵥ x) := by
      rw [← star_dot_self, ← mulVec_mulVec, dot_conjT]
    have e2 : ((nsq (S *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ ((S * S) *ᵥ x) := by
      rw [← star_dot_self, ← mulVec_mulVec]
      conv_rhs => rw [← hS.1.eq]
      rw [dot_conjT, hS.1.eq]
    rw [hSS] at e2
    exact_mod_cast e1.trans e2.symm
  rw [hEx, htn]
  have htr0 : 0 ≤ S.trace.re := by
    have := hS.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  exact psd_sq hS htr0 (fun y => qf_le_trace hS y) x

lemma opNorm_le_traceNorm [DecidableEq ι] (E : Matrix ι ι ℂ) :
    opNorm E ≤ WildeQIT.traceNorm E := by
  have h0 : 0 ≤ WildeQIT.traceNorm E := by
    have := nsq_mulVec_le_traceNorm E
    -- traceNorm is the trace of a PSD matrix
    open scoped MatrixOrder in
    have hS : (CFC.sqrt (Eᴴ * E)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact (Complex.nonneg_iff.mp hS.trace_nonneg).1
  exact opNorm_le_of E h0 (nsq_mulVec_le_traceNorm E)



lemma bessel {k : ℕ} (y : Fin k → ι → ℂ)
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

lemma trace_sum_vecMulVec {m : ℕ} (v : Fin m → ι → ℂ) :
    (∑ i, vecMulVec (v i) (star (v i))).trace.re = ∑ i, nsq (v i) := by
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ v i := by
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, star_dot_self, Complex.ofReal_re]

lemma sum_qf_le_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {k : ℕ} (y : Fin k → ι → ℂ)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0) :
    ∑ j, qf A (y j) ≤ A.trace.re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [qf, dot_sum_vecMulVec, star_dot_self, Complex.ofReal_re]
  rw [trace_sum_vecMulVec]
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have := bessel y hy (v i)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
  rw [star_dotProduct, norm_star]

lemma qf_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) : qf (A - B) x = qf A x - qf B x := by
  simp only [qf, sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma qf_one [DecidableEq ι] (x : ι → ℂ) : qf (1 : Matrix ι ι ℂ) x = nsq x := by
  simp only [qf, one_mulVec, star_dot_self, Complex.ofReal_re]

lemma qf_conj (A Q : Matrix ι ι ℂ) (x : ι → ℂ) : qf (Qᴴ * A * Q) x = qf A (Q *ᵥ x) := by
  simp only [qf]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_conjT]

lemma nsq_proj [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) = qf P z := by
  have : qf P z = qf (Pᴴ * 1 * P) z := by rw [hPh, mul_one, hP]
  rw [this, qf_conj, qf_one]

lemma proj_contract [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (z : ι → ℂ) :
    nsq (P *ᵥ z) ≤ nsq z := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hP]; simp
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have h1 := nsq_proj hQ hQh z
  rw [qf_sub, qf_one, ← nsq_proj hP hPh] at h1
  linarith [nsq_nonneg ((1 - P) *ᵥ z)]

lemma top_core_unit {α : Type} [Fintype α] (σ σh : Matrix α α ℂ) (hσ : σ.PosSemidef) {γ : ℝ}
    (hγ : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y) {k : ℕ}
    (v : Fin k → α → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, σh *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : α → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (σh *ᵥ x)).re ≤ μ i * nsq x)
    (x : α → ℂ) (hx : ∀ j, star (v j) ⬝ᵥ x = 0) (hx1 : nsq x = 1) :
    qf σ x ≤ σ.trace.re / (k + 1) + 2 * γ := by
  let y : Fin (k + 1) → α → ℂ := Fin.snoc (α := fun _ => α → ℂ) v x
  have hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0 := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [y, Fin.snoc_last, if_true, star_dot_self, hx1]; simp
      | cast b =>
        simp only [y, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_ne_last b).symm, star_dotProduct, hx b, star_zero]
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        simp only [y, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_ne_last a), hx a]
      | cast b =>
        simp only [y, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hv a b
  have hsum := sum_qf_le_trace hσ y hy
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [y, Fin.snoc_castSucc, Fin.snoc_last] at hsum
  set t := qf σh x with ht
  have hnv : ∀ a, nsq (v a) = 1 := by
    intro a; have := hv a a; rw [if_pos rfl, star_dot_self] at this; exact_mod_cast this
  have hva : ∀ a, t - γ ≤ qf σ (v a) := by
    intro a
    have h1 : qf σh (v a) = μ a := by
      simp only [qf, hμ, dotProduct_smul, smul_eq_mul]
      rw [hv a a, if_pos rfl, mul_one, Complex.ofReal_re]
    have h2 : t ≤ μ a := by
      have := htop a x hx
      rw [hx1, mul_one] at this
      exact this
    have h3 := (abs_le.mp (hγ (v a))).1
    rw [hnv, mul_one] at h3
    linarith
  have hx2 := abs_le.mp (hγ x)
  rw [hx1, mul_one] at hx2
  have hlow : (k : ℝ) * (t - γ) ≤ ∑ a : Fin k, qf σ (v a) := by
    have := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin k))) => hva a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h4 : t - γ ≤ σ.trace.re / (k + 1) := by
    rw [le_div_iff₀ hk]; nlinarith
  linarith

lemma top_core {α : Type} [Fintype α] (σ σh : Matrix α α ℂ) (hσ : σ.PosSemidef) {γ : ℝ}
    (hγ : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y) {k : ℕ}
    (v : Fin k → α → ℂ) (μ : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hμ : ∀ i, σh *ᵥ v i = (μ i : ℂ) • v i)
    (htop : ∀ i (x : α → ℂ), (∀ j, star (v j) ⬝ᵥ x = 0) →
      (star x ⬝ᵥ (σh *ᵥ x)).re ≤ μ i * nsq x)
    (x : α → ℂ) (hx : ∀ j, star (v j) ⬝ᵥ x = 0) :
    qf σ x ≤ (σ.trace.re / (k + 1) + 2 * γ) * nsq x := by
  rcases (nsq_nonneg x).lt_or_eq with hpos | hzero
  · set t := Real.sqrt (nsq x)
    have tpos : 0 < t := Real.sqrt_pos.mpr hpos
    have htt : t ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)
    set x' : α → ℂ := ((t⁻¹ : ℝ) : ℂ) • x
    have hx'1 : nsq x' = 1 := by
      rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr tpos),
        inv_pow, htt, inv_mul_cancel₀ hpos.ne']
    have hx' : ∀ j, star (v j) ⬝ᵥ x' = 0 := by
      intro j; simp only [x', dotProduct_smul, hx j, smul_zero]
    have h := top_core_unit σ σh hσ hγ v μ hv hμ htop x' hx' hx'1
    have hxx : x = ((t : ℝ) : ℂ) • x' := by
      simp only [x', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ tpos.ne', Complex.ofReal_one,
        one_smul]
    calc qf σ x = t ^ 2 * qf σ x' := by
          conv_lhs => rw [hxx]
          rw [qf_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tpos]
      _ = qf σ x' * nsq x := by rw [htt, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (nsq_nonneg x)
  · have hx0 : x = 0 := nsq_eq_zero hzero.symm
    subst hx0
    simp [qf, nsq]

lemma mem_range_fix {P : Matrix ι ι ℂ} (hP : P * P = P) {v : ι → ℂ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨u, rfl⟩ := hv
  simp only [mulVecLin_apply, mulVec_mulVec, hP]

theorem lemma_3_2_core {α : Type} [Fintype α] [DecidableEq α] (σ σh : Matrix α α ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (γ : ℝ)
    (hγ : opNorm (σ - σh) ≤ γ) (Λ : ℕ) (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan σh Λ W)
    (PW : Matrix α α ℂ) (hPW : PW * PW = PW) (hPWh : PWᴴ = PW)
    (hPWW : LinearMap.range PW.mulVecLin = W) :
    (1 ≤ Λ → Λ < Fintype.card α →
      opNorm ((1 - PW) * σ * (1 - PW)) ≤ σ.trace.re / (Λ + 1) + 2 * γ ∧
        σ.trace.re / (Λ + 1) + 2 * γ ≤ 1 / (Λ + 1) + 2 * γ) ∧
    (Fintype.card α ≤ Λ → 1 - PW = 0 ∧ opNorm ((1 - PW) * σ * (1 - PW)) = 0) := by
  obtain ⟨v, μ, hv, hμ, hWeq, htop⟩ := hW
  have hγ0 : 0 ≤ γ := (opNorm_nonneg _).trans hγ
  have htr0 : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  have hγq : ∀ y, |qf σ y - qf σh y| ≤ γ * nsq y := by
    intro y; rw [← qf_sub]
    exact (abs_qf_le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hγ (nsq_nonneg y))
  have hvW : ∀ j, PW *ᵥ v j = v j := by
    intro j; apply mem_range_fix hPW; rw [hPWW, hWeq]; exact Submodule.subset_span ⟨j, rfl⟩
  set Q := 1 - PW with hQdef
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, conjTranspose_one, hPWh]
  have hQQ : Q * Q = Q := by rw [hQdef, sub_mul, mul_sub, mul_sub, hPW]; simp
  refine ⟨fun hΛ1 hΛ => ?_, fun hΛ => ?_⟩
  · have hk : min Λ (Fintype.card α) = Λ := min_eq_left hΛ.le
    have hb0 : 0 ≤ σ.trace.re / (Λ + 1) + 2 * γ := by positivity
    have hA : (Q * σ * Q).PosSemidef := by
      have := hσ.conjTranspose_mul_mul_same Q; rwa [hQh] at this
    refine ⟨?_, by gcongr⟩
    apply opNorm_le_of _ hb0
    apply psd_sq hA hb0
    intro z
    have e1 : qf (Q * σ * Q) z = qf σ (Q *ᵥ z) := by
      have := qf_conj σ Q z; rwa [hQh] at this
    have hperp : ∀ j, star (v j) ⬝ᵥ (Q *ᵥ z) = 0 := by
      intro j
      rw [← hQh, dot_conjT, hQdef, sub_mulVec, one_mulVec, hvW, sub_self, star_zero,
        zero_dotProduct]
    have h := top_core σ σh hσ hγq v μ hv hμ htop (Q *ᵥ z) hperp
    rw [hk] at h
    rw [e1]
    exact h.trans (mul_le_mul_of_nonneg_left (proj_contract hQQ hQh z) hb0)
  · have hk : min Λ (Fintype.card α) = Fintype.card α := min_eq_right hΛ
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrArg (fun w => star (v i) ⬝ᵥ w) hg
      simp only [dotProduct_sum, dotProduct_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct_zero] at this
      exact this
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
      apply hli.span_eq_top_of_card_eq_finrank'
      rw [Fintype.card_fin, hk, Module.finrank_fintype_fun_eq_card]
    have hPW1 : PW = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro z
      have hz : z ∈ LinearMap.range PW.mulVecLin := by rw [hPWW, hWeq, hspan]; trivial
      rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply]
      exact mem_range_fix hPW hz
    have hQ0 : Q = 0 := by rw [hQdef, hPW1, sub_self]
    refine ⟨hQ0, le_antisymm ?_ (opNorm_nonneg _)⟩
    rw [hQ0, zero_mul, zero_mul]
    apply opNorm_le_of _ le_rfl
    intro x; simp [nsq]



open scoped Matrix.Norms.L2Operator

lemma nsq_eq (x : ι → ℂ) : nsq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rfl

lemma opNorm_eq [DecidableEq ι] (M : Matrix ι ι ℂ) : opNorm M = ‖M‖ := by
  apply le_antisymm
  · apply opNorm_le_of M (norm_nonneg _)
    intro x
    rw [nsq_eq, nsq_eq, ← mul_pow]
    have := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  · rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg M)
    intro x
    have h := nsq_mulVec_le_opNorm M (WithLp.ofLp x)
    rw [nsq_eq, nsq_eq, ← mul_pow] at h
    have h' := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg M) (norm_nonneg _))
      (by norm_num : (2:ℕ) ≠ 0)).1 h
    exact h'

end AgnosticTNS.P374pf

open scoped Matrix.Norms.L2Operator
open AgnosticTNS AgnosticTNS.P374pf in
theorem solution {α : Type} [Fintype α] [DecidableEq α] (σ σh H : Matrix α α ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (γ ν : ℝ)
    (hγ : opNorm (σ - σh) ≤ γ / 2) (hν : opNorm (H - σh) ≤ ν) (Λ : ℕ) (hΛ : 1 ≤ Λ)
    (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan H Λ W)
    (Q : Matrix α α ℂ) (hQ : Q * Q = Q) (hQh : Qᴴ = Q)
    (hQW : LinearMap.range Q.mulVecLin = W) :
    opNorm ((1 - Q) * σ * (1 - Q)) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) := by
  have htri : opNorm (σ - H) ≤ γ / 2 + ν := by
    rw [opNorm_eq] at hγ hν ⊢
    calc ‖σ - H‖ = ‖(σ - σh) + -(H - σh)‖ := by congr 1; abel
      _ ≤ ‖σ - σh‖ + ‖-(H - σh)‖ := norm_add_le _ _
      _ = ‖σ - σh‖ + ‖H - σh‖ := by rw [norm_neg]
      _ ≤ γ / 2 + ν := by linarith
  have hc := lemma_3_2_core σ H hσ htr (γ / 2 + ν) htri Λ W hW Q hQ hQh hQW
  by_cases hcard : Λ < Fintype.card α
  · obtain ⟨h1, h2⟩ := hc.1 hΛ hcard
    linarith
  · push Not at hcard
    rw [(hc.2 hcard).2]
    have h0 : 0 ≤ γ / 2 + ν := (opNorm_nonneg _).trans htri
    positivity
