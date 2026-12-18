-- Prove2me | solution 1 for ShadowIncapacity.lemma_S6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:02:29.052494+00:00
-- url     : https://prove2.me/submissions/e2a71998-ebb8-4b15-8b71-481f2ea4bfd3

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace S6Aux

lemma integral_invLogMean (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..1, 1 / (t * x + (1 - t) * y) = invLogMean x y := by
  unfold invLogMean
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have : ∀ t : ℝ, t * x + (1 - t) * x = x := by intro t; ring
    simp only [this]
    simp
  · rw [if_neg hxy]
    have e : ∀ t : ℝ, t * x + (1 - t) * y = y + (x - y) * t := by intro t; ring
    simp only [e]
    rw [intervalIntegral.integral_comp_add_mul (f := fun u => 1 / u) (sub_ne_zero.mpr hxy) y]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
    simp only [one_div]
    rw [integral_inv_of_pos hy hx, Real.log_div hx.ne' hy.ne', smul_eq_mul]
    field_simp

variable {B : Type} [Fintype B] [DecidableEq B]

/-- `K_t = t L_σ + (1 - t) R_σ`. -/
def Kop (σ : Op B) (t : ℝ) (X : Op B) : Op B := (t : ℂ) • (σ * X) + ((1 - t : ℝ) : ℂ) • (X * σ)

/-- The inverse of `K_t` in an eigenbasis of `σ`. -/
noncomputable def Fop (σ : Op B) (hσ : σ.IsHermitian) (t : ℝ) (X : Op B) : Op B :=
  (hσ.eigenvectorUnitary : Op B) *
    (Matrix.of fun i j => (star (hσ.eigenvectorUnitary : Op B) * X * (hσ.eigenvectorUnitary : Op B)) i j /
      ((t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j : ℝ) : ℂ)) *
    star (hσ.eigenvectorUnitary : Op B)

lemma spec (σ : Op B) (hσ : σ.IsHermitian) :
    σ = (hσ.eigenvectorUnitary : Op B) * diagonal (fun i => ((hσ.eigenvalues i : ℝ) : ℂ)) *
      star (hσ.eigenvectorUnitary : Op B) := by
  have := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma denom_pos (σ : Op B) (hσ : σ.PosDef) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : B) :
    0 < t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j := by
  have hi := hσ.eigenvalues_pos i
  have hj := hσ.eigenvalues_pos j
  obtain ⟨h0, h1⟩ := ht
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [hj]
  · have : 0 < t * hσ.1.eigenvalues i := mul_pos h hi
    have : 0 ≤ (1 - t) * hσ.1.eigenvalues j := mul_nonneg (by linarith) hj.le
    linarith

lemma KF (σ : Op B) (hσ : σ.PosDef) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Op B) :
    Kop σ t (Fop σ hσ.1 t X) = X := by
  set U : Op B := (hσ.1.eigenvectorUnitary : Op B) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set d : B → ℂ := fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ) with hd
  set M : Op B := Matrix.of fun i j => (star U * X * U) i j /
      ((t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j : ℝ) : ℂ) with hM
  have hF : Fop σ hσ.1 t X = U * M * star U := rfl
  have hσ' : σ = U * diagonal d * star U := spec σ hσ.1
  have hDM : (t : ℂ) • (diagonal d * M) + ((1 - t : ℝ) : ℂ) • (M * diagonal d) = star U * X * U := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hM, Matrix.of_apply, hd]
    have hne : ((t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (denom_pos σ hσ t ht i j).ne'
    field_simp
    push_cast
    ring
  unfold Kop
  rw [hF, hσ']
  have e1 : U * diagonal d * star U * (U * M * star U) = U * (diagonal d * M) * star U := by
    calc U * diagonal d * star U * (U * M * star U)
        = U * diagonal d * (star U * U) * M * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
  have e2 : U * M * star U * (U * diagonal d * star U) = U * (M * diagonal d) * star U := by
    calc U * M * star U * (U * diagonal d * star U)
        = U * M * (star U * U) * diagonal d * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
  rw [e1, e2]
  have e3 : (t : ℂ) • (U * (diagonal d * M) * star U) +
      ((1 - t : ℝ) : ℂ) • (U * (M * diagonal d) * star U) =
      U * ((t : ℂ) • (diagonal d * M) + ((1 - t : ℝ) : ℂ) • (M * diagonal d)) * star U := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e3, hDM]
  calc U * (star U * X * U) * star U = (U * star U) * X * (U * star U) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [hU2, Matrix.one_mul, Matrix.mul_one]

lemma conj_re {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have : Bᴴ * A = (Aᴴ * B)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [this, Matrix.trace_conjTranspose]
  simp

lemma Kself {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (hω : ω.IsHermitian) (t : ℝ)
    (A B : Op E) : (Aᴴ * Kop ω t B).trace = ((Kop ω t A)ᴴ * B).trace := by
  unfold Kop
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hω.eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  · rw [Matrix.mul_assoc]
  · congr 1
    calc (Aᴴ * (B * ω)).trace = ((B * ω) * Aᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (B * (ω * Aᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = ((ω * Aᴴ) * B).trace := Matrix.trace_mul_comm _ _

lemma Kpos {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (hω : ω.PosSemidef) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : Op E) : 0 ≤ (Aᴴ * Kop ω t A).trace.re := by
  unfold Kop
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  have h1 : 0 ≤ (Aᴴ * (ω * A)).trace.re := by
    rw [← Matrix.mul_assoc]
    exact (Complex.le_def.mp (hω.conjTranspose_mul_mul_same A).trace_nonneg).1
  have h2 : 0 ≤ (Aᴴ * (A * ω)).trace.re := by
    have : (Aᴴ * (A * ω)).trace = (A * ω * Aᴴ).trace := Matrix.trace_mul_comm _ _
    rw [this]
    exact (Complex.le_def.mp (hω.mul_mul_conjTranspose_same A).trace_nonneg).1
  obtain ⟨ht0, ht1⟩ := ht
  have := mul_nonneg ht0 (by simpa using h1)
  have := mul_nonneg (sub_nonneg.mpr ht1) (by simpa using h2)
  nlinarith

lemma Klin {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (t : ℝ) (A B : Op E) :
    Kop ω t (A - B) = Kop ω t A - Kop ω t B := by
  unfold Kop
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  abel

lemma hs_identity {E : Type} [Fintype E] [DecidableEq E] (J : SOp B E) (h : IsCLinear J)
    (V : Op B) (Y : Op E) : (Vᴴ * hsAdj J Y).trace = ((J V)ᴴ * Y).trace := by
  have hX : V = ∑ a, ∑ a', V a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single V]
    simp [Matrix.smul_single]
  have hexp : J V = ∑ a, ∑ a', V a a' • J (Matrix.single a a' 1) := by
    let L : Op B →ₗ[ℂ] Op E := { toFun := J, map_add' := h.1, map_smul' := h.2 }
    calc J V = L V := rfl
      _ = L (∑ a, ∑ a', V a a' • (Matrix.single a a' (1 : ℂ))) := by rw [← hX]
      _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a' _ => ?_)
          rw [map_smul]; rfl
  have tcm : ∀ {m n : Type} [Fintype m] [Fintype n] (P Q : Matrix m n ℂ),
      (Pᴴ * Q).trace = ∑ k, ∑ i, star (P k i) * Q k i := by
    intro m n _ _ P Q
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [tcm, tcm, hexp]
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  have sum4 : ∀ (F : B → B → E → E → ℂ),
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
    intro F
    calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
      _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  rw [sum4]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

lemma inv_ineq {E : Type} [Fintype E] [DecidableEq E] (σ : Op B) (ω : Op E) (hσ : σ.PosDef)
    (hω : ω.PosDef) (J : SOp B E) (hJ : IsCLinear J) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (H : ∀ Y : Op B, ((J Y)ᴴ * Kop ω t (J Y)).trace.re ≤ (Yᴴ * Kop σ t Y).trace.re) (Z : Op E) :
    ((hsAdj J Z)ᴴ * Fop σ hσ.1 t (hsAdj J Z)).trace.re ≤ (Zᴴ * Fop ω hω.1 t Z).trace.re := by
  set w := Fop σ hσ.1 t (hsAdj J Z) with hw
  have hKw : Kop σ t w = hsAdj J Z := KF σ hσ t ht _
  set FZ := Fop ω hω.1 t Z with hFZ
  set u := FZ - J w with hu
  have hpos := Kpos ω hω.posSemidef t ht u
  have hKu : Kop ω t u = Z - Kop ω t (J w) := by rw [hu, Klin, hFZ, KF ω hω t ht Z]
  rw [hKu] at hpos
  have hexp : (uᴴ * (Z - Kop ω t (J w))).trace = (FZᴴ * Z).trace - (FZᴴ * Kop ω t (J w)).trace -
      ((J w)ᴴ * Z).trace + ((J w)ᴴ * Kop ω t (J w)).trace := by
    rw [hu, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    ring
  rw [hexp] at hpos
  have t1 : (FZᴴ * Z).trace.re = (Zᴴ * FZ).trace.re := conj_re FZ Z
  have t2 : (FZᴴ * Kop ω t (J w)).trace = (Zᴴ * J w).trace := by
    rw [Kself ω hω.1 t FZ (J w), hFZ, KF ω hω t ht Z]
  have t2' : (Zᴴ * J w).trace.re = ((J w)ᴴ * Z).trace.re := conj_re Z (J w)
  have t3 : ((J w)ᴴ * Z).trace = (wᴴ * Kop σ t w).trace := by rw [hKw, hs_identity J hJ w Z]
  have t4 := H w
  have t5 : (wᴴ * Kop σ t w).trace.re = ((hsAdj J Z)ᴴ * w).trace.re := by
    rw [hKw]; exact conj_re w (hsAdj J Z)
  simp only [Complex.add_re, Complex.sub_re] at hpos
  rw [t1, t2, t2', t3] at hpos
  rw [← t5]
  linarith

lemma trace_F_re (σ : Op B) (hσ : σ.IsHermitian) (t : ℝ) (X : Op B) :
    (Xᴴ * Fop σ hσ t X).trace.re =
      ∑ i, ∑ j, Complex.normSq ((star (hσ.eigenvectorUnitary : Op B) * X *
        (hσ.eigenvectorUnitary : Op B)) i j) / (t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j) := by
  set U : Op B := (hσ.eigenvectorUnitary : Op B) with hU
  set Xt := star U * X * U with hXt
  set M : Op B := Matrix.of fun i j => Xt i j /
      ((t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j : ℝ) : ℂ) with hM
  have hF : Fop σ hσ t X = U * M * star U := rfl
  have e1 : (Xᴴ * (U * M * star U)).trace = (Xtᴴ * M).trace := by
    have : Xtᴴ = star U * Xᴴ * U := by
      rw [hXt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [this]
    calc (Xᴴ * (U * M * star U)).trace = ((Xᴴ * U * M) * star U).trace := by
          simp only [Matrix.mul_assoc]
      _ = (star U * (Xᴴ * U * M)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hF, e1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hM,
    Matrix.of_apply]
  rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  set d := t * hσ.eigenvalues j + (1 - t) * hσ.eigenvalues i
  have : star (Xt j i) * (Xt j i / (d : ℂ)) = ((Complex.normSq (Xt j i) / d : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  rw [this, Complex.ofReal_re]

lemma bkm_integral (σ : Op B) (hσ : σ.PosDef) (X : Op B) (hX : X.IsHermitian) :
    IntervalIntegrable (fun t => (Xᴴ * Fop σ hσ.1 t X).trace.re) MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (Xᴴ * Fop σ hσ.1 t X).trace.re = bkm σ X := by
  set U : Op B := (hσ.1.eigenvectorUnitary : Op B) with hU
  set Xt := star U * X * U with hXt
  set p := hσ.1.eigenvalues with hp
  have hfun : (fun t => (Xᴴ * Fop σ hσ.1 t X).trace.re) =
      fun t => ∑ i, ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j) := by
    funext t; exact trace_F_re σ hσ.1 t X
  have hint : ∀ i j, IntervalIntegrable (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      MeasureTheory.volume 0 1 := by
    intro i j
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (denom_pos σ hσ t ht i j).ne'
  have hcont : ∀ i j, ContinuousOn (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      (Set.uIcc 0 1) := by
    intro i j
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (denom_pos σ hσ t ht i j).ne'
  rw [hfun]
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_finset_sum; intro i _
    apply continuousOn_finset_sum; intro j _
    exact hcont i j
  · have hint2 : ∀ i ∈ (Finset.univ : Finset B), IntervalIntegrable
        (fun t : ℝ => ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
        MeasureTheory.volume 0 1 := by
      intro i _
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finset_sum; intro j _
      exact hcont i j
    rw [intervalIntegral.integral_finsetSum
      (f := fun i (t : ℝ) => ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j)) hint2]
    unfold bkm
    rw [dif_pos hσ.1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum
      (f := fun j (t : ℝ) => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j)) =
        fun t => Complex.normSq (Xt i j) * (1 / (t * p i + (1 - t) * p j)) := by
      funext t; ring
    rw [e, intervalIntegral.integral_const_mul,
      integral_invLogMean (p i) (p j) (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)]
    have hXth : Xt j i = star (Xt i j) := by
      have hh : Xtᴴ = Xt := by
        rw [hXt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.eq,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have := congrFun (congrFun hh j) i
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    change Complex.normSq (Xt i j) * invLogMean (p i) (p j) =
      invLogMean (p i) (p j) * (Xt i j * Xt j i).re
    rw [hXth, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    ring

lemma hsAdj_adj {E : Type} [Fintype E] [DecidableEq E] (D : SOp B E) (hD : IsAdjPres D) :
    IsAdjPres (hsAdj D) := by
  intro Z
  ext a a'
  simp only [hsAdj, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  have hu : ∀ b b' : E, D (Matrix.single a' a 1) b b' = star (D (Matrix.single a a' 1) b' b) := by
    intro b b'
    have : Matrix.single a' a (1 : ℂ) = (Matrix.single a a' 1)ᴴ := by
      rw [Matrix.conjTranspose_single, star_one]
    rw [this, hD, Matrix.conjTranspose_apply]
  simp only [hu]
  rw [Finset.sum_comm]

lemma hyp_K {E : Type} [Fintype E] [DecidableEq E] (σ : Op B) (ω : Op E) (J : SOp B E)
    (hJadj : IsAdjPres J)
    (hdom : ∀ Y : Op B, ((J Y)ᴴ * ω * J Y).trace.re ≤ (Yᴴ * σ * Y).trace.re)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (Y : Op B) :
    ((J Y)ᴴ * Kop ω t (J Y)).trace.re ≤ (Yᴴ * Kop σ t Y).trace.re := by
  have expand : ∀ {C : Type} [Fintype C] [DecidableEq C] (θ A : Op C),
      (Aᴴ * Kop θ t A).trace.re = t * (Aᴴ * θ * A).trace.re + (1 - t) * (A * θ * Aᴴ).trace.re := by
    intro C _ _ θ A
    unfold Kop
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have e1 : (Aᴴ * (θ * A)).trace = (Aᴴ * θ * A).trace := by rw [Matrix.mul_assoc]
    have e2 : (Aᴴ * (A * θ)).trace = (A * θ * Aᴴ).trace := Matrix.trace_mul_comm _ _
    rw [e1, e2]
  rw [expand, expand]
  have h1 := hdom Y
  have h2 : (J Y * ω * (J Y)ᴴ).trace.re ≤ (Y * σ * Yᴴ).trace.re := by
    have := hdom Yᴴ
    rw [hJadj, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at this
    exact this
  obtain ⟨ht0, ht1⟩ := ht
  have := mul_le_mul_of_nonneg_left h1 ht0
  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)
  linarith

end S6Aux

open S6Aux in
/-- **Lemma S6** (From left-weight domination to BKM domination; arXiv:2607.24693v3, p. S9).
Let `σ_B ≻ 0` and `ω_E ≻ 0` be faithful states and let `J : K_B → K_E` be complex-linear and adjoint
preserving. If `J† ∘ L_ω ∘ J ⪯ L_σ` (S40) in the Löwner order of the Hilbert–Schmidt inner product,
i.e. `⟨J(Y), ω J(Y)⟩ ≤ ⟨Y, σ Y⟩` for every `Y ∈ K_B`, then `g_ω(Z) ≥ g_σ(J†(Z))` for every Hermitian
`Z_E ∈ K_E` (S41). -/
theorem solution {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (σ : Op B) (ω : Op E) (hσ : IsFaithfulState σ) (hω : IsFaithfulState ω) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J)
    (hdom : ∀ Y : Op B, ((J Y)ᴴ * ω * J Y).trace.re ≤ (Yᴴ * σ * Y).trace.re) :
    ∀ Z : Op E, Z.IsHermitian → bkm σ (hsAdj J Z) ≤ bkm ω Z := by
  intro Z hZ
  have hJZ : (hsAdj J Z).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← hsAdj_adj J hJadj Z, hZ.eq]
  obtain ⟨i1, e1⟩ := bkm_integral σ hσ.1 (hsAdj J Z) hJZ
  obtain ⟨i2, e2⟩ := bkm_integral ω hω.1 Z hZ
  rw [← e1, ← e2]
  apply intervalIntegral.integral_mono_on zero_le_one i1 i2
  intro t ht
  exact inv_ineq σ ω hσ.1 hω.1 J hJlin t ht (hyp_K σ ω J hJadj hdom t ht) Z
