-- Prove2me | solution 1 for UncloneableBit.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:14.140838+00:00
-- url     : https://prove2.me/submissions/c3602052-1fb2-41ad-a7b8-105a2477a08e

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit

private lemma mulVec_normsq_le2 {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (v : ι → ℂ) : ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ opNorm X ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simp only [PiLp.toLp_apply] at h
  have h0 : 0 ≤ Real.sqrt (∑ i, ‖(X *ᵥ v) i‖ ^ 2) := Real.sqrt_nonneg _
  have h2 := pow_le_pow_left₀ h0 h 2
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h2
  exact h2

private lemma frob_eq' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace.re = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma frob_flat' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    Real.sqrt ((Aᴴ * A).trace.re) =
      ‖(WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2) : EuclideanSpace ℂ (ι × ι))‖ := by
  rw [EuclideanSpace.norm_eq, frob_eq', Finset.sum_comm]
  simp only [PiLp.toLp_apply]
  rw [Fintype.sum_prod_type (f := fun p : ι × ι => ‖A p.1 p.2‖ ^ 2)]

private lemma frob_add_le' {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Real.sqrt (((A + B)ᴴ * (A + B)).trace.re) ≤
      Real.sqrt ((Aᴴ * A).trace.re) + Real.sqrt ((Bᴴ * B).trace.re) := by
  rw [frob_flat', frob_flat', frob_flat']
  have : (WithLp.toLp 2 (fun p : ι × ι => (A + B) p.1 p.2) : EuclideanSpace ℂ (ι × ι)) =
      WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2) + WithLp.toLp 2 (fun p : ι × ι => B p.1 p.2) := by
    ext p
    simp
  rw [this]
  exact norm_add_le _ _

private lemma frob_mul_unitary_right' {ι : Type} [Fintype ι] [DecidableEq ι] (A W : Matrix ι ι ℂ)
    (hW : W * Wᴴ = 1) : ((A * W)ᴴ * (A * W)).trace = (Aᴴ * A).trace := by
  calc ((A * W)ᴴ * (A * W)).trace = (Wᴴ * (Aᴴ * A * W)).trace := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((Aᴴ * A * W) * Wᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (Aᴴ * A).trace := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]

private lemma frob_unitary_mul_left' {ι : Type} [Fintype ι] [DecidableEq ι] (A W : Matrix ι ι ℂ)
    (hW : Wᴴ * W = 1) : ((W * A)ᴴ * (W * A)).trace = (Aᴴ * A).trace := by
  rw [Matrix.conjTranspose_mul]
  calc (Aᴴ * Wᴴ * (W * A)).trace = (Aᴴ * (Wᴴ * W) * A).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hW, Matrix.mul_one]

private lemma frob_ct' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    ((Aᴴ)ᴴ * Aᴴ).trace = (Aᴴ * A).trace := by
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private lemma frob_mul_left_le' {ι : Type} [Fintype ι] [DecidableEq ι] (R N : Matrix ι ι ℂ) :
    ((R * N)ᴴ * (R * N)).trace.re ≤ opNorm R ^ 2 * (Nᴴ * N).trace.re := by
  rw [frob_eq', frob_eq', Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := mulVec_normsq_le2 R (fun k => N k j)
  have e : ∑ i, ‖(R * N) i j‖ ^ 2 = ∑ i, ‖(R *ᵥ fun k => N k j) i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]
  exact this

/-- Lemma 5, arXiv:2603.08916v2, p. 9: for unitaries `U, V ∈ U(d)` and a state `ρ` on `ℂ^d`,
`‖UρU† − VρV†‖_Tr ≤ d ‖ρ‖ ‖U − V‖_f`, with `‖·‖_Tr = ½‖·‖₁`, `‖ρ‖` the operator norm and
`‖·‖_f` the normalized Frobenius norm. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) :
    traceNormTr ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * star (U : Matrix (Fin d) (Fin d) ℂ) -
        (V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) ≤
      (d : ℝ) * opNorm ρ * frobN ((U : Matrix (Fin d) (Fin d) ℂ) - (V : Matrix (Fin d) (Fin d) ℂ))  := by
  set Um : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ) with hUm
  set Vm : Matrix (Fin d) (Fin d) ℂ := (V : Matrix (Fin d) (Fin d) ℂ) with hVm
  have hU1 : Um * Umᴴ = 1 := by
    rw [hUm, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 U.2
  have hU2 : Umᴴ * Um = 1 := by
    rw [hUm, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 U.2
  have hV2 : Vmᴴ * Vm = 1 := by
    rw [hVm, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 V.2
  have hρH : ρᴴ = ρ := hρ.1.1
  set X := Um * ρ * star Um - Vm * ρ * star Vm with hX
  have hXdecomp : X = (Um - Vm) * ρ * Umᴴ + Vm * (ρ * (Um - Vm)ᴴ) := by
    rw [hX, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  set F : Matrix (Fin d) (Fin d) ℂ → ℝ := fun A => (Aᴴ * A).trace.re with hF
  have hF0 : ∀ A, 0 ≤ F A := by
    intro A
    simp only [hF]
    rw [frob_eq']
    positivity
  -- Frobenius bound
  have hρn : 0 ≤ opNorm ρ := by unfold opNorm; exact norm_nonneg _
  have hterm : Real.sqrt (F (ρ * (Um - Vm)ᴴ)) ≤ opNorm ρ * Real.sqrt (F (Um - Vm)) := by
    have h1 := frob_mul_left_le' ρ (Um - Vm)ᴴ
    have h2 : ((Um - Vm)ᴴᴴ * (Um - Vm)ᴴ).trace.re = ((Um - Vm)ᴴ * (Um - Vm)).trace.re := by
      rw [frob_ct']
    rw [h2] at h1
    calc Real.sqrt (F (ρ * (Um - Vm)ᴴ)) ≤ Real.sqrt (opNorm ρ ^ 2 * F (Um - Vm)) :=
          Real.sqrt_le_sqrt h1
      _ = opNorm ρ * Real.sqrt (F (Um - Vm)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρn]
  have hA1 : F ((Um - Vm) * ρ * Umᴴ) = F (ρ * (Um - Vm)ᴴ) := by
    simp only [hF]
    rw [frob_mul_unitary_right' _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2)]
    rw [← frob_ct' ((Um - Vm) * ρ), Matrix.conjTranspose_mul, hρH]
  have hA2 : F (Vm * (ρ * (Um - Vm)ᴴ)) = F (ρ * (Um - Vm)ᴴ) := by
    simp only [hF]
    rw [frob_unitary_mul_left' _ _ hV2]
  have hfrobX : Real.sqrt (F X) ≤ 2 * opNorm ρ * Real.sqrt (F (Um - Vm)) := by
    rw [hXdecomp]
    calc Real.sqrt (F ((Um - Vm) * ρ * Umᴴ + Vm * (ρ * (Um - Vm)ᴴ)))
        ≤ Real.sqrt (F ((Um - Vm) * ρ * Umᴴ)) + Real.sqrt (F (Vm * (ρ * (Um - Vm)ᴴ))) :=
          frob_add_le' _ _
      _ = Real.sqrt (F (ρ * (Um - Vm)ᴴ)) + Real.sqrt (F (ρ * (Um - Vm)ᴴ)) := by
          rw [hA1, hA2]
      _ ≤ opNorm ρ * Real.sqrt (F (Um - Vm)) + opNorm ρ * Real.sqrt (F (Um - Vm)) :=
          add_le_add hterm hterm
      _ = 2 * opNorm ρ * Real.sqrt (F (Um - Vm)) := by ring
  -- trace norm versus Frobenius norm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have htn : traceNormTr X ≤ Real.sqrt d * Real.sqrt (F X) / 2 := by
    unfold traceNormTr
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self X
    set e := (isHermitian_conjTranspose_mul_self X).eigenvalues with he
    have he0 : ∀ i, 0 ≤ e i := fun i => hpsd.eigenvalues_nonneg i
    have hsum : ∑ i, e i = F X := by
      simp only [hF]
      rw [(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues, Complex.re_sum]
      simp [he]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (e i))
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq : ∀ i, Real.sqrt (e i) ^ 2 = e i := fun i => Real.sq_sqrt (he0 i)
    simp only [hsq] at hcs
    rw [hsum] at hcs
    have hnn : 0 ≤ ∑ i, Real.sqrt (e i) := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
    have : ∑ i, Real.sqrt (e i) ≤ Real.sqrt d * Real.sqrt (F X) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs
    linarith
  -- conclusion
  have hfrobN : (d : ℝ) * frobN (Um - Vm) = Real.sqrt d * Real.sqrt (F (Um - Vm)) := by
    unfold frobN
    simp only [hF, Fintype.card_fin]
    rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ d)]
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
    have hdd : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (by linarith)).symm
    rw [mul_div_assoc', div_eq_iff hsd.ne']
    linear_combination Real.sqrt (((Um - Vm)ᴴ * (Um - Vm)).trace.re) * hdd
  calc traceNormTr X ≤ Real.sqrt d * Real.sqrt (F X) / 2 := htn
    _ ≤ Real.sqrt d * (2 * opNorm ρ * Real.sqrt (F (Um - Vm))) / 2 := by
        gcongr
    _ = opNorm ρ * (Real.sqrt d * Real.sqrt (F (Um - Vm))) := by ring
    _ = opNorm ρ * ((d : ℝ) * frobN (Um - Vm)) := by rw [hfrobN]
    _ = (d : ℝ) * opNorm ρ * frobN (Um - Vm) := by ring
