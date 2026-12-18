-- Prove2me | solution 1 for CollectivityEntanglement.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:17:13.180369+00:00
-- url     : https://prove2.me/submissions/4de29f94-4896-4321-af38-c6b1075b929a

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder MatrixOrder

open CollectivityEntanglement

namespace L17

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The functional calculus of a Hermitian matrix in its eigenbasis. -/
lemma cfc_diag (X : Matrix m m ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun k => ((g (hX.eigenvalues k) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix m m ℂ) := by
  rw [hX.cfc_eq g]
  simp [Matrix.IsHermitian.cfc, Function.comp_def]

lemma spec_diag (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix m m ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Function.comp_def]

lemma trace_conj (U D : Matrix m m ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma trace_cfc (X : Matrix m m ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    (cfc g X).trace = ∑ i, ((g (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_diag X hX g, trace_conj _ _ (Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop),
    Matrix.trace_diagonal]

/-- The von Neumann entropy as a sum over the eigenvalues. -/
lemma vn_eq (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    StationarityTest.Supplement.vnEntropy X =
      ∑ i, -(hX.eigenvalues i * Real.log (hX.eigenvalues i)) := by
  unfold StationarityTest.Supplement.vnEntropy
  rw [trace_cfc X hX]
  simp [Complex.re_sum]

/-- `S(X) = -Re Tr(X log X)`. -/
lemma vn_cross (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    StationarityTest.Supplement.vnEntropy X = -(X * cfc Real.log X).trace.re := by
  unfold StationarityTest.Supplement.vnEntropy
  have hsa : IsSelfAdjoint X := hX
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) :=
    fun f => (Matrix.finite_real_spectrum (A := X)).continuousOn f
  have e : cfc (fun x : ℝ => -(x * Real.log x)) X = -(X * cfc Real.log X) := by
    rw [cfc_neg (fun x : ℝ => x * Real.log x) X,
      cfc_mul (fun x : ℝ => x) Real.log X (hc _) (hc _), cfc_id' ℝ X hsa]
  rw [e, Matrix.trace_neg, Complex.neg_re]

/-- `Re Tr(AB) ≥ 0` for positive semidefinite `A, B`. -/
lemma re_trace_mul_nonneg (A B : Matrix m m ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix m m ℂ, B = Cᴴ * C := by
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    exact ⟨C, by rw [hC, Matrix.star_eq_conjTranspose]⟩
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  have e : (A * B).trace = (C * A * Cᴴ).trace := by
    rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

/-- Pointwise Gibbs inequality. -/
lemma gibbs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    -(a * Real.log a) ≤ -(a * Real.log b) + b - a := by
  rcases ha.eq_or_lt with h | ha'
  · rw [← h]; simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha')
    rw [Real.log_div hb.ne' ha'.ne'] at h
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha'.le
    have e : a * (b / a - 1) = b - a := by field_simp
    nlinarith [h2, e]

/-- `Re Tr(X g(Y))` in the two eigenbases. -/
lemma re_trace_mul_cfc (X Y : Matrix m m ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (g : ℝ → ℝ) :
    (X * cfc g Y).trace.re = ∑ i, ∑ j, hX.eigenvalues i *
      Complex.normSq ((star (hX.eigenvectorUnitary : Matrix m m ℂ) *
        (hY.eigenvectorUnitary : Matrix m m ℂ)) i j) * g (hY.eigenvalues j) := by
  set U := (hX.eigenvectorUnitary : Matrix m m ℂ) with hU
  set V := (hY.eigenvectorUnitary : Matrix m m ℂ) with hV
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem (hX.eigenvectorUnitary).prop
  set Da := Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) with hDa
  set Dg := Matrix.diagonal (fun k => ((g (hY.eigenvalues k) : ℝ) : ℂ)) with hDg
  set W := star U * V with hW
  have hXd : X = U * Da * star U := spec_diag X hX
  have e : X * cfc g Y = U * (Da * W * Dg * star W) * star U := by
    rw [cfc_diag Y hY g, hXd, hW, star_mul, star_star]
    simp only [Matrix.mul_assoc]
    rw [hU2, Matrix.mul_one]
  have e2 : Da * W * Dg = Matrix.of (fun i j => ((hX.eigenvalues i : ℝ) : ℂ) * W i j *
      ((g (hY.eigenvalues j) : ℝ) : ℂ)) := by
    ext i j
    simp [hDa, hDg, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [e, trace_conj _ _ hU1, e2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have h1 : (W i j) * (starRingEnd ℂ) (W i j) = (Complex.normSq (W i j) : ℂ) := Complex.mul_conj _
  have h2 : ((hX.eigenvalues i : ℂ) * W i j * (g (hY.eigenvalues j) : ℂ) * star (W i j)) =
      ((hX.eigenvalues i * Complex.normSq (W i j) * g (hY.eigenvalues j) : ℝ) : ℂ) := by
    rw [Complex.star_def]
    push_cast
    rw [← h1]
    ring
  rw [h2, Complex.ofReal_re]

/-- **Klein's inequality** `S(X) ≤ -Re Tr(X log Y)` for `X ≥ 0`, `Y > 0` with equal traces. -/
lemma klein (X Y : Matrix m m ℂ) (hX : X.PosSemidef) (hY : Y.PosDef) (htr : X.trace = Y.trace) :
    StationarityTest.Supplement.vnEntropy X ≤ -(X * cfc Real.log Y).trace.re := by
  set a := hX.1.eigenvalues with ha_def
  set b := hY.1.eigenvalues with hb_def
  set U := (hX.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  set V := (hY.1.eigenvectorUnitary : Matrix m m ℂ) with hV
  set W := star U * V with hW
  have ha : ∀ i, 0 ≤ a i := fun i => hX.eigenvalues_nonneg i
  have hb : ∀ j, 0 < b j := fun j => hY.eigenvalues_pos j
  have hWu : W ∈ unitary (Matrix m m ℂ) := by
    rw [hW]
    exact Submonoid.mul_mem _ (Unitary.star_mem (hX.1.eigenvectorUnitary).prop)
      (hY.1.eigenvectorUnitary).prop
  have hW1 : ∀ i, ∑ j, Complex.normSq (W i j) = 1 := by
    intro i
    have h : (W * star W) i i = (1 : Matrix m m ℂ) i i := by
      rw [Unitary.mul_star_self_of_mem hWu]
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h' : ∑ j, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast h'
  have hW2 : ∀ j, ∑ i, Complex.normSq (W i j) = 1 := by
    intro j
    have h : (star W * W) j j = (1 : Matrix m m ℂ) j j := by
      rw [Unitary.star_mul_self_of_mem hWu]
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h' : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    exact_mod_cast h'
  have hsum : ∑ i, a i = ∑ j, b j := by
    have h1 := hX.1.trace_eq_sum_eigenvalues
    have h2 := hY.1.trace_eq_sum_eigenvalues
    rw [htr, h2] at h1
    have h3 : ((∑ j, b j : ℝ) : ℂ) = ((∑ i, a i : ℝ) : ℂ) := by push_cast; exact h1
    exact_mod_cast h3.symm
  rw [vn_eq X hX.1, re_trace_mul_cfc X Y hX.1 hY.1 Real.log]
  have key : ∀ i j, Complex.normSq (W i j) * (-(a i * Real.log (a i))) ≤
      Complex.normSq (W i j) * (-(a i * Real.log (b j)) + b j - a i) :=
    fun i j => mul_le_mul_of_nonneg_left (gibbs (a i) (b j) (ha i) (hb j)) (Complex.normSq_nonneg _)
  calc ∑ i, -(a i * Real.log (a i))
      = ∑ i, ∑ j, Complex.normSq (W i j) * (-(a i * Real.log (a i))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_mul, hW1 i, one_mul]
    _ ≤ ∑ i, ∑ j, Complex.normSq (W i j) * (-(a i * Real.log (b j)) + b j - a i) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
    _ = -∑ i, ∑ j, a i * Complex.normSq (W i j) * Real.log (b j) +
          (∑ j, (∑ i, Complex.normSq (W i j)) * b j - ∑ i, (∑ j, Complex.normSq (W i j)) * a i) := by
        simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm (f := fun j i => Complex.normSq (W i j) * b j)]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = -∑ i, ∑ j, a i * Complex.normSq (W i j) * Real.log (b j) := by
        simp only [hW1, hW2, one_mul, hsum, sub_self, add_zero]

/-- `log(cY) = log c + log Y` for `c > 0` and `Y > 0`. -/
lemma cfc_log_smul (Y : Matrix m m ℂ) (hY : Y.PosDef) (c : ℝ) (hc : 0 < c) :
    cfc Real.log (((c : ℝ) : ℂ) • Y) =
      ((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ) + cfc Real.log Y := by
  have hsa : IsSelfAdjoint Y := hY.1
  have hspec : ∀ x ∈ spectrum ℝ Y, 0 < x := by
    intro x hx
    rw [hY.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hY.eigenvalues_pos i
  rw [Complex.coe_smul, ← cfc_comp_smul c Real.log Y
    ((Matrix.finite_real_spectrum.image _).continuousOn _) hsa]
  rw [cfc_congr (g := fun x => Real.log c + Real.log x) (fun x hx => by
        simp only [smul_eq_mul]
        exact Real.log_mul hc.ne' (hspec x hx).ne')]
  rw [cfc_const_add (Real.log c) Real.log Y (Matrix.finite_real_spectrum.continuousOn _) hsa,
    Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

/-- The entropy of a mixture of positive definite density matrices. -/
lemma mixture {r : ℕ} (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j)
    (Y : Fin r → Matrix m m ℂ) (hY : ∀ j, (Y j).PosDef) (htr : ∀ j, (Y j).trace = 1)
    (hσ : (∑ j, ((p j : ℝ) : ℂ) • Y j).PosDef) :
    StationarityTest.Supplement.vnEntropy (∑ j, ((p j : ℝ) : ℂ) • Y j) ≤
      shannon p + ∑ j, p j * StationarityTest.Supplement.vnEntropy (Y j) := by
  set σ := ∑ j, ((p j : ℝ) : ℂ) • Y j with hσdef
  set L := cfc Real.log σ with hL
  have hS : StationarityTest.Supplement.vnEntropy σ = ∑ j, p j * (-(Y j * L).trace.re) := by
    rw [vn_cross σ hσ.1]
    conv_lhs => rw [hσdef]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  rw [hS]
  have hterm : ∀ j, p j * (-(Y j * L).trace.re) ≤
      Real.negMulLog (p j) + p j * StationarityTest.Supplement.vnEntropy (Y j) := by
    intro j
    rcases (hp j).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hle : ((p j : ℝ) : ℂ) • Y j ≤ σ := by
        rw [Matrix.le_iff]
        have e : σ - ((p j : ℝ) : ℂ) • Y j = ∑ k ∈ Finset.univ.erase j, ((p k : ℝ) : ℂ) • Y k := by
          rw [hσdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          abel
        rw [e]
        exact Matrix.posSemidef_sum _
          (fun k _ => (hY k).posSemidef.smul (Complex.zero_le_real.mpr (hp k)))
      have hpd : (((p j : ℝ) : ℂ) • Y j).PosDef := (hY j).smul (Complex.zero_lt_real.mpr hpos)
      have hlog : cfc Real.log (((p j : ℝ) : ℂ) • Y j) ≤ L := by
        open scoped Matrix.Norms.L2Operator in
        have h := CFC.log_le_log hle hpd.isStrictlyPositive
        simpa [CFC.log, hL] using h
      have hnn := re_trace_mul_nonneg (Y j) (L - cfc Real.log (((p j : ℝ) : ℂ) • Y j))
        (hY j).posSemidef (Matrix.le_iff.mp hlog)
      rw [cfc_log_smul (Y j) (hY j) (p j) hpos, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, htr j, smul_eq_mul, mul_one, Complex.ofReal_re] at hnn
      have hv := vn_cross (Y j) (hY j).1
      rw [Real.negMulLog, hv]
      nlinarith [mul_nonneg hpos.le hnn]
  calc ∑ j, p j * (-(Y j * L).trace.re)
      ≤ ∑ j, (Real.negMulLog (p j) + p j * StationarityTest.Supplement.vnEntropy (Y j)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = shannon p + ∑ j, p j * StationarityTest.Supplement.vnEntropy (Y j) := by
        rw [Finset.sum_add_distrib]
        rfl

/-- `Tr(X(-L)) ≤ r Tr(Y(-L))` when `rY - X ≥ 0` and `-L ≥ 0`. -/
lemma cross_le (X Y L : Matrix m m ℂ) (r : ℝ) (hXY : (((r : ℝ) : ℂ) • Y - X).PosSemidef)
    (hL : (-L).PosSemidef) :
    -(X * L).trace.re ≤ r * (-(Y * L).trace.re) := by
  have h := re_trace_mul_nonneg _ _ hXY hL
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_neg, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.trace_neg, Complex.neg_re, Complex.neg_re] at h
  linarith

/-- The perturbed matrix as a function of `X`. -/
lemma pert_eq_cfc (X : Matrix m m ℂ) (hX : X.IsHermitian) (c ε : ℝ) :
    ((c⁻¹ : ℝ) : ℂ) • (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ)) =
      cfc (fun x => c⁻¹ * (x + ε)) X := by
  have hsa : IsSelfAdjoint X := hX
  rw [cfc_const_mul _ _ X (by fun_prop), cfc_add_const _ _ X (by fun_prop) hsa, cfc_id' ℝ X hsa,
    Algebra.algebraMap_eq_smul_one, Complex.coe_smul, Complex.coe_smul]

lemma vn_pert (X : Matrix m m ℂ) (hX : X.IsHermitian) (c ε : ℝ) :
    StationarityTest.Supplement.vnEntropy
        (((c⁻¹ : ℝ) : ℂ) • (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ))) =
      ∑ i, -((c⁻¹ * (hX.eigenvalues i + ε)) * Real.log (c⁻¹ * (hX.eigenvalues i + ε))) := by
  rw [pert_eq_cfc X hX c ε]
  unfold StationarityTest.Supplement.vnEntropy
  rw [← cfc_comp (fun x : ℝ => -(x * Real.log x)) (fun x => c⁻¹ * (x + ε)) X hX.isSelfAdjoint
    ((Real.continuous_mul_log.neg).continuousOn) (by fun_prop)]
  rw [trace_cfc X hX]
  simp [Complex.re_sum]

lemma tendsto_vn_pert (X : Matrix m m ℂ) (hX : X.IsHermitian) (c : ℝ → ℝ)
    (hc : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    Filter.Tendsto (fun ε : ℝ => StationarityTest.Supplement.vnEntropy
        ((((c ε)⁻¹ : ℝ) : ℂ) • (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (StationarityTest.Supplement.vnEntropy X)) := by
  have e : (fun ε : ℝ => StationarityTest.Supplement.vnEntropy
        ((((c ε)⁻¹ : ℝ) : ℂ) • (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ)))) =
      fun ε => ∑ i, -(((c ε)⁻¹ * (hX.eigenvalues i + ε)) *
        Real.log ((c ε)⁻¹ * (hX.eigenvalues i + ε))) := by
    funext ε
    exact vn_pert X hX (c ε) ε
  rw [e, vn_eq X hX]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  have hη : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have h1 : Filter.Tendsto (fun ε : ℝ => (c ε)⁻¹ * (hX.eigenvalues i + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ)⁻¹ * (hX.eigenvalues i + 0))) :=
    (hc.inv₀ one_ne_zero).mul (tendsto_const_nhds.add hη)
  simp only [inv_one, one_mul, add_zero] at h1
  exact ((Real.continuous_mul_log.neg).tendsto _).comp h1

/-- Eigenvalues of a density matrix are at most `1`. -/
lemma eig_le_one (Y : Matrix m m ℂ) (hY : Y.PosSemidef) (htr : Y.trace = 1) (i : m) :
    hY.1.eigenvalues i ≤ 1 := by
  have h := hY.1.trace_eq_sum_eigenvalues
  rw [htr] at h
  have hs : ∑ j, hY.1.eigenvalues j = 1 := by
    have h' : ((∑ j, hY.1.eigenvalues j : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h'
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hY.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- `-log` of the perturbed density matrix is positive semidefinite. -/
lemma neg_log_pert (Y : Matrix m m ℂ) (hY : Y.PosSemidef) (htr : Y.trace = 1) (c ε : ℝ)
    (hε : 0 < ε) (hc : 1 + ε ≤ c) :
    (-(cfc Real.log (((c⁻¹ : ℝ) : ℂ) • (Y + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ))))).PosSemidef := by
  have hsa : IsSelfAdjoint Y := hY.1
  have hc0 : 0 < c := by linarith
  rw [pert_eq_cfc Y hY.1 c ε, ← cfc_comp Real.log (fun x => c⁻¹ * (x + ε)) Y hsa
    ((Matrix.finite_real_spectrum.image _).continuousOn _) (by fun_prop), ← cfc_neg,
    ← Matrix.nonneg_iff_posSemidef]
  apply cfc_nonneg
  intro x hx
  rw [hY.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hb0 := hY.eigenvalues_nonneg i
  have hb1 := eig_le_one Y hY htr i
  have hpos : 0 < c⁻¹ * (hY.1.eigenvalues i + ε) := by positivity
  have hle : c⁻¹ * (hY.1.eigenvalues i + ε) ≤ 1 := by
    rw [inv_mul_le_iff₀ hc0]
    linarith
  simp only [Function.comp]
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)

lemma pert_trace (X : Matrix m m ℂ) (htr : X.trace = 1) (ε : ℝ) (hε : 0 ≤ ε) :
    ((((1 + (Fintype.card m : ℝ) * ε)⁻¹ : ℝ) : ℂ) •
      (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ))).trace = 1 := by
  have hc : (1 + (Fintype.card m : ℝ) * ε) ≠ 0 := by positivity
  rw [Matrix.trace_smul, Matrix.trace_add, htr, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    smul_eq_mul]
  have e : (1 : ℂ) + ((ε : ℝ) : ℂ) * ((Fintype.card m : ℕ) : ℂ) =
      ((1 + (Fintype.card m : ℝ) * ε : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one]

lemma pert_posDef (X : Matrix m m ℂ) (hX : X.PosSemidef) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    (((c⁻¹ : ℝ) : ℂ) • (X + ((ε : ℝ) : ℂ) • (1 : Matrix m m ℂ))).PosDef :=
  (Matrix.PosDef.posSemidef_add hX (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hε))).smul
    (Complex.zero_lt_real.mpr (inv_pos.mpr hc))

/-! ### Bipartite vectors -/

/-- The coefficient matrix of a bipartite vector. -/
def coef {κA κB : Type*} (ψ : κA × κB → ℂ) : Matrix κA κB ℂ := Matrix.of fun a b => ψ (a, b)

lemma bipReduced_eq {κA κB : Type*} [Fintype κB] (ψ : κA × κB → ℂ) :
    bipReduced ψ = coef ψ * (coef ψ)ᴴ := by
  ext a a'
  simp [bipReduced, coef, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma bipReduced_psd {κA κB : Type*} [Fintype κA] [Fintype κB] (ψ : κA × κB → ℂ) :
    (bipReduced ψ).PosSemidef := by
  rw [bipReduced_eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma bipReduced_trace {κA κB : Type*} [Fintype κA] [Fintype κB] (ψ : κA × κB → ℂ) :
    (bipReduced ψ).trace = CollectivityEntanglement.inner ψ ψ := by
  simp only [bipReduced, Matrix.trace, Matrix.diag, Matrix.of_apply, CollectivityEntanglement.inner,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

/-- `r Σⱼ AⱼAⱼ* − (Σⱼ Aⱼ)(Σⱼ Aⱼ)* = ½ Σⱼₖ (Aⱼ − Aₖ)(Aⱼ − Aₖ)*` is positive semidefinite. -/
lemma gram_psd {κA κB : Type*} [Fintype κA] [Fintype κB] {r : ℕ} (A : Fin r → Matrix κA κB ℂ) :
    (((r : ℝ) : ℂ) • ∑ j, A j * (A j)ᴴ - (∑ j, A j) * (∑ j, A j)ᴴ).PosSemidef := by
  have hexp : ∀ j k, (A j - A k) * (A j - A k)ᴴ =
      A j * (A j)ᴴ + A k * (A k)ᴴ - (A j * (A k)ᴴ + A k * (A j)ᴴ) := by
    intro j k
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hP : (∑ j, A j) * (∑ j, A j)ᴴ = ∑ j, ∑ k, A j * (A k)ᴴ := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_sum]
  have hP' : ∑ j, ∑ k, A k * (A j)ᴴ = ∑ j, ∑ k, A j * (A k)ᴴ := Finset.sum_comm
  have hS1 : ∑ j : Fin r, ∑ _k : Fin r, A j * (A j)ᴴ = ((r : ℝ) : ℂ) • ∑ j, A j * (A j)ᴴ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    norm_cast
  have hS2 : ∑ _j : Fin r, ∑ k : Fin r, A k * (A k)ᴴ = ((r : ℝ) : ℂ) • ∑ j, A j * (A j)ᴴ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    norm_cast
  have key : ((r : ℝ) : ℂ) • ∑ j, A j * (A j)ᴴ - (∑ j, A j) * (∑ j, A j)ᴴ =
      ((1 / 2 : ℝ) : ℂ) • ∑ j, ∑ k, (A j - A k) * (A j - A k)ᴴ := by
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hS1, hS2, hP', ← hP]
    rw [smul_sub, smul_add, smul_add, smul_smul, ← add_smul]
    have e : ((1 / 2 : ℝ) : ℂ) * ((r : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : ((1 / 2 : ℝ) : ℂ) • ((∑ j, A j) * (∑ j, A j)ᴴ) +
        ((1 / 2 : ℝ) : ℂ) • ((∑ j, A j) * (∑ j, A j)ᴴ) = (∑ j, A j) * (∑ j, A j)ᴴ := by
      rw [← add_smul]
      have : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [this, one_smul]
    rw [e, e2]
  rw [key]
  refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (by norm_num))
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_sum _
    (fun k _ => Matrix.posSemidef_self_mul_conjTranspose _))

lemma inner_sum_sum {X : Type*} [Fintype X] {r : ℕ} (c : Fin r → ℂ) (φ : Fin r → X → ℂ) :
    CollectivityEntanglement.inner (fun x => ∑ j, c j * φ j x) (fun x => ∑ j, c j * φ j x) =
      ∑ j, ∑ k, star (c j) * c k * CollectivityEntanglement.inner (φ j) (φ k) := by
  unfold CollectivityEntanglement.inner
  have e : ∀ x, star (∑ j, c j * φ j x) * (∑ k, c k * φ k x) =
      ∑ j, ∑ k, star (c j) * c k * (star (φ j x) * φ k x) := by
    intro x
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]

end L17

open L17 Filter Topology in
/-- **Lemma 17**: `S_A(Σⱼ √pⱼ ψⱼ) ≤ r [H(p) + Σⱼ pⱼ S_A(ψⱼ)]` for orthonormal `ψⱼ`. -/
theorem solution {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (r : ℕ) (ψs : Fin r → κA × κB → ℂ) (hψs : ∀ j j', inner (ψs j) (ψs j') = if j = j' then 1 else 0)
    (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    bipEntropy (fun x => ∑ j, (Real.sqrt (p j) : ℂ) * ψs j x) ≤
      r * (shannon p + ∑ j, p j * bipEntropy (ψs j)) := by
  set ψ : κA × κB → ℂ := fun x => ∑ j, (Real.sqrt (p j) : ℂ) * ψs j x with hψ
  set ρ := bipReduced ψ with hρ
  set ρs : Fin r → Matrix κA κA ℂ := fun j => bipReduced (ψs j) with hρs
  set σ := ∑ j, ((p j : ℝ) : ℂ) • ρs j with hσ
  have hr : (1 : ℝ) ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp at hp1
    · exact_mod_cast h
  -- traces
  have hρs_tr : ∀ j, (ρs j).trace = 1 := by
    intro j
    simp only [hρs]
    rw [bipReduced_trace, hψs j j, if_pos rfl]
  have hρ_tr : ρ.trace = 1 := by
    rw [hρ, bipReduced_trace, hψ, inner_sum_sum]
    simp only [hψs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e : ∀ j, star ((Real.sqrt (p j) : ℂ)) * (Real.sqrt (p j) : ℂ) = ((p j : ℝ) : ℂ) := by
      intro j
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j)]
    simp only [e]
    exact_mod_cast hp1
  have hσ_tr : σ.trace = 1 := by
    rw [hσ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, hρs_tr, smul_eq_mul, mul_one]
    exact_mod_cast hp1
  have hρ_psd : ρ.PosSemidef := bipReduced_psd ψ
  have hρs_psd : ∀ j, (ρs j).PosSemidef := fun j => bipReduced_psd (ψs j)
  have hσ_psd : σ.PosSemidef :=
    Matrix.posSemidef_sum _ (fun j _ => (hρs_psd j).smul (Complex.zero_le_real.mpr (hp j)))
  -- the operator inequality `ρ ≤ r σ`
  have hop : (((r : ℝ) : ℂ) • σ - ρ).PosSemidef := by
    set A : Fin r → Matrix κA κB ℂ := fun j => ((Real.sqrt (p j) : ℝ) : ℂ) • coef (ψs j) with hA
    have h1 : coef ψ = ∑ j, A j := by
      ext a b
      simp [coef, hψ, hA, Matrix.sum_apply]
    have h2 : ∀ j, A j * (A j)ᴴ = ((p j : ℝ) : ℂ) • ρs j := by
      intro j
      simp only [hA, hρs, bipReduced_eq, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j)]
    have h3 : ρ = (∑ j, A j) * (∑ j, A j)ᴴ := by rw [hρ, bipReduced_eq, h1]
    have h4 : σ = ∑ j, A j * (A j)ᴴ := by
      rw [hσ]
      exact Finset.sum_congr rfl (fun j _ => (h2 j).symm)
    rw [h3, h4]
    exact gram_psd A
  have hN : (1 : ℝ) ≤ Fintype.card κA := by
    have : 0 < Fintype.card κA := by
      rcases isEmpty_or_nonempty κA with h | h
      · exfalso
        have h0 : ρ.trace = 0 := by simp [Matrix.trace]
        rw [hρ_tr] at h0
        exact one_ne_zero h0
      · exact Fintype.card_pos
    exact_mod_cast this
  set N : ℝ := ((Fintype.card κA : ℕ) : ℝ) with hNdef
  set c : ℝ → ℝ := fun ε => 1 + N * ε with hcdef
  -- the perturbed chain of inequalities
  have hbound : ∀ ε : ℝ, 0 < ε →
      StationarityTest.Supplement.vnEntropy
          ((((c ε)⁻¹ : ℝ) : ℂ) • (ρ + ((ε : ℝ) : ℂ) • (1 : Matrix κA κA ℂ))) ≤
        r * (shannon p + ∑ j, p j * StationarityTest.Supplement.vnEntropy
          ((((c ε)⁻¹ : ℝ) : ℂ) • (ρs j + ((ε : ℝ) : ℂ) • (1 : Matrix κA κA ℂ)))) := by
    intro ε hε
    have hcpos : 0 < c ε := by simp only [hcdef]; positivity
    have hc1 : 1 + ε ≤ c ε := by simp only [hcdef]; nlinarith
    set E : Matrix κA κA ℂ := ((ε : ℝ) : ℂ) • (1 : Matrix κA κA ℂ) with hE
    set ci : ℂ := (((c ε)⁻¹ : ℝ) : ℂ) with hci
    set ρε := ci • (ρ + E) with hρε
    set ρsε : Fin r → Matrix κA κA ℂ := fun j => ci • (ρs j + E) with hρsε
    set σε := ∑ j, ((p j : ℝ) : ℂ) • ρsε j with hσεdef
    have hσε : σε = ci • (σ + E) := by
      have e1 : ∀ j, ((p j : ℝ) : ℂ) • ρsε j = ci • (((p j : ℝ) : ℂ) • ρs j) + (ci * ((p j : ℝ) : ℂ)) • E := by
        intro j
        simp only [hρsε, smul_add, smul_smul, mul_comm]
      rw [hσεdef, Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.sum_smul, ← Finset.mul_sum, smul_add]
      congr 1
      have : ∑ j, ((p j : ℝ) : ℂ) = 1 := by exact_mod_cast hp1
      rw [this, mul_one]
    have hρε_psd : ρε.PosSemidef := (pert_posDef ρ hρ_psd (c ε) ε hcpos hε).posSemidef
    have hρε_tr : ρε.trace = 1 := pert_trace ρ hρ_tr ε hε.le
    have hσε_pd : σε.PosDef := by
      rw [hσε]
      exact pert_posDef σ hσ_psd (c ε) ε hcpos hε
    have hσε_tr : σε.trace = 1 := by
      rw [hσε]
      exact pert_trace σ hσ_tr ε hε.le
    have hρsε_pd : ∀ j, (ρsε j).PosDef := fun j => pert_posDef (ρs j) (hρs_psd j) (c ε) ε hcpos hε
    have hρsε_tr : ∀ j, (ρsε j).trace = 1 := fun j => pert_trace (ρs j) (hρs_tr j) ε hε.le
    have hK := klein ρε σε hρε_psd hσε_pd (by rw [hρε_tr, hσε_tr])
    have hneg : (-(cfc Real.log σε)).PosSemidef := by
      rw [hσε]
      exact neg_log_pert σ hσ_psd hσ_tr (c ε) ε hε hc1
    have hop' : (((r : ℝ) : ℂ) • σε - ρε).PosSemidef := by
      have e : ((r : ℝ) : ℂ) • σε - ρε =
          ci • ((((r : ℝ) : ℂ) • σ - ρ) + ((((r : ℝ) - 1) : ℝ) : ℂ) • E) := by
        rw [hσε, hρε]
        simp only [smul_add, smul_sub, smul_smul]
        push_cast
        rw [mul_comm ci]
        module
      rw [e]
      refine (hop.add ?_).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hcpos.le))
      rw [hE, smul_smul, ← Complex.ofReal_mul]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by nlinarith))
    have hM := cross_le ρε σε (cfc Real.log σε) r hop' hneg
    have hV := vn_cross σε hσε_pd.1
    have hMix := mixture p hp ρsε hρsε_pd hρsε_tr hσε_pd
    calc StationarityTest.Supplement.vnEntropy ρε ≤ -(ρε * cfc Real.log σε).trace.re := hK
      _ ≤ r * (-(σε * cfc Real.log σε).trace.re) := hM
      _ = r * StationarityTest.Supplement.vnEntropy σε := by rw [hV]
      _ ≤ r * (shannon p + ∑ j, p j * StationarityTest.Supplement.vnEntropy (ρsε j)) :=
          mul_le_mul_of_nonneg_left hMix (by positivity)
  -- pass to the limit `ε → 0⁺`
  have hcl : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto c (𝓝 0) (𝓝 (1 + N * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    rw [mul_zero, add_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hL := tendsto_vn_pert ρ hρ_psd.1 c hcl
  have hR : Tendsto (fun ε : ℝ => (r : ℝ) * (shannon p + ∑ j, p j *
      StationarityTest.Supplement.vnEntropy
        ((((c ε)⁻¹ : ℝ) : ℂ) • (ρs j + ((ε : ℝ) : ℂ) • (1 : Matrix κA κA ℂ)))))
      (𝓝[>] 0) (𝓝 ((r : ℝ) * (shannon p + ∑ j, p j *
        StationarityTest.Supplement.vnEntropy (ρs j)))) :=
    (tendsto_const_nhds.add (tendsto_finsetSum _ (fun j _ =>
      (tendsto_vn_pert (ρs j) (hρs_psd j).1 c hcl).const_mul (p j)))).const_mul (r : ℝ)
  have hfin := le_of_tendsto_of_tendsto hL hR (eventually_nhdsWithin_of_forall hbound)
  exact hfin
