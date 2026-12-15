-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P01.lemma7_testing_properties
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:08:56.812003+00:00
-- url     : https://prove2.me/submissions/ff0dc827-b2af-434e-9654-0fbbd533f013

import Definitions.hex_a5.hex_8e.Def_QAlgorithms_Papers_Independent_Bridge50_P01

noncomputable section

open QAlgorithms Filter MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder ENNReal Kronecker Matrix.Norms.L2Operator MatrixOrder Pointwise

open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Information100.P58 (testingBeta testingD)
open QAlgorithms.Papers.Independent.Information100.P80 (log2)
open QAlgorithms.Papers.Independent.Dependency50.P24 (cqState)
open QAlgorithms.Papers.Independent.Frontier30.P01 (classicalState)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace L7Aux

lemma trace_mul_psd_nonneg {I : Type} [Fintype I] [DecidableEq I] {Q S : Matrix I I ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) : 0 ≤ effectProb Q S := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  unfold effectProb
  have h : (Q * (star B * B)).trace = (B * Q * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h]
  have := (hQ.mul_mul_conjTranspose_same B).trace_nonneg
  exact (RCLike.nonneg_iff.mp this).1

lemma one_effect {I : Type} [Fintype I] [DecidableEq I] : IsEffect (1 : Matrix I I ℂ) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  simpa using (Matrix.PosSemidef.zero : (0 : Matrix I I ℂ).PosSemidef)

def feas {I : Type} [Fintype I] [DecidableEq I] (e : ℝ) (rho sigma : Matrix I I ℂ) : Set ℝ :=
  {v : ℝ | ∃ T : Matrix I I ℂ, IsEffect T ∧ 1 - e ≤ effectProb T rho ∧ v = effectProb T sigma}

lemma beta_eq {I : Type} [Fintype I] [DecidableEq I] (e : ℝ) (rho sigma : Matrix I I ℂ) :
    testingBeta e rho sigma = sInf (feas e rho sigma) := rfl

lemma feas_nonempty {I : Type} [Fintype I] [DecidableEq I] (e : ℝ) (he : 0 ≤ e)
    (rho sigma : Matrix I I ℂ) (hr : IsDensityMatrix rho) : (feas e rho sigma).Nonempty := by
  refine ⟨_, 1, one_effect, ?_, rfl⟩
  have : effectProb (1 : Matrix I I ℂ) rho = 1 := by simp [effectProb, hr.2]
  rw [this]; linarith

lemma feas_nonneg {I : Type} [Fintype I] [DecidableEq I] (e : ℝ)
    (rho sigma : Matrix I I ℂ) (hs : sigma.PosSemidef) : ∀ v ∈ feas e rho sigma, 0 ≤ v := by
  rintro v ⟨T, hT, -, rfl⟩
  exact trace_mul_psd_nonneg hT.1 hs

lemma feas_bdd {I : Type} [Fintype I] [DecidableEq I] (e : ℝ)
    (rho sigma : Matrix I I ℂ) (hs : sigma.PosSemidef) : BddBelow (feas e rho sigma) :=
  ⟨0, fun v hv => feas_nonneg e rho sigma hs v hv⟩

lemma beta_nonneg {I : Type} [Fintype I] [DecidableEq I] (e : ℝ)
    (rho sigma : Matrix I I ℂ) (hs : sigma.PosSemidef) : 0 ≤ testingBeta e rho sigma :=
  Real.sInf_nonneg (feas_nonneg e rho sigma hs)

lemma D_eq {I : Type} [Fintype I] [DecidableEq I] (e : ℝ) (rho sigma : Matrix I I ℂ) :
    testingD e rho sigma = (if testingBeta e rho sigma = 0 then ⊤ else
      ((-Real.logb 2 (testingBeta e rho sigma) : ℝ) : EReal)) := rfl

lemma D_anti {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e e' : ℝ) (rho sigma : Matrix I I ℂ) (rho' sigma' : Matrix J J ℂ)
    (h0 : 0 ≤ testingBeta e' rho' sigma')
    (hle : testingBeta e' rho' sigma' ≤ testingBeta e rho sigma) :
    testingD e rho sigma ≤ testingD e' rho' sigma' := by
  rw [D_eq, D_eq]
  by_cases hb' : testingBeta e' rho' sigma' = 0
  · simp [hb']
  · have hpos : 0 < testingBeta e' rho' sigma' := lt_of_le_of_ne h0 (Ne.symm hb')
    have hb : testingBeta e rho sigma ≠ 0 := by linarith
    rw [if_neg hb, if_neg hb']
    exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hpos hle))


lemma effectProb_sub {I : Type} [Fintype I] (T A B : Matrix I I ℂ) :
    effectProb T (A - B) = effectProb T A - effectProb T B := by
  simp [effectProb, Matrix.mul_sub, Matrix.trace_sub]

lemma effectProb_smul {I : Type} [Fintype I] (T A : Matrix I I ℂ) (a : ℝ) :
    effectProb T ((a : ℂ) • A) = a * effectProb T A := by
  simp [effectProb, Matrix.mul_smul, Matrix.trace_smul]

lemma part1 {I : Type} [Fintype I] [DecidableEq I] (e : ℝ) (he : 0 ≤ e)
    (rho sigma sigmaL : Matrix I I ℂ) (hr : IsDensityMatrix rho) (hs : sigma.PosSemidef)
    (hd : (sigmaL - sigma).PosSemidef) : testingD e rho sigmaL ≤ testingD e rho sigma := by
  apply D_anti _ _ _ _ _ _ (beta_nonneg e rho sigma hs)
  rw [beta_eq, beta_eq]
  apply le_csInf (feas_nonempty e he rho sigmaL hr)
  rintro v ⟨T, hT, hp, rfl⟩
  calc sInf (feas e rho sigma) ≤ effectProb T sigma :=
        csInf_le (feas_bdd e rho sigma hs) ⟨T, hT, hp, rfl⟩
    _ ≤ effectProb T sigmaL := by
        have := trace_mul_psd_nonneg hT.1 hd
        rw [effectProb_sub] at this; linarith

lemma part2 {I : Type} [Fintype I] [DecidableEq I] (e : ℝ)
    (rho sigma : Matrix I I ℂ) (a : ℝ) (ha : 0 < a) :
    testingD e rho ((a : ℂ) • sigma) = testingD e rho sigma - (log2 a : EReal) := by
  have hset : feas e rho ((a : ℂ) • sigma) = a • feas e rho sigma := by
    ext v; constructor
    · rintro ⟨T, hT, hp, rfl⟩
      exact ⟨effectProb T sigma, ⟨T, hT, hp, rfl⟩, by rw [effectProb_smul]; rfl⟩
    · rintro ⟨w, ⟨T, hT, hp, rfl⟩, rfl⟩
      exact ⟨T, hT, hp, by rw [effectProb_smul]; rfl⟩
  have hb : testingBeta e rho ((a : ℂ) • sigma) = a * testingBeta e rho sigma := by
    rw [beta_eq, beta_eq, hset, Real.sInf_smul_of_nonneg ha.le]; rfl
  rw [D_eq, D_eq, hb]
  by_cases h0 : testingBeta e rho sigma = 0
  · simp [h0]
  · have h1 : a * testingBeta e rho sigma ≠ 0 := mul_ne_zero ha.ne' h0
    rw [if_neg h1, if_neg h0, Real.logb_mul ha.ne' h0]
    have : log2 a = Real.logb 2 a := rfl
    rw [this, ← EReal.coe_sub]
    congr 1; ring


lemma spec_eq {I : Type} [Fintype I] [DecidableEq I] {b : Matrix I I ℂ} (hb : b.IsHermitian) :
    b = (hb.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun k => ((hb.eigenvalues k : ℝ) : ℂ)) * star (hb.eigenvectorUnitary : Matrix I I ℂ) := by
  conv_lhs => rw [hb.spectral_theorem]
  simp [Function.comp_def]

lemma traceNorm_herm {I : Type} [Fintype I] [DecidableEq I] {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  have hsa : IsSelfAdjoint Δ := hΔ
  unfold traceNorm
  have h1 : Δᴴ * Δ = cfc (fun x : ℝ => x ^ 2) Δ := by
    rw [cfc_pow (fun x : ℝ => x) 2 Δ, cfc_id' ℝ Δ, hΔ.eq, pow_two]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) Δ]
  have h2 : (Real.sqrt ∘ fun x : ℝ => x ^ 2) = fun x => |x| := by
    funext x; simp [Real.sqrt_sq_eq_abs]
  rw [h2, hΔ.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

lemma effect_le_half_traceNorm {I : Type} [Fintype I] [DecidableEq I] {Q Δ : Matrix I I ℂ}
    (hQ : IsEffect Q) (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0) :
    effectProb Q Δ ≤ traceNorm Δ / 2 := by
  set U : Matrix I I ℂ := (hΔ.eigenvectorUnitary : Matrix I I ℂ) with hU
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self _
  set C : Matrix I I ℂ := star U * Q * U with hC
  have hCpsd : C.PosSemidef := by
    rw [hC, Matrix.star_eq_conjTranspose]; exact hQ.1.conjTranspose_mul_mul_same U
  have h1C : (1 - C).PosSemidef := by
    have : 1 - C = star U * (1 - Q) * U := by
      rw [hC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]
    rw [this, Matrix.star_eq_conjTranspose]; exact hQ.2.conjTranspose_mul_mul_same U
  have hsum : ∑ j, hΔ.eigenvalues j = 0 := by
    have := congrArg Complex.re (hΔ.trace_eq_sum_eigenvalues)
    rw [htr] at this
    simpa using this.symm
  have heP : effectProb Q Δ = ∑ i, (C i i).re * hΔ.eigenvalues i := by
    unfold effectProb
    have : (Q * Δ).trace = (C * Matrix.diagonal (fun k => ((hΔ.eigenvalues k : ℝ) : ℂ))).trace := by
      conv_lhs => rw [spec_eq hΔ]
      rw [hC, ← hU]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    rw [this, Matrix.trace]
    simp [Matrix.mul_diagonal, Complex.mul_re]
  have hci : ∀ i, 0 ≤ (C i i).re ∧ (C i i).re ≤ 1 := by
    intro i
    have a := hCpsd.diag_nonneg (i := i)
    have b := h1C.diag_nonneg (i := i)
    constructor
    · exact (RCLike.nonneg_iff.mp a).1
    · have := (RCLike.nonneg_iff.mp b).1
      simp [Matrix.sub_apply] at this
      linarith
  rw [heP, traceNorm_herm hΔ]
  have key : ∀ i, (C i i).re * hΔ.eigenvalues i ≤ (|hΔ.eigenvalues i| + hΔ.eigenvalues i) / 2 := by
    intro i
    obtain ⟨c0, c1⟩ := hci i
    rcases le_total 0 (hΔ.eigenvalues i) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  calc ∑ i, (C i i).re * hΔ.eigenvalues i ≤ ∑ i, (|hΔ.eigenvalues i| + hΔ.eigenvalues i) / 2 :=
        Finset.sum_le_sum fun i _ => key i
    _ = (∑ i, |hΔ.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, add_zero]


lemma traceNorm_sub_comm {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    traceNorm (A - B) = traceNorm (B - A) := by
  unfold traceNorm
  have : B - A = -(A - B) := by abel
  rw [this, Matrix.conjTranspose_neg, neg_mul_neg]

lemma part4 {I : Type} [Fintype I] [DecidableEq I] (e d : ℝ) (he : 0 ≤ e)
    (rho rhoNear sigma : Matrix I I ℂ) (hr : IsDensityMatrix rho) (hrN : IsDensityMatrix rhoNear)
    (hd : traceNorm (rho - rhoNear) / 2 ≤ d) (hs : sigma.PosSemidef) :
    testingD e rhoNear sigma ≤ testingD (e + d) rho sigma := by
  apply D_anti _ _ _ _ _ _ (beta_nonneg _ rho sigma hs)
  rw [beta_eq, beta_eq]
  apply le_csInf (feas_nonempty e he rhoNear sigma hrN)
  rintro v ⟨T, hT, hp, rfl⟩
  apply csInf_le (feas_bdd _ rho sigma hs)
  refine ⟨T, hT, ?_, rfl⟩
  have hH : (rhoNear - rho).IsHermitian := hrN.1.1.sub hr.1.1
  have htr : (rhoNear - rho).trace = 0 := by rw [Matrix.trace_sub, hr.2, hrN.2, sub_self]
  have h := effect_le_half_traceNorm hT hH htr
  rw [effectProb_sub, ← traceNorm_sub_comm] at h
  linarith

def blk {X B : Type} [Fintype X] [DecidableEq X] (M : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  ∑ x, Matrix.kronecker (Matrix.diagonal (Pi.single x (1 : ℂ))) (M x)

lemma blk_apply {X B : Type} [Fintype X] [DecidableEq X] (M : X → Matrix B B ℂ) (a c : X) (b d : B) :
    blk M (a, b) (c, d) = if a = c then M a b d else 0 := by
  unfold blk
  rw [Matrix.sum_apply]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  by_cases h : a = c
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [Pi.single_apply, Ne.symm hx]
    · simp
  · simp [h]

lemma blk_psd {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (M : X → Matrix B B ℂ) (hM : ∀ x, (M x).PosSemidef) : (blk M).PosSemidef := by
  unfold blk
  apply Matrix.posSemidef_sum
  intro x _
  apply Matrix.PosSemidef.kronecker _ (hM x)
  apply Matrix.PosSemidef.diagonal
  intro y
  by_cases h : y = x
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma classical_eq {X : Type} [DecidableEq X] (q : X → ℝ) :
    classicalState q = Matrix.diagonal (fun x => (q x : ℂ)) := by
  ext x y; by_cases h : x = y <;> simp [classicalState, Matrix.diagonal, h]

lemma tr_blk_cq {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (M : X → Matrix B B ℂ) (p : X → ℝ) (rho : X → Matrix B B ℂ) :
    effectProb (blk M) (cqState p rho) = ∑ x, p x * effectProb (M x) (rho x) := by
  unfold effectProb
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, blk_apply, cqState]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single x]
  · simp [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum, Complex.mul_re]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro d _ <;> ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma tr_blk_prod {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (M : X → Matrix B B ℂ) (q : X → ℝ) (sigma : Matrix B B ℂ) :
    effectProb (blk M) (Matrix.kronecker (classicalState q) sigma) =
      ∑ x, q x * effectProb (M x) sigma := by
  unfold effectProb
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, blk_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, classicalState]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single x]
  · simp [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum, Complex.mul_re]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro d _ <;> ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma one_blk {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (M : X → Matrix B B ℂ) : 1 - blk M = blk (fun x => 1 - M x) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.sub_apply, blk_apply, blk_apply]
  by_cases h : a = c
  · subst h; simp [Matrix.one_apply]
  · simp [h, Matrix.one_apply]

lemma part3 (e : ℝ) (he : 0 ≤ e) {X B : Type} [Fintype X] [Fintype B] [DecidableEq X] [DecidableEq B]
    [Nonempty X] (p q : X → ℝ) (rho : X → Matrix B B ℂ) (sigma : Matrix B B ℂ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : (∑ x, p x) = 1) (hq0 : ∀ x, 0 ≤ q x) (hq1 : (∑ x, q x) = 1)
    (hr : ∀ x, IsDensityMatrix (rho x)) (hs : IsDensityMatrix sigma) :
    (Finset.univ.inf (fun x => testingD e (rho x) sigma)) ≤
      testingD e (cqState p rho) (Matrix.kronecker (classicalState q) sigma) := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ
    (fun x => testingBeta e (rho x) sigma) Finset.univ_nonempty
  have hkpsd : (Matrix.kronecker (classicalState q) sigma).PosSemidef := by
    apply Matrix.PosSemidef.kronecker _ hs.1
    rw [classical_eq]
    exact Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.2 (hq0 x)
  refine le_trans (Finset.inf_le (Finset.mem_univ x0)) ?_
  apply D_anti _ _ _ _ _ _ (beta_nonneg _ _ _ hkpsd)
  apply le_of_forall_pos_le_add
  intro η hη
  have hex : ∀ x, ∃ T : Matrix B B ℂ, IsEffect T ∧ 1 - e ≤ effectProb T (rho x) ∧
      effectProb T sigma < testingBeta e (rho x) sigma + η := by
    intro x
    obtain ⟨v, ⟨T, hT, hpT, rfl⟩, hv⟩ :=
      Real.lt_sInf_add_pos (feas_nonempty e he (rho x) sigma (hr x)) hη
    exact ⟨T, hT, hpT, hv⟩
  choose T hT hpT hcT using hex
  have hEff : IsEffect (blk T) := by
    refine ⟨blk_psd T fun x => (hT x).1, ?_⟩
    rw [one_blk]; exact blk_psd _ fun x => (hT x).2
  rw [beta_eq]
  apply csInf_le_of_le (feas_bdd _ _ _ hkpsd) ⟨blk T, hEff, ?_, rfl⟩
  · rw [tr_blk_prod]
    calc ∑ x, q x * effectProb (T x) sigma ≤ ∑ x, q x * (testingBeta e (rho x0) sigma + η) := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (hq0 x)
          linarith [hcT x, hx0 x (Finset.mem_univ x)]
      _ = testingBeta e (rho x0) sigma + η := by rw [← Finset.sum_mul, hq1, one_mul]
  · rw [tr_blk_cq]
    calc 1 - e = ∑ x, p x * (1 - e) := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpT x) (hp0 x)

end L7Aux

open L7Aux in
theorem solution (epsilon : ℝ) (h0 : 0 < epsilon) (h1 : epsilon < 1) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (rho sigma sigmaLarge : Op I),
      IsDensityMatrix rho → sigma.PosSemidef → (sigmaLarge - sigma).PosSemidef →
      testingD epsilon rho sigmaLarge ≤ testingD epsilon rho sigma) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (rho sigma : Op I) (alpha : ℝ),
      IsDensityMatrix rho → sigma.PosSemidef → 0 < alpha →
      testingD epsilon rho ((alpha : ℂ) • sigma) =
        testingD epsilon rho sigma - (log2 alpha : EReal)) ∧
    (∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq X] [DecidableEq B]
      [Nonempty X] [Nonempty B] (p q : X → ℝ) (rho : X → Op B) (sigma : Op B),
      (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
      (∀ x, IsDensityMatrix (rho x)) → IsDensityMatrix sigma →
      (Finset.univ.inf (fun x => testingD epsilon (rho x) sigma)) ≤
        testingD epsilon (cqState p rho) (Matrix.kronecker (classicalState q) sigma)) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (rho rhoNear sigma : Op I) (delta : ℝ),
      0 < delta → delta < 1 - epsilon → IsDensityMatrix rho → IsDensityMatrix rhoNear →
      traceNorm (rho - rhoNear) / 2 ≤ delta → sigma.PosSemidef →
      testingD epsilon rhoNear sigma ≤ testingD (epsilon + delta) rho sigma) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ _ _ rho sigma sigmaL hr hs hd
    exact part1 epsilon h0.le rho sigma sigmaL hr hs hd
  · intro I _ _ _ rho sigma a _ _ ha
    exact part2 epsilon rho sigma a ha
  · intro X B _ _ _ _ _ _ p q rho sigma hp0 hp1 hq0 hq1 hr hs
    exact part3 epsilon h0.le p q rho sigma hp0 hp1 hq0 hq1 hr hs
  · intro I _ _ _ rho rhoNear sigma d _ _ hr hrN hd hs
    exact part4 epsilon d h0.le rho rhoNear sigma hr hrN hd hs
