-- Prove2me | solution 1 for QuarticGauss390.EigenBound.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:54.545213+00:00
-- url     : https://prove2.me/submissions/98e3a0de-27e8-4cd4-a2da-a8736148a465

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Definitions.hex_96.hex_03.Def_QuarticGauss390_EigenBound_MatrixNorms
import Theorems.hex_c7.hex_92.Thm_QuarticGauss390_EigenBound_proposition_3_3
import Theorems.hex_58.hex_2d.Thm_QuarticGauss390_EigenBound_lemma_4_3
import Theorems.hex_df.hex_d1.Thm_QuarticGauss390_EigenBound_eq_2_4
import Theorems.hex_9b.hex_01.Thm_QuarticGauss390_EigenBound_claim_2_3

open Matrix
open scoped ComplexOrder

namespace QG390Main
open QuarticGauss390.EigenBound

lemma c_anti {n : ℕ} (C : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma qOp_comm {n : ℕ} (C : CAR n) (p r : Pair n)
    (h1 : p.1.1 ≠ r.1.1) (h2 : p.1.1 ≠ r.1.2) (h3 : p.1.2 ≠ r.1.1) (h4 : p.1.2 ≠ r.1.2) :
    qOp C p * qOp C r = qOp C r * qOp C p := by
  unfold qOp
  simp only [smul_mul_smul_comm]
  congr 1
  set a := C.c p.1.1
  set b := C.c p.1.2
  set c := C.c r.1.1
  set d := C.c r.1.2
  have hbc : b * c = -(c * b) := c_anti C h3
  have hbd : b * d = -(d * b) := c_anti C h4
  have hac : a * c = -(c * a) := c_anti C h1
  have had : a * d = -(d * a) := c_anti C h2
  calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -(a * c * (b * d)) := by rw [hbc]; noncomm_ring
    _ = -(a * c * -(d * b)) := by rw [hbd]
    _ = (a * c) * d * b := by noncomm_ring
    _ = -(c * a) * d * b := by rw [hac]
    _ = -(c * (a * d) * b) := by noncomm_ring
    _ = -(c * -(d * a) * b) := by rw [had]
    _ = c * d * (a * b) := by noncomm_ring

lemma coef_symm {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    (coefMatrix C (quartic C w)).IsSymm := by
  obtain ⟨h0, -, -, h3⟩ := claim_2_3 hn C w
  ext p r
  simp only [transpose_apply]
  by_cases hov : (p.1.1 = r.1.1 ∨ p.1.1 = r.1.2 ∨ p.1.2 = r.1.1 ∨ p.1.2 = r.1.2)
  · have hov' : (r.1.1 = p.1.1 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1 ∨ r.1.2 = p.1.2) := by
      rcases hov with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    rw [h0 p r hov, h0 r p hov']
  · push Not at hov
    obtain ⟨h1, h2, h3', h4⟩ := hov
    have e1 := h3 p r
    have e2 := h3 r p
    rw [mul_assoc, qOp_comm C p r h1 h2 h3' h4, ← mul_assoc] at e1
    have := e1.symm.trans e2
    exact_mod_cast this.symm

lemma moment_symm_of {n : ℕ} (C : CAR n) (X : Op n) (hX : X.IsHermitian) :
    (momentMatrix C X).IsSymm := by
  ext p r
  simp only [momentMatrix, transpose_apply, of_apply]
  have hq : ∀ s : Pair n, (qOp C s)ᴴ = qOp C s := by
    intro s
    unfold qOp
    rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
      c_anti C (ne_of_lt s.2).symm]
    simp [Complex.conj_I]
  have : (X * qOp C r * qOp C p).trace = star ((X * qOp C p * qOp C r).trace) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, hq, hX.eq]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  simp

lemma frob_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobNorm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma trace_mul_le_frob {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (hB : B.IsSymm) :
    (A * B).trace ≤ frobNorm A * frobNorm B := by
  have htr : (A * B).trace = ∑ x : ι × ι, A x.1 x.2 * B x.1 x.2 := by
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show B j i = B i j from by simpa using congrFun (congrFun hB i) j]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : ι × ι => A x.1 x.2)
    (fun x : ι × ι => B x.1 x.2)
  rw [← htr] at hcs
  have hA : ∑ x : ι × ι, A x.1 x.2 ^ 2 = frobNorm A ^ 2 := by
    rw [frob_sq, Fintype.sum_prod_type]
  have hB' : ∑ x : ι × ι, B x.1 x.2 ^ 2 = frobNorm B ^ 2 := by
    rw [frob_sq, Fintype.sum_prod_type]
  rw [hA, hB', ← mul_pow] at hcs
  have h0 : 0 ≤ frobNorm A * frobNorm B :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq' hcs h0 |>.2

lemma gauss_bdd {n : ℕ} (C : CAR n) (H : Op n) :
    BddAbove {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧ e = (star g ⬝ᵥ (H *ᵥ g)).re} := by
  refine ⟨∑ i, ∑ j, ‖H i j‖, ?_⟩
  rintro e ⟨g, hg, rfl⟩
  have hgi : ∀ i, ‖g i‖ ≤ 1 := by
    intro i
    have hs := hg.1
    unfold IsState at hs
    have h1 : (star g ⬝ᵥ g).re = ∑ k, ‖g k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star (g k) = (starRingEnd ℂ) (g k) from rfl, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hs, Complex.one_re] at h1
    have : ‖g i‖ ^ 2 ≤ 1 := by
      rw [h1]
      exact Finset.single_le_sum (f := fun k => ‖g k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (g i)]
  calc (star g ⬝ᵥ (H *ᵥ g)).re ≤ ‖star g ⬝ᵥ (H *ᵥ g)‖ := Complex.re_le_norm _
    _ = ‖∑ i, ∑ j, star (g i) * (H i j * g j)‖ := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, ‖star (g i) * (H i j * g j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖H i j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        have := hgi i; have := hgi j
        have := norm_nonneg (H i j); have := norm_nonneg (g i); have := norm_nonneg (g j)
        nlinarith [mul_le_mul_of_nonneg_left (hgi j) (norm_nonneg (H i j))]

end QG390Main

open QuarticGauss390.EigenBound QG390Main in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    lambdaMax (quartic C w) ≤
      gaussOpt C (quartic C w) + 5 * Real.sqrt n * sigma n (quartic C w) := by
  have hsymm := coef_symm hn C w
  obtain ⟨-, h24, -⟩ := eq_2_4 hn C
  obtain ⟨-, htr2, hHC, -⟩ := claim_2_3 hn C w
  set H := quartic C w with hH
  set Cm := coefMatrix C H with hCm
  -- energy of any density in terms of the moment matrix
  have hE : ∀ ρ : Op n, IsDensity ρ → (expect ρ H).re = (Cm * momentMatrix C ρ).trace / 6 := by
    intro ρ hρ
    have h := h24 ρ hρ Cm hsymm
    rw [hHC] at h
    have : expect ρ ((6 : ℂ) • H) = 6 * expect ρ H := by
      simp [expect, Matrix.mul_smul, trace_smul]
    rw [this] at h
    have h' : expect ρ H = (((Cm * momentMatrix C ρ).trace / 6 : ℝ) : ℂ) := by
      push_cast; rw [← h]; ring
    rw [h', Complex.ofReal_re]
  have hfC : frobNorm Cm = Real.sqrt 6 * sigma n H := by
    have hsq : frobNorm Cm ^ 2 = 6 * sigma n H ^ 2 := by
      rw [frob_sq, ← htr2]
      simp only [trace, diag, mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sq, show Cm j i = Cm i j from by simpa using congrFun (congrFun hsymm i) j]
    have h0 : 0 ≤ frobNorm Cm := Real.sqrt_nonneg _
    have hs0 : 0 ≤ sigma n H := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq h0, hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs0]
  apply csSup_le
  · refine ⟨_, ((2 : ℂ) ^ n)⁻¹ • (1 : Op n), ⟨?_, ?_⟩, rfl⟩
    · exact PosSemidef.one.smul (by positivity)
    · rw [trace_smul, trace_one]
      simp [Fintype.card_fun, Fintype.card_fin]
  rintro e ⟨ρ, hρ, rfl⟩
  obtain ⟨K, p, g, -, hp0, hp1, hg, hω⟩ := proposition_3_3 hn C ρ hρ
  set ω : Op n := ∑ k, (p k : ℂ) • pureProj (g k) with hωdef
  obtain ⟨-, -, hop⟩ := hω
  have hωd : IsDensity ω := by
    constructor
    · refine posSemidef_sum _ fun k _ => ?_
      have := (posSemidef_vecMulVec_self_star (g k)).smul (hp0 k)
      simpa [pureProj, Complex.real_smul] using this
    · rw [hωdef, trace_sum]
      simp only [trace_smul, pureProj, trace_vecMulVec]
      have : ∀ k, (g k ⬝ᵥ star (g k)) = 1 := by
        intro k; rw [dotProduct_comm]; exact (hg k).1
      simp only [this, smul_eq_mul, mul_one]
      exact_mod_cast hp1
  have hF := lemma_4_3 hn C ρ ω hρ hωd hop
  have hDs : (momentMatrix C ρ - momentMatrix C ω).IsSymm :=
    (moment_symm_of C ρ hρ.1.1).sub (moment_symm_of C ω hωd.1.1)
  have hdiff : (expect ρ H).re - (expect ω H).re ≤ 5 * Real.sqrt n * sigma n H := by
    rw [hE ρ hρ, hE ω hωd, ← sub_div, ← trace_sub, ← Matrix.mul_sub]
    have := trace_mul_le_frob Cm _ hDs
    rw [hfC] at this
    have hs0 : 0 ≤ sigma n H := Real.sqrt_nonneg _
    have h6n : Real.sqrt (6 * n) = Real.sqrt 6 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
    have h66 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    rw [h6n] at hF
    have := this.trans (mul_le_mul_of_nonneg_left hF
      (mul_nonneg (Real.sqrt_nonneg 6) hs0))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
    have key : Real.sqrt 6 * sigma n H * (5 * (Real.sqrt 6 * Real.sqrt n)) =
        5 * Real.sqrt n * sigma n H * 6 := by
      linear_combination (5 * sigma n H * Real.sqrt n) * h66
    linarith
  have hωG : (expect ω H).re ≤ gaussOpt C H := by
    have : (expect ω H).re = ∑ k, p k * (star (g k) ⬝ᵥ (H *ᵥ g k)).re := by
      simp only [expect, hωdef, Finset.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, trace_smul, pureProj, vecMulVec_eq Unit, Matrix.mul_assoc,
        trace_mul_comm, Matrix.mul_assoc]
      simp [trace, mulVec, dotProduct, replicateRow, replicateCol, Matrix.mul_apply,
        Complex.re_ofReal_mul, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [this]
    have hb := gauss_bdd C H
    calc ∑ k, p k * (star (g k) ⬝ᵥ (H *ᵥ g k)).re ≤ ∑ k, p k * gaussOpt C H :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (le_csSup hb ⟨g k, hg k, rfl⟩) (hp0 k)
      _ = gaussOpt C H := by rw [← Finset.sum_mul, hp1, one_mul]
  linarith
