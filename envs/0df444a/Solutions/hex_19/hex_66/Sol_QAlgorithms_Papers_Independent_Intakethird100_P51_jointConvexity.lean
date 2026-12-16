-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.jointConvexity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T21:26:08.250243+00:00
-- url     : https://prove2.me/submissions/456227f5-6288-40e4-8577-386b00e02313

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_7a.hex_de.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_klein
import Theorems.hex_a1.hex_a0.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_liebConcavity
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

open QAlgorithms.Papers.Independent.Information100.P27 (average)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (klein liebConcavity)
open NormedSpace (exp)
open scoped MatrixOrder

namespace Mixing
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
set_option linter.unusedSectionVars false

private lemma exp_pd {H : Mat A} (h : IsSelfAdjoint H) : (exp H).PosDef :=
  (nonneg_iff_posSemidef.mp h.exp_nonneg).posDef_iff_isUnit.mpr (Matrix.isUnit_exp H)

private lemma logHerm (Z : Mat A) : IsSelfAdjoint (CFC.log Z) := by
  unfold CFC.log
  exact cfc_predicate _ _

private lemma xlog {X : Mat A} (h : X.PosDef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * CFC.log X := by
  unfold CFC.log
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp


private lemma finiteD {X Y : Mat A} (hx : X.PosDef) (hy : Y.PosDef) :
    (relativeEntropy X Y).toReal = (X * (CFC.log X - CFC.log Y)).trace.re := by
  have hi : Function.Injective Y.mulVecLin := mulVec_injective_iff_isUnit.mpr hy.isUnit
  have hs : IsSupported X Y := by
    unfold IsSupported; rw [LinearMap.ker_eq_bot.mpr hi]; exact bot_le
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, xlog hx, Matrix.mul_sub]
  rfl

private def F (H X : Mat A) : ℝ := (exp (H + CFC.log X)).trace.re

private lemma homog (H : Mat A) {X : Mat A} (hx : X.PosDef) {t : ℝ} (ht : 0 < t) :
    F H (t • X) = t * F H X := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  have eq : exp (algebraMap ℝ (Mat A) (Real.log t)) = algebraMap ℝ (Mat A) t := by
    rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.exp_log ht]
  unfold F
  rw [CFC.log_smul' X ht hx.isStrictlyPositive, add_left_comm,
    NormedSpace.exp_add_of_commute (Algebra.commutes _ _), eq, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma superadd [Nonempty A] {H X Y : Mat A} (hh : H.IsHermitian)
    (hx : X.PosDef) (hy : Y.PosDef) : F H X + F H Y ≤ F H (X + Y) := by
  have h := liebConcavity H X Y hh hx hy (1/2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  have eq (Z : Mat A) : (((1 / 2 : ℝ) : ℂ) • Z) = (1 / 2 : ℝ) • Z := by
    ext i j; simp [Complex.real_smul]
  rw [eq, eq, ← smul_add] at h
  change 1/2 * F H X + 1/2 * F H Y ≤ F H ((1/2 : ℝ) • (X + Y)) at h
  rw [homog H (hx.add hy) (by norm_num)] at h
  linarith

private lemma avg_pd [Nonempty J] {w : J → ℝ} (hw : ∀ i, 0 < w i)
    {X : J → Mat A} (hp : ∀ i, (X i).PosDef) : (average w X).PosDef :=
  posDef_sum Finset.univ_nonempty fun i _ => (hp i).smul (Complex.zero_lt_real.mpr (hw i))

private lemma avg_bound [Nonempty A] [Nonempty J] {w : J → ℝ} (hw : ∀ i, 0 < w i)
    {X : J → Mat A} (hp : ∀ i, (X i).PosDef) {H : Mat A} (hh : H.IsHermitian) :
    ∑ i, w i * F H (X i) ≤ F H (average w X) := by
  classical
  let Y := fun i => (w i : ℂ) • X i
  have hy (i) : (Y i).PosDef := (hp i).smul (Complex.zero_lt_real.mpr (hw i))
  have he (i) : F H (Y i) = w i * F H (X i) := by
    have q : Y i = w i • X i := by ext; simp [Y, Complex.real_smul]
    rw [q, homog H (hp i) (hw i)]
  have aux (s : Finset J) (hs : s.Nonempty) : ∑ i ∈ s, F H (Y i) ≤ F H (∑ i ∈ s, Y i) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      rcases s.eq_empty_or_nonempty with h|h
      · simp [h]
      exact (add_le_add le_rfl (ih h)).trans (superadd hh (hy i)
        (posDef_sum h (fun j _ => hy j)))
  change ∑ i, w i * F H (X i) ≤ F H (∑ i, Y i)
  simpa only [he] using aux Finset.univ Finset.univ_nonempty

private lemma pair_avg (w : J → ℝ) (X : J → Mat A) (H : Mat A) :
    (average w X * H).trace.re = ∑ i, w i * (X i * H).trace.re := by
  simp only [average, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]

private lemma tr_avg (w : J → ℝ) (X : J → Mat A) :
    (average w X).trace.re = ∑ i, w i * (X i).trace.re := by
  simpa using pair_avg w X 1

private lemma point [Nonempty A] {X Y H : Mat A} (hx : X.PosDef) (hy : Y.PosDef)
    (hh : IsSelfAdjoint H) :
    0 ≤ (relativeEntropy X Y).toReal - (X * H).trace.re - X.trace.re + F H Y ∧
    ((relativeEntropy X Y).toReal - (X * H).trace.re - X.trace.re + F H Y = 0 ↔
      H = CFC.log X - CFC.log Y) := by
  let Z := exp (H + CFC.log Y)
  have hz : Z.PosDef := exp_pd (hh.add (logHerm Y))
  have lz : CFC.log Z = H + CFC.log Y := CFC.log_exp _ (hh.add (logHerm Y))
  have e : (relativeEntropy X Z).toReal = (relativeEntropy X Y).toReal - (X * H).trace.re := by
    rw [finiteD hx hz, finiteD hx hy, lz, add_comm H, ← sub_sub, Matrix.mul_sub X _ H,
      trace_sub, Complex.sub_re]
  have k := klein X Z hx hz
  rw [trace_sub, Complex.sub_re, e] at k
  have he : X = Z ↔ H = CFC.log X - CFC.log Y := by
    rw [eq_sub_iff_add_eq]
    constructor
    · intro eq; exact lz.symm.trans (congrArg CFC.log eq.symm)
    · intro eq; exact (CFC.exp_log X hx.isStrictlyPositive).symm.trans (congrArg exp eq.symm)
  change 0 ≤ _ + Z.trace.re ∧ (_ + Z.trace.re = 0 ↔ _)
  rw [← he, ← k.2]
  exact ⟨by linarith [k.1], by constructor <;> intro h <;> linarith⟩

end Mixing
open Mixing

theorem solution {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    [Nonempty A] [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (_hs : ∑ j, w j = 1)
    (rho gamma : J → Mat A) (hr : ∀ j, (rho j).PosDef) (hg : ∀ j, (gamma j).PosDef) :
    (relativeEntropy (average w rho) (average w gamma)).toReal ≤ ∑ j, w j * (relativeEntropy (rho j) (gamma j)).toReal ∧
      ((relativeEntropy (average w rho) (average w gamma)).toReal =
        ∑ j, w j * (relativeEntropy (rho j) (gamma j)).toReal ↔
        ∀ j, logMatrix (average w rho) - logMatrix (average w gamma) =
          logMatrix (rho j) - logMatrix (gamma j)) := by
  let R := average w rho
  let S := average w gamma
  let H := CFC.log R - CFC.log S
  have pr : R.PosDef := avg_pd hw hr
  have ps : S.PosDef := avg_pd hw hg
  have hh : IsSelfAdjoint H := (logHerm R).sub (logHerm S)
  have ub : ∑ j, w j * F H (gamma j) ≤ R.trace.re := by
    have e : F H S = R.trace.re := by
      unfold F H
      rw [sub_add_cancel, CFC.exp_log R pr.isStrictlyPositive]
    exact (avg_bound hw hg (H := H) hh).trans_eq e
  have er : (relativeEntropy R S).toReal = ∑ j, w j * (rho j * H).trace.re :=
    (finiteD pr ps).trans (pair_avg w rho H)
  let d := fun j => (relativeEntropy (rho j) (gamma j)).toReal -
    (rho j * H).trace.re - (rho j).trace.re + F H (gamma j)
  have nn (j) : 0 ≤ w j * d j := mul_nonneg (hw j).le (point (hr j) (hg j) hh).1
  have lb := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn j)
  have e : ∑ j, w j * d j =
      ∑ j, w j * (relativeEntropy (rho j) (gamma j)).toReal - (relativeEntropy R S).toReal -
      R.trace.re + ∑ j, w j * F H (gamma j) := by
    rw [er, show R.trace.re = _ from tr_avg w rho]
    simp only [d, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (relativeEntropy R S).toReal ≤ _ ∧
    ((relativeEntropy R S).toReal = _ ↔ ∀ j, H = CFC.log (rho j) - CFC.log (gamma j))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro pe j
    have z : ∑ j, w j * d j = 0 := by linarith
    have ze := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z j (Finset.mem_univ j)
    exact (point (hr j) (hg j) hh).2.mp ((mul_eq_zero.mp ze).resolve_left (hw j).ne')
  · intro he
    rw [er]
    exact Finset.sum_congr rfl fun j _ => by rw [he j, finiteD (hr j) (hg j)]
end
