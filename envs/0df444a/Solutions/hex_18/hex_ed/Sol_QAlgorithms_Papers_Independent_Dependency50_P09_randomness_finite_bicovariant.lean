-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.randomness_finite_bicovariant
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:38:05.180717+00:00
-- url     : https://prove2.me/submissions/800d395f-5ed0-45f7-86cf-bcbcc0cc69a1

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone
import Theorems.hex_84.hex_78.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_beta_convex
import Theorems.hex_b4.hex_35.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_cBeta_localUnitary

/-! The matrix divergence and one-port teleportation lemmas below are adapted from
`feedback_finite_covariant` (Prove2Me 2536b2e8-b142-4b86-a386-9fe4aed21c0a).
The Choi witness and uniform-message test argument is adapted from the work on
`randomness_finite_regularized` (Prove2Me e55fbc7e-9868-4ec7-bc18-925abe45e7d1).
The proof uses the two-port teleportation simulation to obtain a single-use bound. -/

noncomputable section

/-! ## Data processing for the matrix sandwiched divergence -/

section SandwichedDPILemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace BicovariantTools

abbrev Mat (I : Type) := Matrix I I ℂ
def tr {I : Type} [Fintype I] (X : Mat I) : ℝ := X.trace.re
abbrev Dominates {I : Type} [Fintype I] [DecidableEq I] (Y X : Mat I) := SupportIncluded X Y
private abbrev spectralPower {I : Type} [Fintype I] [DecidableEq I] := @supportPower I _ _
def sandwich {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (X Y : Mat I) : Mat I :=
  spectralPower Y ((1 - a) / (2 * a)) * X * spectralPower Y ((1 - a) / (2 * a))
def rawTrace {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (X Y : Mat I) : ℝ :=
  tr (spectralPower (sandwich a X Y) a)

theorem channel_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) (X : Mat I) : (E X).trace = X.trace := by
  obtain ⟨m, K, hK, happly⟩ := hE
  change ∑ j, (K j)ᴴ * K j = 1 at hK
  rw [happly, krausApply]
  simp only [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]

theorem channel_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) {X : Mat I} (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  obtain ⟨m, K, _, happly⟩ := hE
  rw [happly, krausApply]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same (K k)

private theorem spectralPower_eq_rpow {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) : spectralPower X t = CFC.rpow X t := by
  unfold spectralPower supportPower
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.nonneg]
  apply cfc_congr
  intro x _
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow ht]
  · simp [hx]

theorem spectralPower_psd {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) (t : ℝ) : (spectralPower X t).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hX.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (hX.eigenvalues_nonneg i) _

-- A nonzero spectral power vanishes on exactly the same eigenspaces as the input.
private theorem spectralPower_mulVec_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) (v : I → ℂ) :
    spectralPower X t *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  let U := hX.1.eigenvectorUnitary
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  have hspec : X = (U : Mat I) * diagonal (Complex.ofReal ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ :=
    hX.1.spectral_theorem
  have hp : spectralPower X t =
      (U : Mat I) * diagonal (Complex.ofReal ∘ f ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ := by
    unfold spectralPower supportPower
    rw [hX.1.cfc_eq]
    rfl
  have hU := Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U))
  rw [hp, congrArg (fun M : Mat I => M *ᵥ v) hspec]
  simp only [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_zero (U : Mat I)]
  simp only [hU.eq_iff, Matrix.mulVec_diagonal,
    funext_iff, Pi.zero_apply, mul_eq_zero, Function.comp_apply, Complex.ofReal_eq_zero]
  apply forall_congr'
  intro i
  by_cases he : hX.1.eigenvalues i = 0
  · simp [f, he]
  · simp [f, he, Real.rpow_eq_zero (hX.eigenvalues_nonneg i) ht]

private theorem mul_eq_zero_iff_mulVec {I : Type} [Fintype I] (X Y : Mat I) :
    X * Y = 0 ↔ ∀ v : I → ℂ, X *ᵥ (Y *ᵥ v) = 0 := by
  simp only [Matrix.ext_iff_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]

private theorem hermitian_mul_eq_zero_comm {I : Type} [Fintype I] {X Y : Mat I}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : X * Y = 0 ↔ Y * X = 0 := by
  constructor <;> intro h <;>
    simpa [Matrix.conjTranspose_mul, hX.eq, hY.eq] using congrArg Matrix.conjTranspose h

private theorem sandwich_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : sandwich a X Y = 0 ↔ X * Y = 0 := by
  let t := (1 - a) / (2 * a)
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) (by positivity)
  let S := spectralPower Y t
  have hS : S.IsHermitian := (spectralPower_psd hY t).1
  change S * X * S = 0 ↔ X * Y = 0
  have hinner : S * X * S = 0 ↔ X * S = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
    rw [mul_eq_zero_iff_mulVec]
    intro v
    apply (hX.dotProduct_mulVec_zero_iff (S *ᵥ v)).mp
    rw [Matrix.star_mulVec, hS.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec, dotProduct_zero]
  rw [hinner, hermitian_mul_eq_zero_comm hX.1 hS, hermitian_mul_eq_zero_comm hX.1 hY.1]
  simp only [mul_eq_zero_iff_mulVec, S, spectralPower_mulVec_eq_zero_iff hY ht]

theorem sandwich_psd {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (sandwich a X Y).PosSemidef := by
  let S := spectralPower Y ((1 - a) / (2 * a))
  have hS : S.IsHermitian := (spectralPower_psd hY _).1
  simpa only [sandwich, S, hS.eq] using hX.mul_mul_conjTranspose_same S

private theorem tr_psd_nonneg {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : 0 ≤ tr X :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

private theorem tr_psd_eq_zero_iff {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : tr X = 0 ↔ X = 0 := by
  rw [← hX.trace_eq_zero_iff]
  constructor
  · intro h
    apply Complex.ext h
    simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  · intro h
    simp [tr, h]

theorem rawTrace_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ rawTrace a X Y :=
  tr_psd_nonneg (spectralPower_psd (sandwich_psd hX hY) _)

theorem rawTrace_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : rawTrace a X Y = 0 ↔ X * Y = 0 := by
  have hS := sandwich_psd (a := a) hX hY
  rw [rawTrace, tr_psd_eq_zero_iff (spectralPower_psd hS a), ← sandwich_eq_zero_iff ha h1 hX hY]
  simp only [Matrix.ext_iff_mulVec (B := 0), Matrix.zero_mulVec,
    spectralPower_mulVec_eq_zero_iff hS ha.ne']

theorem mul_ne_zero_of_dominates {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) (h0 : X ≠ 0)
    (hD : Dominates Y X) : X * Y ≠ 0 := by
  intro h
  have hYX := (hermitian_mul_eq_zero_comm hX.1 hY.1).mp h
  apply h0
  have hXX : X * X = 0 := by
    rw [mul_eq_zero_iff_mulVec]
    intro v
    exact hD ((mul_eq_zero_iff_mulVec Y X).mp hYX v)
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa only [hX.1.eq] using hXX)

private def asOperator (I : Type) [Fintype I] [DecidableEq I] :
    Mat I ≃⋆ₐ[ℂ] QuantumState.L (EuclideanSpace ℂ I) :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ)).symm

private theorem asOperator_eq {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    asOperator I X = Matrix.toLpLin 2 2 X := rfl

private theorem operator_trace {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    QuantumState.Tr (asOperator I X) = X.trace := by
  rw [asOperator_eq, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]

private theorem operator_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) : 0 ≤ asOperator I X :=
  map_nonneg (asOperator I) hX.nonneg

private theorem operator_power {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) :
    asOperator I (spectralPower X t) = CFC.rpow (asOperator I X) t := by
  rw [spectralPower_eq_rpow hX ht, CFC.rpow_eq_pow, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real hX.nonneg, CFC.rpow_eq_cfc_real (operator_nonneg hX)]
  exact StarAlgHomClass.map_cfc (asOperator I) _ X (X.finite_real_spectrum.continuousOn _)
    (asOperator I).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    hX.1 (IsSelfAdjoint.map (show IsSelfAdjoint X from hX.1) (asOperator I))

private theorem operator_rawTrace {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re =
      rawTrace a X Y := by
  have heq : asOperator I (sandwich a X Y) =
      CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) * asOperator I X *
        CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) := by
    have ht : (1 - a) / (2 * a) ≠ 0 := by
      apply div_ne_zero <;> linarith
    simp only [sandwich, map_mul, operator_power hY ht]
  unfold SandwichedRenyiRelativeEntropy.sandwichedQuasi rawTrace tr
  rw [← heq, ← operator_power (sandwich_psd hX hY) (by linarith : a ≠ 0), operator_trace]

private theorem operator_support {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : Mat I) :
    SandwichedRenyiRelativeEntropy.SupportLE (asOperator I X) (asOperator I Y) ↔ Dominates Y X := by
  have hz (M : Mat I) (v : EuclideanSpace ℂ I) : asOperator I M v = 0 ↔
      M *ᵥ WithLp.ofLp v = 0 := by
    change WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) = WithLp.toLp 2 0 ↔ _
    exact (WithLp.equiv 2 (I → ℂ)).symm.injective.eq_iff
  change (∀ ⦃v⦄, v ∈ LinearMap.ker (asOperator I Y) → v ∈ LinearMap.ker (asOperator I X)) ↔
    (∀ ⦃w⦄, w ∈ LinearMap.ker Y.mulVecLin → w ∈ LinearMap.ker X.mulVecLin)
  simp only [LinearMap.mem_ker, hz, Matrix.mulVecLin_apply]
  constructor
  · intro h w hw
    exact h (v := WithLp.toLp 2 w) hw
  · intro h v hv
    exact h hv

private theorem channel_as_operator {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E) :
    ∃ Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J),
      ∀ X, Φ.toFun (asOperator I X) = asOperator J (E X) := by
  obtain ⟨m, K, hK, happly⟩ := hE
  let V (k : Fin m) := Matrix.toLpLin 2 2 (K k)
  let F : QuantumChannel.T (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    ∑ k, QuantumChannel.krausTerm (V k)
  have hF (X : Mat I) : F (asOperator I X) = asOperator J (E X) := by
    simp only [F, happly, krausApply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    let bI := EuclideanSpace.basisFun I ℂ
    let bJ := EuclideanSpace.basisFun J ℂ
    change (K k).toLin bI.toBasis bJ.toBasis ∘ₗ X.toLin bI.toBasis bI.toBasis ∘ₗ
        ((K k).toLin bI.toBasis bJ.toBasis).adjoint =
      (K k * X * (K k)ᴴ).toLin bJ.toBasis bJ.toBasis
    rw [← Matrix.toLin_conjTranspose bI bJ, Matrix.toLin_mul bJ.toBasis bI.toBasis bJ.toBasis,
      Matrix.toLin_mul bI.toBasis bI.toBasis bJ.toBasis, LinearMap.comp_assoc]
  have hCP : QuantumChannel.IsCompletelyPositive F :=
    QuantumChannel.isCompletelyPositive_sum_krausTerm V
  let Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    { toLinearMap := F
      map_cstarMatrix_nonneg' := (QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg F).mp hCP
      trace_map := by
        intro X
        obtain ⟨M, rfl⟩ := (asOperator I).surjective X
        change QuantumState.Tr (asOperator I M) = QuantumState.Tr (F (asOperator I M))
        rw [hF, operator_trace, operator_trace, channel_trace ⟨m, K, hK, happly⟩] }
  exact ⟨Φ, hF⟩

-- The finite values differ by a change of logarithm base. The infinite values agree
-- by the kernel criterion for either branch of the divergence.

private theorem sandwiched_operator_eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a X Y = ((1 / Real.log 2 : ℝ) : EReal) *
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN a (asOperator I X) (asOperator I Y) := by
  have htr : tr X = 1 := by simp [tr, hX.2]
  have hlog : 0 < 1 / Real.log 2 := by positivity
  have hn : X ≠ 0 := by
    intro h
    simp [h, tr] at htr
  by_cases hD : SupportIncluded X Y
  · have hraw : rawTrace a X Y ≠ 0 :=
      (rawTrace_eq_zero_iff (by linarith) ha.ne' hX.1 hY).not.mpr
        (mul_ne_zero_of_dominates hX.1 hY hn hD)
    have hpos := lt_of_le_of_ne (rawTrace_nonneg (a := a) hX.1 hY) (Ne.symm hraw)
    have hguard' : ¬ ((1 < a ∧ ¬ SandwichedRenyiRelativeEntropy.SupportLE
        (asOperator I X) (asOperator I Y)) ∨
        (a < 1 ∧ asOperator I X ≠ 0 ∧
          (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re = 0)) := by
      simp [(operator_support X Y).mpr hD, ha.not_gt]
    unfold sandwichedD
    rw [if_neg (by simp [hD]), SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN,
      if_neg hguard', SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv, operator_rawTrace ha hX.1 hY,
      operator_trace, hX.2, Complex.one_re, div_one]
    change ((1 / (a - 1) : ℝ) : EReal) * logExt (rawTrace a X Y) = _
    rw [logExt, if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast hpos.not_ge), EReal.toReal_coe,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    simp only [Real.logb]
    ring
  · rw [sandwichedD, if_pos ⟨ha, hD⟩, SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN,
      if_pos (Or.inl ⟨ha, fun h => hD ((operator_support X Y).mp h)⟩), EReal.coe_mul_top_of_pos hlog]

theorem sandwiched_channel_mono {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E)
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a (E X) (E Y) ≤ sandwichedD a X Y := by
  have hEX : IsDensityMatrix (E X) := ⟨channel_psd hE hX.1, (channel_trace hE X).trans hX.2⟩
  have hEY := channel_psd hE hY
  have hn {K : Type} [Fintype K] {M : Mat K} (hM : IsDensityMatrix M) : Nonempty K := by
    by_contra h
    let : IsEmpty K := not_nonempty_iff.mp h
    simpa [Matrix.trace_eq_zero_of_isEmpty] using hM.2
  let : Nonempty I := hn hX
  let : Nonempty J := hn hEX
  obtain ⟨Φ, hΦ⟩ := channel_as_operator hE
  have h := SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone Φ
    (by linarith : (1/2 : ℝ) ≤ a) ha.ne' (operator_nonneg hX.1) (operator_nonneg hY)
  rw [hΦ, hΦ] at h
  rw [sandwiched_operator_eq ha hEX hEY, sandwiched_operator_eq ha hX hY]
  exact mul_le_mul_of_nonneg_left h (by norm_cast; positivity)

end BicovariantTools

end SandwichedDPILemmas

/-! ## Tensor additivity of finite sandwiched divergence -/

section SandwichedTensorLemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace BicovariantTools

lemma cfc_real_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  let A := diagonal (fun i => (d i : ℂ))
  have hA : IsSelfAdjoint A := by
    change (diagonal fun i => (d i : ℂ)).IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hspec : spectrum ℝ A = Set.range d := by
    ext x
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
    simp [Complex.ofReal_inj]
  let p := Lagrange.interpolate (Finset.univ.image d) id f
  have hp (i : I) : p.eval (d i) = f (d i) :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (by simp)
  have h₁ : cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    apply cfc_congr
    rw [hspec]
    rintro _ ⟨i, rfl⟩
    exact (hp i).symm
  change cfc f A = _
  rw [h₁]
  change Polynomial.aeval (Matrix.diagonalAlgHom ℝ (fun i => (d i : ℂ))) p = _
  rw [Polynomial.aeval_algHom_apply]
  apply congrArg Matrix.diagonal
  funext i
  change Pi.evalAlgHom ℝ (fun _ : I => ℂ) i (Polynomial.aeval (fun i => (d i : ℂ)) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = _
  have hcast := (Polynomial.ofReal_eval (K := ℂ) p (d i)).symm
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = ((p.eval (d i) : ℝ) : ℂ) at hcast
  rw [hcast, hp]

lemma cfc_unitary {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Mat I) * A * (U : Mat I)ᴴ) = (U : Mat I) * cfc f A * (U : Mat I)ᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ (Mat I) U
  have hφ : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  exact (StarAlgHomClass.map_cfc φ f A hf hφ hA.isSelfAdjoint (hA.isSelfAdjoint.map φ)).symm

private lemma supportPower_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Mat I} {B : Mat J} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) : supportPower (A ⊗ₖ B) t = supportPower A t ⊗ₖ supportPower B t := by
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  let x := hA.1.eigenvalues
  let y := hB.1.eigenvalues
  let U := hA.1.eigenvectorUnitary
  let V := hB.1.eigenvectorUnitary
  let W : Matrix.unitaryGroup (I × J) ℂ := ⟨(U : Mat I) ⊗ₖ (V : Mat J),
    Matrix.kronecker_mem_unitary U.property V.property⟩
  let z : I × J → ℝ := fun ij => x ij.1 * y ij.2
  have hD : (diagonal (fun ij => (z ij : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hDiag (a : I → ℝ) (b : J → ℝ) :
      (diagonal fun i => (a i : ℂ)) ⊗ₖ (diagonal fun j => (b j : ℂ)) =
      diagonal (fun ij : I × J => ((a ij.1 * b ij.2 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_kronecker_diagonal]
  have hP : A ⊗ₖ B = (W : Mat (I × J)) * diagonal (fun ij => (z ij : ℂ)) * (W : Mat (I × J))ᴴ := by
    rw [hA.1.spectral_theorem, hB.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W, conjTranspose_kronecker,
      mul_kronecker_mul]
    change ((U : Mat I) ⊗ₖ (V : Mat J)) *
        ((diagonal fun i => (x i : ℂ)) ⊗ₖ (diagonal fun j => (y j : ℂ))) *
        ((U : Mat I)ᴴ ⊗ₖ (V : Mat J)ᴴ) = _
    rw [hDiag x y]
  change cfc f (A ⊗ₖ B) = cfc f A ⊗ₖ cfc f B
  rw [hP, cfc_unitary W _ hD, cfc_real_diagonal, hA.1.cfc_eq, hB.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W,
    conjTranspose_kronecker, mul_kronecker_mul]
  congr 2
  change (diagonal fun i => (f (z i) : ℂ)) =
    (diagonal fun i => (f (x i) : ℂ)) ⊗ₖ (diagonal fun j => (f (y j) : ℂ))
  rw [hDiag]
  congr 1
  funext ij
  change (f (x ij.1 * y ij.2) : ℂ) = (f (x ij.1) * f (y ij.2) : ℝ)
  rcases eq_or_ne (x ij.1) 0 with hx | hx
  · simp [f, hx]
  rcases eq_or_ne (y ij.2) 0 with hy | hy
  · simp [f, hy]
  simp only [f, hx, hy, mul_ne_zero hx hy, if_false, Complex.ofReal_inj]
  exact Real.mul_rpow (hA.eigenvalues_nonneg _) (hB.eigenvalues_nonneg _)

private lemma support_factor {I : Type} [Fintype I] [DecidableEq I] {X Y : Mat I}
    (hY : Y.PosSemidef) (h : SupportIncluded X Y) : ∃ L : Mat I, X = L * Y := by
  let A := supportPower Y (-1)
  have hYAYA : Y * (1 - A * Y) = 0 := by
    unfold A supportPower
    have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ Y) := by
      intro f
      rw [hY.1.spectrum_real_eq_range_eigenvalues]
      exact (Set.finite_range _).continuousOn _
    have hid : cfc (fun x : ℝ => x) Y = Y := cfc_id' ℝ Y hY.1.isSelfAdjoint
    nth_rw 1 3 [← hid]
    rw [← cfc_mul _ _ Y (hc _) (hc _), ← cfc_const_one ℝ Y,
      ← cfc_sub _ _ Y (hc _) (hc _), ← cfc_mul _ _ Y (hc _) (hc _), ← cfc_const_zero ℝ Y]
    apply cfc_congr
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, Real.rpow_neg_one]
  have hzero : X * (1 - A * Y) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, Matrix.zero_mulVec]
    apply h
    change Y *ᵥ ((1 - A * Y) *ᵥ Pi.single i 1) = 0
    rw [mulVec_mulVec, hYAYA, Matrix.zero_mulVec]
  refine ⟨X * A, ?_⟩
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  simpa [Matrix.mul_assoc] using hzero

lemma support_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X Y : Mat I} {U V : Mat J}
    (hY : Y.PosSemidef) (hV : V.PosSemidef) (hXY : SupportIncluded X Y)
    (hUV : SupportIncluded U V) : SupportIncluded (X ⊗ₖ U) (Y ⊗ₖ V) := by
  obtain ⟨L, rfl⟩ := support_factor hY hXY
  obtain ⟨K, rfl⟩ := support_factor hV hUV
  rw [Matrix.mul_kronecker_mul, SupportIncluded, Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

private lemma rawTrace_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X Y : Mat I} {U V : Mat J}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hU : U.PosSemidef) (hV : V.PosSemidef) (a : ℝ) :
    rawTrace a (X ⊗ₖ U) (Y ⊗ₖ V) = rawTrace a X Y * rawTrace a U V := by
  have hS : sandwich a (X ⊗ₖ U) (Y ⊗ₖ V) = sandwich a X Y ⊗ₖ sandwich a U V := by
    simp only [sandwich, supportPower_kronecker hY hV, mul_kronecker_mul]
  change (supportPower (sandwich a (X ⊗ₖ U) (Y ⊗ₖ V)) a).trace.re =
    (supportPower (sandwich a X Y) a).trace.re * (supportPower (sandwich a U V) a).trace.re
  rw [hS, supportPower_kronecker (sandwich_psd hX hY) (sandwich_psd hU hV), Matrix.trace_kronecker,
    Complex.mul_re, (Complex.nonneg_iff.mp (spectralPower_psd (sandwich_psd (a := a) hX hY) a).trace_nonneg).2.symm]
  ring

lemma sandwichedD_of_support {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef)
    (hs : SupportIncluded X Y) :
    0 < rawTrace a X Y ∧ sandwichedD a X Y = ((Real.logb 2 (rawTrace a X Y) / (a - 1) : ℝ) : EReal) := by
  have hn : X ≠ 0 := by
    intro h
    simpa [h] using hX.2
  have hne : rawTrace a X Y ≠ 0 := (rawTrace_eq_zero_iff (by linarith : 0 < a) ha.ne' hX.1 hY).not.mpr
    (mul_ne_zero_of_dominates hX.1 hY hn hs)
  have hp := lt_of_le_of_ne (rawTrace_nonneg (a := a) hX.1 hY) hne.symm
  refine ⟨hp, ?_⟩
  unfold sandwichedD
  rw [if_neg (by simp [hs])]
  change ((1 / (a - 1) : ℝ) : EReal) * logExt (rawTrace a X Y) = _
  rw [logExt, if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast hp.not_ge), EReal.toReal_coe,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff, one_div, div_eq_mul_inv, mul_comm]

lemma sandwichedD_kronecker_of_support {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {a : ℝ} (ha : 1 < a) {X Y : Mat I} {U V : Mat J}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hU : IsDensityMatrix U) (hV : V.PosSemidef)
    (hs : SupportIncluded X Y) (ht : SupportIncluded U V) :
    sandwichedD a (X ⊗ₖ U) (Y ⊗ₖ V) = sandwichedD a X Y + sandwichedD a U V := by
  have hT : IsDensityMatrix (X ⊗ₖ U) := ⟨hX.1.kronecker hU.1, by simp [Matrix.trace_kronecker, hX.2, hU.2]⟩
  obtain ⟨hp, he⟩ := sandwichedD_of_support ha hX hY hs
  obtain ⟨hq, hf⟩ := sandwichedD_of_support ha hU hV ht
  rw [(sandwichedD_of_support ha hT (hY.kronecker hV) (support_kronecker hY hV hs ht)).2,
    he, hf, rawTrace_kronecker hX.1 hY hU.1 hV, Real.logb_mul hp.ne' hq.ne', ← EReal.coe_add, add_div]

end BicovariantTools

end SandwichedTensorLemmas

/-! ## The binary testing bound -/

section BinaryBoundLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

def diagonalState (p q : ℝ) : Mat (Fin 2) := diagonal (fun i => (if i = 0 then p else q : ℝ))

private lemma diagonalState_density {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (diagonalState p (1-p)) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i => ?_), ?_⟩
  · change (0 : ℂ) ≤ ((if i = 0 then p else 1-p : ℝ) : ℂ)
    split_ifs
    · exact_mod_cast hp
    · exact_mod_cast sub_nonneg.mpr hp1
  · simp [diagonalState, Matrix.trace, Fin.sum_univ_two]

private lemma diagonalState_psd {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (diagonalState q r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((if i = 0 then q else r : ℝ) : ℂ)
  split_ifs <;> assumption_mod_cast

private lemma power_diagonal (d : Fin 2 → ℝ) (t : ℝ) :
    supportPower (diagonal (fun i => (d i : ℂ))) t =
      diagonal (fun i => ((if d i = 0 then 0 else d i ^ t : ℝ) : ℂ)) := by
  exact cfc_real_diagonal d _

lemma binary_sandwiched_bound {a p q r : ℝ} (ha : 1 < a) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hr : 0 ≤ r) {M : ℕ} (hqM : q ≤ (M : ℝ)⁻¹) :
    ((Real.logb 2 M + a / (a-1) * Real.logb 2 p : ℝ) : EReal) ≤
      sandwichedD a (diagonalState p (1-p)) (diagonalState q r) := by
  let X := diagonalState p (1-p)
  let Y := diagonalState q r
  change _ ≤ sandwichedD a X Y
  by_cases hs : SupportIncluded X Y
  · have hq' : 0 < q := by
      refine lt_of_le_of_ne hq ?_
      intro heq
      have hY : Pi.single (0 : Fin 2) (1 : ℂ) ∈ LinearMap.ker Y.mulVecLin := by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Y, diagonalState]
        ext k
        fin_cases k <;> simp [heq.symm]
      have hX := hs hY
      have h0 := congrFun (LinearMap.mem_ker.mp hX) 0
      have hzero : p = 0 := by
        exact_mod_cast (by simpa [X, diagonalState, Matrix.mulVec_diagonal] using h0 : (p : ℂ) = 0)
      exact hp.ne' hzero
    obtain ⟨hT, hS⟩ := sandwichedD_of_support ha (diagonalState_density hp.le hp1) (diagonalState_psd hq hr) hs
    have hexp : ((1-a) / (2*a)) * 2 * a = 1-a := by field_simp
    have hpow : (q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a))) ^ a = q ^ (1-a) * p ^ a := by
      rw [show q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a)) =
        (q ^ ((1-a)/(2*a))) ^ (2 : ℝ) * p by rw [Real.rpow_two, pow_two]; ring,
        Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul hq, ← Real.rpow_mul hq, hexp]
    have htest : q ^ (1-a) * p ^ a ≤ rawTrace a X Y := by
      let f := fun z : ℝ => if z = 0 then 0 else z ^ ((1-a)/(2*a))
      let d := fun i : Fin 2 => f (if i = 0 then q else r) *
        (if i = 0 then p else 1-p) * f (if i = 0 then q else r)
      have hD : sandwich a X Y = diagonal (fun i => (d i : ℂ)) := by
        unfold sandwich
        change supportPower Y ((1-a)/(2*a)) * X * supportPower Y ((1-a)/(2*a)) = _
        simp [X, Y, diagonalState, power_diagonal, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, f, d]
      change q ^ (1-a) * p ^ a ≤ (supportPower (sandwich a X Y) a).trace.re
      rw [hD, power_diagonal]
      simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
      have d0 : d 0 = q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a)) := by simp [d, f, hq'.ne']
      have hd0 : 0 < d 0 := by rw [d0]; positivity
      rw [Fin.sum_univ_two, if_neg hd0.ne', d0, hpow]
      apply le_add_of_nonneg_right
      split_ifs
      · rfl
      · apply Real.rpow_nonneg
        simp only [d, f]
        positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < q ^ (1-a) * p ^ a) htest
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hq',
      Real.logb_rpow_eq_mul_logb_of_pos hp] at hlog
    have hm := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq' hqM
    rw [Real.logb_inv] at hm
    rw [hS, EReal.coe_le_coe_iff]
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    have hh : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hh]
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ a-1 by linarith)]
  · simp [sandwichedD, ha, hs]

end BicovariantTools

end BinaryBoundLemmas

/-! ## Positive and partially transposed orders -/

section BetaWitnessLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B : Type} [Fintype A] [Fintype B]

lemma trace_pair_nonneg {T X : Mat A} (hT : T.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (T * X).trace.re := by
  let R := CFC.sqrt X
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hRR : R * R = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hH : (R * T * R).PosSemidef := by
    simpa [hR.1.eq] using hT.mul_mul_conjTranspose_same R
  rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (T * R) R, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp hH.trace_nonneg).1

end BicovariantTools

end BetaWitnessLemmas

/-! ## Implementation of the binary test -/

section MeasurementLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I : Type} [Fintype I]

private def measureKraus (T : Mat I) (i : Fin 2 × I) : Matrix (Fin 2) I ℂ :=
  fun b j => if b = i.1 then (CFC.sqrt (if b = 0 then T else 1 - T)) i.2 j else 0

private lemma sum_measureKraus (T : Mat I) (hT : IsEffect T) :
    ∑ i, (measureKraus T i)ᴴ * measureKraus T i = 1 := by
  have hp (b : Fin 2) : (if b = 0 then T else 1 - T).PosSemidef := by
    split_ifs
    · exact hT.1
    · exact hT.2
  have hroot (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hsq (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ *
        CFC.sqrt (if b = 0 then T else 1 - T) = (if b = 0 then T else 1 - T) := by
    rw [(hroot b).eq, CFC.sqrt_mul_sqrt_self _ (hp b).nonneg]
  have hsum (b : Fin 2) : ∑ j, (measureKraus T (b,j))ᴴ * measureKraus T (b,j) =
      (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ * CFC.sqrt (if b = 0 then T else 1 - T) := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ h
      simp [h]
    · simp
  rw [Fintype.sum_prod_type]
  simp [hsum, hsq, Fin.sum_univ_two]

lemma measureKraus_channel (T : Mat I) (hT : IsEffect T) : IsChannel (krausApply (measureKraus T)) := by
  let e := Fintype.equivFin (Fin 2 × I)
  refine ⟨_, fun i => measureKraus T (e.symm i), ?_, ?_⟩
  · exact (e.symm.sum_comp (fun i => (measureKraus T i)ᴴ * measureKraus T i)).trans (sum_measureKraus T hT)
  · intro X
    exact (e.symm.sum_comp (fun i => measureKraus T i * X * (measureKraus T i)ᴴ)).symm

lemma measureKraus_value (T : Mat I) (hT : IsEffect T) (X : Mat I) (hX : X.PosSemidef) :
    krausApply (measureKraus T) X =
      diagonal (fun b => ((effectProb (if b = 0 then T else 1 - T) X : ℝ) : ℂ)) := by
  have hpsd (b : Fin 2) : (if b = 0 then T else 1 - T).PosSemidef := by
    split_ifs
    · exact hT.1
    · exact hT.2
  have hsq (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ *
        CFC.sqrt (if b = 0 then T else 1 - T) = (if b = 0 then T else 1 - T) := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (if b = 0 then T else 1 - T))).1
    rw [hh.eq, CFC.sqrt_mul_sqrt_self _ (hpsd b).nonneg]
  have heval (b b' : Fin 2) (j : I) (c : Fin 2) :
      (measureKraus T (c,j) * X * (measureKraus T (c,j))ᴴ) b b' =
        if b = c ∧ b' = c then (CFC.sqrt (if c = 0 then T else 1 - T) * X *
          (CFC.sqrt (if c = 0 then T else 1 - T))ᴴ) j j else 0 := by
    by_cases hb : b = c <;> by_cases hb' : b' = c
    · subst b
      subst b'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb']
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb]
  ext b b'
  simp only [krausApply, Fintype.sum_prod_type, Matrix.sum_apply, heval, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : b = b'
  · subst b'
    simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.diagonal_apply_eq]
    change (CFC.sqrt (if b = 0 then T else 1 - T) * X * (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsq]
    let V := CFC.sqrt (if b = 0 then T else 1 - T)
    have hv : (V * X * Vᴴ).PosSemidef := hX.mul_mul_conjTranspose_same V
    have ht : (V * X * Vᴴ).trace = ((Vᴴ * V) * X).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hi : (((if b = 0 then T else 1 - T) * X).trace).im = 0 := by
      rw [← hsq, ← ht]
      exact (Complex.nonneg_iff.mp hv.trace_nonneg).2.symm
    apply Complex.ext
    · simp [effectProb]
    · rw [Complex.ofReal_im]
      exact hi
  · have hn (c : Fin 2) : ¬ (b = c ∧ b' = c) := fun h' => h (h'.1.trans h'.2.symm)
    simp [hn, Matrix.diagonal_apply_ne _ h]


lemma measured_lower_bound {X Y T : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef)
    (hT : IsEffect T) {a : ℝ} (ha : 1 < a) {M : ℕ}
    (hp : 0 < effectProb T X) (hqM : effectProb T Y ≤ (M : ℝ)⁻¹) :
    ((Real.logb 2 M + a / (a-1) * Real.logb 2 (effectProb T X) : ℝ) : EReal) ≤
      sandwichedD a X Y := by
  have hx : effectProb (1 - T) X = 1 - effectProb T X := by
    simp [effectProb, sub_mul, hX.2]
  have hT' := trace_pair_nonneg hT.2 hX.1
  change 0 ≤ effectProb (1 - T) X at hT'
  rw [hx] at hT'
  have hp1 : effectProb T X ≤ 1 := by linarith
  have h := sandwiched_channel_mono (measureKraus_channel T hT) ha hX hY
  rw [measureKraus_value T hT X hX.1, measureKraus_value T hT Y hY] at h
  have hg (Z : Mat I) : (diagonal (fun b : Fin 2 => (effectProb (if b = 0 then T else 1 - T) Z : ℂ))) =
      diagonalState (effectProb T Z) (effectProb (1 - T) Z) := by
    unfold diagonalState
    apply congrArg Matrix.diagonal
    funext b
    by_cases hb : b = 0 <;> simp [hb]
  rw [hg X, hg Y, hx] at h
  exact (binary_sandwiched_bound ha hp hp1 (trace_pair_nonneg hT.1 hY)
    (trace_pair_nonneg hT.2 hY) hqM).trans h

end BicovariantTools

end MeasurementLemmas

/-! ## Calculus for Kraus maps -/

section KrausToolsLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable Classical.decEq

section Kraus
variable {I J L H R K : Type} [Fintype I] [Fintype J] [Fintype L]
  [Fintype H] [Fintype R] [Fintype K]

lemma uniform_kraus_channel [DecidableEq I] (A : K → Matrix J I ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) : IsChannel (krausApply A) := by
  let e := (Fintype.equivFin K).symm
  exact ⟨_, fun k => A (e k), (e.sum_comp (fun k => (A k)ᴴ * A k)).trans hA,
    fun X => (e.sum_comp (fun k => A k * X * (A k)ᴴ)).symm⟩

lemma channel_cp {M : Superop I J} (hM : IsChannel M) : CP M := by
  obtain ⟨m, K, _, hK⟩ := hM
  exact ⟨m, K, hK⟩

lemma kraus_apply_add (A : K → Matrix J I ℂ) (X Y : Mat I) :
    krausApply A (X+Y) = krausApply A X + krausApply A Y := by
  simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma kraus_apply_sub (A : K → Matrix J I ℂ) (X Y : Mat I) :
    krausApply A (X-Y) = krausApply A X - krausApply A Y := by
  simp only [krausApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma kraus_apply_smul (A : K → Matrix J I ℂ) (c : ℂ) (X : Mat I) :
    krausApply A (c • X) = c • krausApply A X := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma kraus_apply_psd (A : K → Matrix J I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (krausApply A X).PosSemidef :=
  Matrix.posSemidef_sum _ (fun k _ => hX.mul_mul_conjTranspose_same (A k))

lemma map_support {M : Superop I J} (hM : CP M) {X Y : Mat I} (hX : X.PosSemidef)
    (hY : Y.PosSemidef)
    (h : QAlgorithms.Papers.Independent.Information100.P71.SupportIncluded X Y) :
    QAlgorithms.Papers.Independent.Information100.P71.SupportIncluded (M X) (M Y) := by
  obtain ⟨k, A, hA⟩ := hM
  rw [hA X, hA Y]
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  apply (kraus_apply_psd A hX).dotProduct_mulVec_zero_iff v |>.mp
  have hneg (Z : Mat I) (hZ : Z.PosSemidef) (i : Fin k) :
      0 ≤ star v ⬝ᵥ ((A i * Z * (A i)ᴴ) *ᵥ v) :=
    (hZ.mul_mul_conjTranspose_same (A i)).dotProduct_mulVec_nonneg v
  have hz : (∑ i, star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec]
    exact show _ = 0 from by rw [← krausApply, hv, dotProduct_zero]
  have hz' (i : Fin k) : star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v) = 0 := by
    exact le_antisymm (hz ▸ Finset.single_le_sum (f := fun i => star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v))
      (fun i _ => hneg Y hY i) (Finset.mem_univ i)) (hneg Y hY i)
  have hh (i : Fin k) : ((A i * X * (A i)ᴴ) *ᵥ v) = 0 := by
    have hzY : star ((A i)ᴴ *ᵥ v) ⬝ᵥ (Y *ᵥ ((A i)ᴴ *ᵥ v)) = 0 := by
      simpa only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc] using hz' i
    have hvY := (hY.dotProduct_mulVec_zero_iff _).mp hzY
    have hvX := h (LinearMap.mem_ker.mpr hvY)
    simp only [← Matrix.mulVec_mulVec, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvX ⊢
    rw [hvX, Matrix.mulVec_zero]
  simp only [krausApply, Matrix.sum_mulVec, hh, dotProduct_zero, Finset.sum_const_zero]

lemma kraus_composition (A : H → Matrix L J ℂ) (B : K → Matrix J I ℂ) (X : Mat I) :
    krausApply A (krausApply B X) = krausApply (fun i : H × K => A i.1 * B i.2) X := by
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma channel_composition [DecidableEq I] [DecidableEq J] {E : Superop I J} {F : Superop J L} (hE : IsChannel E) (hF : IsChannel F) :
    IsChannel (F ∘ E) := by
  obtain ⟨m, B, hB, hE⟩ := hE
  obtain ⟨n, A, hA, hF⟩ := hF
  simp only [IsKrausFamily] at hA hB
  have hK : ∑ i : Fin n × Fin m, (A i.1 * B i.2)ᴴ * (A i.1 * B i.2) = 1 := by
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, (B b)ᴴ * (∑ a, (A a)ᴴ * A a) * B b := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by simp [hA, hB]
  have heq : F ∘ E = krausApply (fun i : Fin n × Fin m => A i.1 * B i.2) := by
    funext X
    simp only [Function.comp_apply, hF, hE, kraus_composition]
  rw [heq]
  exact uniform_kraus_channel _ hK

set_option maxHeartbeats 1200000 in
lemma kraus_tensor_eval (A : K → Matrix J I ℂ) (B : H → Matrix L R ℂ) (X : Mat (I × R)) :
    tensorAction (krausApply A) (krausApply B) X =
      krausApply (fun i : K × H => (A i.1) ⊗ₖ (B i.2)) X := by
  let w := fun (p : J × L) (q : J × L) (i : I) (i' : I) (j : R) (j' : R) (a : K) (b : H) =>
    X (i,j) (i',j') * ((A a) p.1 i * star ((A a) q.1 i')) * ((B b) p.2 j * star ((B b) q.2 j'))
  have hs {P Q : Type} [Fintype P] (C : Matrix Q P ℂ) (i j : P) (p q : Q) :
      (C * Matrix.single i j (1 : ℂ) * Cᴴ) p q = C p i * star (C q j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne 1 i j p k hk, zero_mul]
    · simp
  ext p q
  calc
    _ = ∑ i, ∑ i', ∑ j, ∑ j', ∑ a, ∑ b, w p q i i' j j' a b := by
      simp only [tensorAction, krausApply, Matrix.sum_apply, hs, w]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      let FA := fun a : K => A a p.1 i * star (A a q.1 i')
      let FB := fun b : H => B b p.2 j * star (B b q.2 j')
      change X (i,j) (i',j') * (∑ a, FA a) * (∑ b, FB b) =
        ∑ a, ∑ b, X (i,j) (i',j') * FA a * FB b
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      symm
      let e : K × (H × (I × (R × (I × R)))) ≃ I × (I × (R × (R × (K × H)))) :=
        { toFun := fun ⟨a,b,i,j,i',j'⟩ => (i,i',j,j',a,b)
          invFun := fun ⟨i,i',j,j',a,b⟩ => (a,b,i,j,i',j')
          left_inv := by rintro ⟨a,b,i,j,i',j'⟩; rfl
          right_inv := by rintro ⟨i,i',j,j',a,b⟩; rfl }
      let f := fun z : K × (H × (I × (R × (I × R)))) =>
        let (a,b,i,j,i',j') := z
        ((A a) p.1 i * (B b) p.2 j) * X (i,j) (i',j') *
          star ((A a) q.1 i' * (B b) q.2 j')
      let g := fun z : I × (I × (R × (R × (K × H)))) =>
        let (i,i',j,j',a,b) := z
        w p q i i' j j' a b
      have h := Fintype.sum_equiv e f g (by rintro ⟨a,b,i,j,i',j'⟩; dsimp [f,g,e,w]; rw [map_mul]; ring)
      have hL : krausApply (fun i : K × H => (A i.1) ⊗ₖ (B i.2)) X p q = ∑ z, f z := by
        simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, f]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        let v (i j : I × R) := (A a p.1 i.1 * B b p.2 i.2) * X i j *
          star (A a q.1 j.1 * B b q.2 j.2)
        have hv : (∑ j, ∑ i, v i j) = ∑ i, ∑ j, v i j := Finset.sum_comm
        simpa only [Fintype.sum_prod_type, v] using hv
      rw [hL, h]
      simp only [Fintype.sum_prod_type, g]

lemma local_tensor_channel {E : Superop I J} {F : Superop R L} (hE : IsChannel E) (hF : IsChannel F) :
    IsChannel (tensorAction E F) := by
  obtain ⟨m, A, hA, hE⟩ := hE
  obtain ⟨n, B, hB, hF⟩ := hF
  rw [show E = krausApply A from funext hE, show F = krausApply B from funext hF]
  rw [show tensorAction (krausApply A) (krausApply B) = _ from funext (kraus_tensor_eval A B)]
  apply uniform_kraus_channel
  unfold IsKrausFamily at hA hB
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  calc
    _ = (∑ a, (A a)ᴴ * A a) ⊗ₖ (∑ b, (B b)ᴴ * B b) := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [hA, hB, Matrix.one_kronecker_one]

end Kraus

end BicovariantTools

end KrausToolsLemmas

/-! ## Ancillary registers and changes of wire order -/

section RegistersLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

section Wires
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private def permutationMatrix (e : J ≃ I) : Matrix J I ℂ := fun j i => if i = e j then 1 else 0

lemma reindex_channel [DecidableEq I] (e : J ≃ I) : IsChannel (fun X : Mat I => X.submatrix e e) := by
  let P := permutationMatrix e
  have h (X : Mat I) : P * X = X.submatrix e id := by
    ext j i
    simp [P, permutationMatrix, Matrix.mul_apply, ite_mul]
  have ht (X : Mat I) : P * X * Pᴴ = X.submatrix e e := by
    rw [h]
    ext j j'
    simp [P, permutationMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite]
  have hk : Pᴴ * P = 1 := by
    ext i i'
    have hf (x : J) : (Pᴴ i x) * (P x i') =
        (fun y : I => if i = y ∧ i' = y then (1 : ℂ) else 0) (e x) := by
      by_cases h : i = e x <;> by_cases h' : i' = e x <;> simp [P, permutationMatrix, h, h']
    rw [Matrix.mul_apply]
    trans ∑ j : I, if i = j ∧ i' = j then (1 : ℂ) else 0
    · exact (Finset.sum_congr rfl fun j _ => hf j).trans (e.sum_comp (fun y : I => if i = y ∧ i' = y then (1 : ℂ) else 0))
    rw [Finset.sum_eq_single i]
    · by_cases h : i = i'
      · simp [Matrix.one_apply, h]
      · simp [h, Ne.symm h]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  refine ⟨1, fun _ => P, ?_, ?_⟩
  · unfold IsKrausFamily
    simp [hk]
  · intro X
    simpa [krausApply] using (ht X).symm

lemma extend_channel [DecidableEq I] [DecidableEq K] {E : Superop I J} (hE : IsChannel E) :
    IsChannel (idTensorSuperop (R := K) E) := by
  obtain ⟨m, A, hA, he⟩ := hE
  let L (a : Fin m) := (1 : Mat K) ⊗ₖ A a
  refine ⟨m, L, ?_, ?_⟩
  · change ∑ a, (L a)ᴴ * L a = 1
    change ∑ a, (A a)ᴴ * A a = 1 at hA
    have heq : (∑ a, (L a)ᴴ * L a) = (1 : Mat K) ⊗ₖ (∑ a, (A a)ᴴ * A a) := by
      simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      ext p q
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [heq, hA, Matrix.one_kronecker_one]
  · intro X
    ext ⟨a,c⟩ ⟨b,d⟩
    have hleft (k : Fin m) (a' : K) (j : I) :
        (L k * X) (a,c) (a',j) = ∑ i, A k c i * X (a,i) (a',j) := by
      simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
    change E (Matrix.of fun i j => X (a,i) (b,j)) c d = krausApply L X (a,c) (b,d)
    rw [he]
    simp only [krausApply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.mul_apply (M := A _), Fintype.sum_prod_type, hleft, L,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), mul_ite]

lemma grouped_call_channel {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {E : Superop (A × B) (C × D)} (hE : IsChannel E) :
    IsChannel (memoryCall (E := I) (F := J) E) := by
  let ein := Equiv.prodProdProdComm I A J B
  let eout := Equiv.prodProdProdComm I C J D
  have h := channel_composition (channel_composition (reindex_channel ein.symm)
    (extend_channel (K := I × J) hE)) (reindex_channel eout)
  exact h

lemma reindex_trace {X : Mat I} (e : J ≃ I) : (X.submatrix e e).trace = X.trace :=
  e.sum_comp fun i => X i i

end Wires

end BicovariantTools

end RegistersLemmas

/-! ## Partial transposition of product Kraus operators -/

section PPTKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C D U : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype U]

set_option maxHeartbeats 1000000 in
/-- Local Kraus operators remain local after moving the Bob transpose across the map. -/
lemma transposeBob_conj_kronecker (L : Matrix C A ℂ) (R : Matrix D B ℂ) (X : Mat (A × B)) :
    transposeBob (conjSuperop (L ⊗ₖ R) X) =
      conjSuperop (L ⊗ₖ R.map (starRingEnd ℂ)) (transposeBob X) := by
  ext p q
  let e : A × (B × (A × B)) ≃ A × (B × (A × B)) :=
    { toFun := fun ⟨a,b,a',b'⟩ => (a,b',a',b)
      invFun := fun ⟨a,b',a',b⟩ => (a,b,a',b')
      left_inv := by rintro ⟨a,b,a',b'⟩; rfl
      right_inv := by rintro ⟨a,b,a',b'⟩; rfl }
  let f := fun z : A × (B × (A × B)) =>
    let (a,b,a',b') := z
    ((L p.1 a * R q.2 b) * X (a,b) (a',b')) * star (L q.1 a' * R p.2 b')
  let g := fun z : A × (B × (A × B)) =>
    let (a,b,a',b') := z
    ((L p.1 a * star (R p.2 b)) * X (a,b') (a',b)) * star (L q.1 a' * star (R q.2 b'))
  have h := Fintype.sum_equiv e f g (by
    rintro ⟨a,b,a',b'⟩
    dsimp [f, g, e]
    simp only [map_mul, starRingEnd_apply, star_star]
    ring)
  have hswap (F : A × (B × (A × B)) → ℂ) :
      (∑ a' : A, ∑ b' : B, ∑ a : A, ∑ b : B, F (a,b,a',b')) = ∑ z, F z := by
    let E : (A × B) × (A × B) ≃ A × (B × (A × B)) :=
      (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)
    simpa only [Fintype.sum_prod_type, E, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodAssoc_apply, Prod.swap_prod_mk] using E.sum_comp F
  calc
    _ = ∑ z, f z := by
      simpa only [transposeBob, conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, f] using hswap f
    _ = ∑ z, g z := h
    _ = _ := by
      symm
      simpa only [transposeBob, conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul,
        starRingEnd_apply, g] using hswap g

lemma transposeBob_kraus_kronecker (L : U → Matrix C A ℂ) (R : U → Matrix D B ℂ) (X : Mat (A × B)) :
    transposeBob (krausApply (fun i => L i ⊗ₖ R i) X) =
      krausApply (fun i => L i ⊗ₖ (R i).map (starRingEnd ℂ)) (transposeBob X) := by
  ext p q
  change (∑ i, conjSuperop (L i ⊗ₖ R i) X) (p.1,q.2) (q.1,p.2) = _
  simp only [krausApply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun Z : Mat (C × D) => Z p q) (transposeBob_conj_kronecker (L i) (R i) X)

lemma localKraus_ppt (L : U → Matrix C A ℂ) (R : U → Matrix D B ℂ) {X : Mat (A × B)}
    (hX : (transposeBob X).PosSemidef) :
    (transposeBob (krausApply (fun i => L i ⊗ₖ R i) X)).PosSemidef := by
  rw [transposeBob_kraus_kronecker]
  exact kraus_apply_psd _ hX

end BicovariantTools

end PPTKrausLemmas

/-! ## Teleportation using the input unitary one-design -/

section TeleportLemmas

open scoped Matrix Kronecker ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {G I O R : Type} [Fintype G] [Fintype I] [Fintype O]

private lemma unitaryChannel_single (U : Matrix.unitaryGroup I ℂ) (i j a b : I) :
    unitaryChannel U (Matrix.single i j 1) a b = (U : Mat I) a i * star ((U : Mat I) b j) := by
  unfold unitaryChannel conjSuperop
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne 1 i j a k hk, zero_mul]
  · simp

private lemma design_entries (U : G → Matrix.unitaryGroup I ℂ) (hU : OneDesign U)
    (i j a b : I) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g, (U g : Mat I) a i * star ((U g : Mat I) b j) =
      (if i = j ∧ a = b then (Fintype.card I : ℂ)⁻¹ else 0) := by
  have h := congrArg (fun X : Mat I => X a b) (hU (Matrix.single i j 1))
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, unitaryChannel_single] at h
  rw [h]
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [hi, ha, Matrix.trace, Matrix.one_apply]

def bellAmplitude (U : G → Matrix.unitaryGroup I ℂ) (g : G) : Matrix (Fin 1) (I × I) ℂ :=
  fun _ x => (Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) x.2 x.1

private lemma bell_complete [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (hU : OneDesign U) :
    ∑ g, (bellAmplitude U g)ᴴ * bellAmplitude U g = 1 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) *
      (Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) =
      (Fintype.card I : ℂ) / Fintype.card G := by
    have hr := congrArg Complex.ofReal
      (Real.mul_self_sqrt (x := (Fintype.card I : ℝ) / Fintype.card G) (by positivity))
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using hr
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  change (∑ g, star ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) a i) *
    ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) b j)) = _
  have hadd (g : G) :
      ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * star ((U g : Mat I) a i)) *
        ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) b j) =
      ((Fintype.card I : ℂ) / Fintype.card G) * ((U g : Mat I) b j * star ((U g : Mat I) a i)) := by
    rw [← hc]
    ring
  have heq (g : G) : star ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) a i) =
      (Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * star ((U g : Mat I) a i) := by
    rw [star_mul, mul_comm]
    congr 1
    exact Complex.conj_ofReal _
  simp_rw [heq, hadd]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc, design_entries U hU j i b a]
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [Matrix.one_apply, Prod.ext_iff, eq_comm, hi, ha, hI]

def correctionKraus (U : G → Matrix.unitaryGroup I ℂ)
    (V : G → Matrix.unitaryGroup O ℂ) (g : G) : Matrix O (I × (I × O)) ℂ :=
  fun b p => bellAmplitude U g 0 (p.1, p.2.1) * (V g : Mat O)ᴴ b p.2.2

private lemma correction_complete [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (hU : OneDesign U)
    (V : G → Matrix.unitaryGroup O ℂ) :
    ∑ g, (correctionKraus U V g)ᴴ * correctionKraus U V g = 1 := by
  classical
  ext ⟨i,j,b⟩ ⟨i',j',b'⟩
  have hK (g : G) : ((correctionKraus U V g)ᴴ * correctionKraus U V g) (i,j,b) (i',j',b') =
      ((bellAmplitude U g)ᴴ * bellAmplitude U g) (i,j) (i',j') * (1 : Mat O) b b' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one]
    change (∑ x, star (bellAmplitude U g 0 (i,j) * star ((V g : Mat O) b x)) *
      (bellAmplitude U g 0 (i',j') * star ((V g : Mat O) b' x))) = _
    have h_v : ∑ x, (V g : Mat O) b x * star ((V g : Mat O) b' x) = (1 : Mat O) b b' := by
      have h := Unitary.coe_mul_star_self (V g)
      have h' : (V g : Mat O) * (V g : Mat O)ᴴ = 1 := h
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrArg (fun X : Mat O => X b b') h'
    rw [← h_v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [star_mul, star_star]
    ring
  simp only [Matrix.sum_apply, hK, ← Finset.sum_mul]
  rw [← Matrix.sum_apply, bell_complete U hU]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hb : b = b' <;>
    simp [Matrix.one_apply, Prod.ext_iff, hi, hj, hb]

def withReference (U : G → Matrix.unitaryGroup I ℂ)
    (V : G → Matrix.unitaryGroup O ℂ) (g : G) : Matrix (R × O) ((R × I) × (I × O)) ℂ :=
  ((1 : Mat R) ⊗ₖ correctionKraus U V g).submatrix id
    (Equiv.prodAssoc R I (I × O))

lemma teleport_channel [Fintype R] [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (hU : OneDesign U) (V : G → Matrix.unitaryGroup O ℂ) :
    IsChannel (krausApply (withReference (R := R) U V)) := by
  let e := Fintype.equivFin G
  refine ⟨_, fun i => withReference U V (e.symm i), ?_, ?_⟩
  · unfold IsKrausFamily
    change (∑ j, (fun g => (withReference (R := R) U V g)ᴴ * withReference (R := R) U V g) (e.symm j)) = _
    refine (e.symm.sum_comp (fun g => (withReference (R := R) U V g)ᴴ * withReference (R := R) U V g)).trans ?_
    refine Eq.trans (b := (1 : Mat (R × (I × (I × O)))).submatrix
      (Equiv.prodAssoc R I (I × O)) (Equiv.prodAssoc R I (I × O))) ?_ ?_
    swap
    · ext p q
      simp [Matrix.one_apply, Prod.ext_iff, and_assoc]
    simp only [withReference, Matrix.conjTranspose_submatrix]
    calc
      _ = (∑ g, ((1 : Mat R) ⊗ₖ correctionKraus U V g)ᴴ *
          ((1 : Mat R) ⊗ₖ correctionKraus U V g)).submatrix (Equiv.prodAssoc R I (I × O))
            (Equiv.prodAssoc R I (I × O)) := by
          ext p q
          simp only [Matrix.sum_apply, Matrix.submatrix_apply]
          apply Finset.sum_congr rfl
          intro g _
          exact congrArg (fun Z : Mat ((R × I) × (I × O)) => Z p q)
            (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _)
      _ = _ := by
        congr 1
        rw [← Matrix.one_kronecker_one (m := R) (n := I × (I × O)) (α := ℂ)]
        simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        ext p q
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
        rw [← Matrix.sum_apply, correction_complete U hU V]
  · intro X
    unfold krausApply
    exact (e.symm.sum_comp _).symm


set_option maxHeartbeats 1000000 in
private lemma kraus_tensor_step [Fintype R]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ) (g : G)
    (X : Mat (R × I)) (J : Mat (I × O)) (r s : R) (b b' : O) :
    (conjSuperop (withReference (R := R) U V g) (X ⊗ₖ J)) (r,b) (s,b') =
      ((Fintype.card I : ℂ) / Fintype.card G) *
        ((V g : Mat O)ᴴ * fromChoi J
          (unitaryChannel (U g) (Matrix.of fun i j => X (r,i) (s,j))) * (V g : Mat O)) b b' := by
  let c := (Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ)
  have hc : c * c = (Fintype.card I : ℂ) / Fintype.card G := by
    have hr := congrArg Complex.ofReal
      (Real.mul_self_sqrt (x := (Fintype.card I : ℝ) / Fintype.card G) (by positivity))
    simpa only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using hr
  have hleft (s' : R) (j a' : I) (o' : O) :
      (withReference (R := R) U V g * (X ⊗ₖ J)) (r,b) ((s',j),a',o') =
      ∑ i, ∑ a, ∑ o, (c * (U g : Mat I) a i * star ((V g : Mat O) o b)) *
        (X (r,i) (s',j) * J (a,o) (a',o')) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, withReference, Matrix.submatrix_apply, Equiv.prodAssoc_apply, id_eq, Matrix.kroneckerMap_apply, correctionKraus,
      bellAmplitude, Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, c, mul_assoc]
  have hright (s' : R) (j a' : I) (o' : O) :
      (withReference (R := R) U V g)ᴴ ((s',j),a',o') (s,b') =
        if s' = s then star (c * (U g : Mat I) a' j) * (V g : Mat O) o' b' else 0 := by
    have hcr : star c = c := Complex.conj_ofReal _
    rw [Matrix.conjTranspose_apply]
    change star ((1 : Mat R) s s' * ((c * (U g : Mat I) a' j) * star ((V g : Mat O) o' b'))) = _
    by_cases h : s' = s
    · subst s'
      simp [Matrix.one_apply_eq, star_mul, mul_comm]
    · simp [h, Ne.symm h]
  change ((withReference (R := R) U V g * (X ⊗ₖ J)) * (withReference (R := R) U V g)ᴴ) (r,b) (s,b') = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hleft, hright, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← hc]
  simp only [Matrix.mul_apply, fromChoi, unitaryChannel, conjSuperop, Matrix.conjTranspose_apply,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  let E : O × (O × (I × (I × (I × I)))) ≃ I × (I × (O × (I × (I × O)))) :=
    { toFun := fun ⟨o',o,a,a',j,i⟩ => (j,a',o',i,a,o)
      invFun := fun ⟨j,a',o',i,a,o⟩ => (o',o,a,a',j,i)
      left_inv := by rintro ⟨o',o,a,a',j,i⟩; rfl
      right_inv := by rintro ⟨j,a',o',i,a,o⟩; rfl }
  let f (p : I × (I × (O × (I × (I × O))))) : ℂ :=
    let (j,a',o',i,a,o) := p
    (c * (U g : Mat I) a i * star ((V g : Mat O) o b) *
      (X (r,i) (s,j) * J (a,o) (a',o'))) *
      (star (c * (U g : Mat I) a' j) * (V g : Mat O) o' b')
  let h (p : O × (O × (I × (I × (I × I))))) : ℂ :=
    let (o',o,a,a',j,i) := p
    c * c * ((star ((V g : Mat O) o b) *
      (((U g : Mat I) a i * X (r,i) (s,j)) * star ((U g : Mat I) a' j) * J (a,o) (a',o'))) *
      (V g : Mat O) o' b')
  have hEq : (∑ p, f p) = ∑ p, h p := by
    refine (Fintype.sum_equiv E h f ?_).symm
    rintro ⟨o',o,a,a',j,i⟩
    dsimp [E, f, h]
    have hcr : star c = c := Complex.conj_ofReal _
    have hcr' : starRingEnd ℂ c = c := hcr
    rw [map_mul, hcr']
    ring
  simpa only [Fintype.sum_prod_type, f, h] using hEq

section Choi
variable {A B : Type} [Fintype A] [Fintype B]

omit [Fintype B] in
lemma choi_kraus {m : ℕ} (K : Fin m → Matrix B A ℂ) :
    choi (krausApply K) = ∑ k, vecMulVec (fun p : A × B => K k p.2 p.1)
      (star (fun p : A × B => K k p.2 p.1)) := by
  ext p q
  simp only [choi, krausApply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro i _ hi
    have hz : (K k * Matrix.single p.1 q.1 (1 : ℂ)) p.2 i = 0 := by
      apply Matrix.mul_single_apply_of_ne
      exact hi
    rw [hz, zero_mul]
  · simp

omit [Fintype B] in
private lemma fromChoi_kraus {m : ℕ} (K : Fin m → Matrix B A ℂ) :
    fromChoi (choi (krausApply K)) = krausApply K := by
  funext X
  ext b b'
  rw [choi_kraus]
  simp only [fromChoi, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    krausApply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (i : A) (j : A) => ∑ k : Fin m, X i j * (K k b i * star (K k b' j)))]
  calc
    _ = ∑ j : A, ∑ k : Fin m, ∑ i : A, X i j * (K k b i * star (K k b' j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm (f := fun (i : A) (k : Fin m) => X i j * (K k b i * star (K k b' j)))
    _ = ∑ k : Fin m, ∑ j : A, ∑ i : A, K k b i * X i j * star (K k b' j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring


lemma fromChoi_cp_eq {M : Superop A B} (hM : CP M) : fromChoi (choi M) = M := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, fromChoi_kraus]

end Choi

/-- The same processor acts on any Choi resource, giving the rotation average of the map.
For a covariant map the rotated summands are all the original map. -/
lemma teleport_apply_of_choi [Fintype R] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (N : Superop I O) (hN : fromChoi (choi N) = N) (X : Mat (R × I)) :
    krausApply (withReference (R := R) U V) (X ⊗ₖ ((Fintype.card I : ℂ)⁻¹ • choi N)) =
      idTensorSuperop (fun A => (Fintype.card G : ℂ)⁻¹ •
        (∑ g, conjSuperop ((V g : Mat O)ᴴ) (N (unitaryChannel (U g) A)))) X := by
  ext ⟨r,b⟩ ⟨s,b'⟩
  have hcI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (Z : Mat I) : fromChoi ((Fintype.card I : ℂ)⁻¹ • choi N) Z =
      (Fintype.card I : ℂ)⁻¹ • N Z := by
    calc
      _ = (Fintype.card I : ℂ)⁻¹ • fromChoi (choi N) Z := by
        ext u v
        simp only [fromChoi, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hN]
  change (∑ g, conjSuperop (withReference (R := R) U V g)
    (X ⊗ₖ ((Fintype.card I : ℂ)⁻¹ • choi N))) (r,b) (s,b') = _
  simp only [idTensorSuperop, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [kraus_tensor_step, hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, conjSuperop,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Fintype.card G : ℂ)⁻¹ *
        (((V g : Mat O)ᴴ * N (unitaryChannel (U g) (Matrix.of fun i j => X (r,i) (s,j)))) *
          (V g : Mat O)) b b' := by rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Fintype.card I : ℂ),
          mul_assoc _ (Fintype.card I : ℂ), mul_inv_cancel₀ hcI, mul_one]
    _ = _ := rfl

lemma teleport_apply [Fintype R] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (N : Superop I O) (hN : CP N) (X : Mat (R × I)) :
    krausApply (withReference (R := R) U V) (X ⊗ₖ ((Fintype.card I : ℂ)⁻¹ • choi N)) =
      idTensorSuperop (fun A => (Fintype.card G : ℂ)⁻¹ •
        (∑ g, conjSuperop ((V g : Mat O)ᴴ) (N (unitaryChannel (U g) A)))) X :=
  teleport_apply_of_choi U V N (fromChoi_cp_eq hN) X

end BicovariantTools

end TeleportLemmas

/-! ## Local operations and their effect on Bob’s marginal -/

section FeedbackKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma local_tensor_bob_marginal (E : Superop A C) (F : Superop B D)
    (hE : IsChannel E) (hF : IsChannel F) (X : Mat (A × B)) :
    discardAlice (tensorAction E F X) = F (discardAlice X) := by
  obtain ⟨m, L, hL0, hL⟩ := hE
  obtain ⟨n, K, _, hK⟩ := hF
  have htrace (a a' : A) : (E (Matrix.single a a' 1)).trace = if a = a' then 1 else 0 := by
    have t := channel_trace (I := A) (J := C) ⟨m,L,hL0,hL⟩ (Matrix.single a a' 1)
    rw [t]
    by_cases h : a = a'
    · subst a'
      simp
    · simp [Matrix.trace, Matrix.diag_single_of_ne _ _ _ h, h]
  have hsum (X : Mat B) : F X = ∑ b, ∑ b', X b b' • F (Matrix.single b b' 1) := by
    rw [hK]
    conv_rhs => simp only [hK, ← kraus_apply_smul]
    let T : Mat B →ₗ[ℂ] Mat D :=
      { toFun := krausApply K
        map_add' := kraus_apply_add K
        map_smul' := kraus_apply_smul K }
    calc
      _ = T (∑ b, ∑ b', Matrix.single b b' (X b b')) := by
        rw [← Matrix.matrix_eq_sum_single X]
        rfl
      _ = _ := by simp [T, Matrix.smul_single, smul_eq_mul]
  ext d d'
  change (∑ c : C, tensorAction E F X (c,d) (c,d')) = F (discardAlice X) d d'
  rw [hsum]
  simp only [tensorAction, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, discardAlice]
  have he (a a' : A) : ∑ c : C, E (Matrix.single a a' 1) c c = (if a = a' then 1 else 0) := htrace a a'
  have hr (a a' : A) (b b' : B) :
    (∑ c : C, X (a,b) (a',b') * E (Matrix.single a a' 1) c c * F (Matrix.single b b' 1) d d') =
      if a = a' then X (a,b) (a',b') * F (Matrix.single b b' 1) d d' else 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, he]
    split_ifs <;> simp
  rw [Finset.sum_comm]
  have hR (a : A) : ∑ c : C, ∑ a' : A, ∑ b : B, ∑ b' : B,
      X (a,b) (a',b') * E (Matrix.single a a' 1) c c * F (Matrix.single b b' 1) d d' =
    ∑ b : B, ∑ b' : B, X (a,b) (a,b') * F (Matrix.single b b' 1) d d' := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp_rw [Finset.sum_comm (f := fun (c : C) (b : B) => ∑ b' : B,
        X (a,b) (a,b') * E (Matrix.single a a 1) c c * F (Matrix.single b b' 1) d d')]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_comm]
      simp only [hr, if_true]
    · intro a' _ han
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun b' _ => by rw [hr, if_neg han.symm])
    · simp
  simp only [hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end BicovariantTools

end FeedbackKrausLemmas

section DivergenceInterface
open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)
namespace BicovariantTools
attribute [local instance] Classical.propDecidable Classical.decEq
private lemma sandwiched_self {I : Type} [Fintype I] {R : Mat I}
    {alpha : ℝ} (ha : 1 < alpha) (hR : IsDensityMatrix R) : sandwichedD alpha R R = 0 := by
  have h1 (p : ℝ) : supportPower R p =
      ((hR.1.1.eigenvectorUnitary : Mat I) * diagonal (fun i =>
        ((if hR.1.1.eigenvalues i = 0 then 0 else hR.1.1.eigenvalues i ^ p : ℝ) : ℂ)) *
        (hR.1.1.eigenvectorUnitary : Mat I)ᴴ) := by
    unfold supportPower
    rw [hR.1.1.cfc_eq]
    rfl
  let p := (1-alpha)/(2*alpha)
  have h2 : supportPower R p * R * supportPower R p = supportPower R (1 / alpha) := by
    rw [h1, h1]
    conv_lhs => arg 1; arg 2; rw [hR.1.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    let W := (hR.1.1.eigenvectorUnitary : Mat I)
    have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hR.1.1.eigenvectorUnitary
    let x := hR.1.1.eigenvalues
    let P := diagonal (fun i => ((if x i = 0 then 0 else x i ^ p : ℝ) : ℂ))
    let F := diagonal (fun i => (x i : ℂ))
    change (W * P * Wᴴ) * (W * F * Wᴴ) * (W * P * Wᴴ) = _
    calc
      _ = W * (P * F * P) * Wᴴ := by
        simp only [Matrix.mul_assoc]
        simp only [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
      _ = _ := by
        congr 2
        simp only [P,F, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul]
        congr 1
        funext i
        change (↑((if x i = 0 then 0 else x i ^ p) * x i * (if x i = 0 then 0 else x i ^ p)) : ℂ) = _
        by_cases hx : x i = 0
        · simp [x, hx]
        · have hx' : 0 < x i := lt_of_le_of_ne (hR.1.eigenvalues_nonneg i) (Ne.symm hx)
          simp only [x, hx, if_false, Complex.ofReal_inj]
          change x i ^ p * x i * x i ^ p = x i ^ (1/alpha)
          nth_rw 2 [← Real.rpow_one (x i)]
          rw [← Real.rpow_add hx', ← Real.rpow_add hx']
          congr 1
          dsimp [p]
          field_simp
          ring
  have h3 : supportPower (supportPower R (1/alpha)) alpha = R := by
    let W := hR.1.1.eigenvectorUnitary
    let x := hR.1.1.eigenvalues
    let g (t : ℝ) := if t = 0 then 0 else t ^ (1 / alpha)
    let f (t : ℝ) := if t = 0 then 0 else t ^ alpha
    change cfc f (cfc g R) = R
    have hcont (f : ℝ → ℝ) (X : Mat I) : ContinuousOn f (spectrum ℝ X) :=
      X.finite_real_spectrum.continuousOn _
    have hf : ContinuousOn f (g '' spectrum ℝ R) :=
      (R.finite_real_spectrum.image _).continuousOn _
    rw [← cfc_comp f g R hR.1.1.isSelfAdjoint hf (hcont g _)]
    nth_rw 2 [← cfc_id' ℝ R hR.1.1.isSelfAdjoint]
    apply cfc_congr
    rw [hR.1.1.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    change f (g _) = _
    by_cases hx : x i = 0
    · simp [f, g, x, hx]
    · have hp : 0 < x i := lt_of_le_of_ne (hR.1.eigenvalues_nonneg i) (Ne.symm hx)
      change f (g (x i)) = x i
      dsimp [g]
      rw [if_neg hx]
      unfold f
      rw [if_neg (by positivity), ← Real.rpow_mul hp.le, one_div, inv_mul_cancel₀ (by linarith : alpha ≠ 0), Real.rpow_one]
  unfold sandwichedD
  rw [if_neg (by simp [SupportIncluded])]
  change ((1 / (alpha - 1) : ℝ) : EReal) * logExt ((supportPower (supportPower R p * R * supportPower R p) alpha).trace.re : EReal) = 0
  rw [h2, h3, hR.2]
  have hlog : logExt (1 : EReal) = 0 := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) by norm_num]
    unfold logExt
    rw [if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast (show ¬ (1 : ℝ) ≤ 0 by norm_num)), EReal.toReal_coe]
    simp
  rw [show ((Complex.re (1 : ℂ) : ℝ) : EReal) = 1 by simp, hlog, mul_zero]

/-- Write the matrix divergence with a uniform choice of decidable equality. -/
def simD {I : Type} [Fintype I] (alpha : ℝ) (X Y : Mat I) : EReal :=
  @sandwichedD alpha I _ (Classical.decEq I) X Y

lemma simD_eq {I : Type} [Fintype I] [d : DecidableEq I] (alpha : ℝ) (X Y : Mat I) :
    simD alpha X Y = @sandwichedD alpha I _ d X Y := by
  unfold simD
  rw [show Classical.decEq I = d from Subsingleton.elim _ _]

lemma as_channel {I J : Type} [Fintype I] [Fintype J] {d₁ d₂ : DecidableEq I}
    {F : Superop I J} (h : @IsChannel I J _ _ d₁ F) : @IsChannel I J _ _ d₂ F := by
  rwa [show d₂ = d₁ from Subsingleton.elim _ _]


end BicovariantTools
end DivergenceInterface

section CodeOutputLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B : Type} [Fintype A] [Fintype B]

private def discardKraus (a : A) : Matrix B (A × B) ℂ :=
  fun b p => if p = (a,b) then 1 else 0

lemma discardAlice_channel : IsChannel (discardAlice (A := A) (B := B)) := by
  have heq : discardAlice (A := A) (B := B) = krausApply discardKraus := by
    funext X
    ext b b'
    change (∑ a : A, X (a,b) (a,b')) = (krausApply (discardKraus (A := A) (B := B)) X) b b'
    unfold krausApply
    simp only [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, star_one, star_zero, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq']
    simp
  rw [heq]
  apply uniform_kraus_channel
  ext p q
  have h (a : A) : (((discardKraus (B := B) a)ᴴ * (discardKraus (B := B) a)) : Mat (A × B)) p q =
      if p = q ∧ p.1 = a then 1 else 0 := by
    rcases p with ⟨a₁,b₁⟩
    rcases q with ⟨a₂,b₂⟩
    rw [Matrix.mul_apply]
    by_cases ha : a₁ = a <;> by_cases ha' : a₂ = a <;> by_cases hb : b₁ = b₂
    all_goals
      simp [discardKraus, Matrix.conjTranspose_apply, ha, ha', hb, show b₁ = b₂ ↔ b₂ = b₁ from eq_comm,
        ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq',
        show a₁ = a₂ ↔ a₂ = a₁ from eq_comm] <;> aesop
  simp only [Matrix.sum_apply, h, Matrix.one_apply]
  by_cases hp : p = q <;> simp [hp, Finset.sum_ite_eq]

lemma discardAlice_sub (X Y : Mat (A × B)) : discardAlice (Y-X) = discardAlice Y - discardAlice X := by
  ext i j
  simp only [discardAlice, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma discardAlice_psd_of_ppt {X : Mat (A × B)} (hX : (transposeBob X).PosSemidef) :
    (discardAlice X).PosSemidef := by
  have h := channel_psd discardAlice_channel hX
  exact h.transpose

lemma channel_sub {I J : Type} [Fintype I] [Fintype J] {F : Superop I J} (hF : IsChannel F)
    (X Y : Mat I) : F (Y-X) = F Y - F X := by
  obtain ⟨_, K, _, hK⟩ := hF
  rw [hK, hK, hK, kraus_apply_sub]

/-- A binary effect evaluated on a traceless Hermitian difference is bounded by half its trace norm. -/
lemma traceNorm_effect {I : Type} [Fintype I] {H T : Mat I} (hH : H.IsHermitian)
    (htr : H.trace = 0) (hT : IsEffect T) : effectProb T H ≤ traceNorm H / 2 := by
  let A := CFC.abs H
  have hnorm : traceNorm H = A.trace.re := by
    unfold traceNorm A CFC.abs
    rw [CFC.sqrt_eq_real_sqrt (star H * H) (star_mul_self_nonneg H),
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp), Matrix.star_eq_conjTranspose]
  have hplus : (A + H).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    dsimp only [A]
    rw [CFC.abs_add_self H hH.isSelfAdjoint, two_smul]
    exact add_nonneg (CFC.posPart_nonneg H) (CFC.posPart_nonneg H)
  have hminus : (A - H).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    dsimp only [A]
    rw [CFC.abs_sub_self H hH.isSelfAdjoint, two_smul]
    exact add_nonneg (CFC.negPart_nonneg H) (CFC.negPart_nonneg H)
  have hl := trace_pair_nonneg hT.1 hminus
  have hr := trace_pair_nonneg hT.2 hplus
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hl
  simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, Matrix.trace_add, Complex.sub_re,
    Complex.add_re, Matrix.mul_add, htr, Complex.zero_re, add_zero] at hr
  rw [hnorm]
  unfold effectProb
  linarith

end BicovariantTools
end CodeOutputLemmas

section ChoiProbeLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantTools

attribute [local instance] Classical.propDecidable Classical.decEq

section Probe
variable {A B : Type} [Fintype A] [Fintype B]

abbrev choiResource (N : Superop A B) : Mat (A × B) := (Fintype.card A : ℂ)⁻¹ • choi N

lemma inv_card_smul_psd {I : Type} [Fintype I] {X : Mat I} (h : X.PosSemidef) :
    ((Fintype.card A : ℂ)⁻¹ • X).PosSemidef := by
  have he : ((Fintype.card A : ℂ)⁻¹ • X) = ((Fintype.card A : ℝ)⁻¹ • X) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [he]
  exact h.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))

lemma positive_resource [Nonempty A] {N : Superop A B} (hN : CP N) : (choiResource N).PosSemidef := by
  obtain ⟨m,K,hK⟩ := hN
  rw [show N = krausApply K from funext hK, choiResource, choi_kraus]
  have h := Matrix.posSemidef_sum (s := (Finset.univ : Finset (Fin m)))
    (fun k _ => Matrix.posSemidef_vecMulVec_self_star (fun p : A × B => K k p.2 p.1))
  exact inv_card_smul_psd (A := A) h

lemma choiResource_trace [Nonempty A] {N : Superop A B} (hN : IsChannel N) : (choiResource N).trace = 1 := by
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold choiResource
  rw [Matrix.trace_smul]
  have hChoi : (choi N).trace = Fintype.card A := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, choi]
    change (∑ i : A, (N (Matrix.single i i 1)).trace) = _
    simp [channel_trace hN]
  rw [hChoi]
  exact inv_mul_cancel₀ hA

lemma choiResource_density [Nonempty A] {N : Superop A B} (hN : IsChannel N) : IsDensityMatrix (choiResource N) :=
  ⟨positive_resource (channel_cp (as_channel hN)), choiResource_trace hN⟩

private lemma phi_density [Nonempty A] : IsDensityMatrix (entangledPhi A) := by
  have hc : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let v : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hphi : entangledPhi A = (Fintype.card A : ℂ)⁻¹ • vecMulVec v (star v) := by
    ext p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [entangledPhi, v, hp, hq, vecMulVec_apply]
  constructor
  · rw [hphi]
    exact inv_card_smul_psd (A := A) (Matrix.posSemidef_vecMulVec_self_star v)
  · simp only [entangledPhi, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, and_self]
    simp [hc, Finset.sum_ite_eq]

lemma idTensor_phi [Nonempty A] {N : Superop A B} (hN : CP N) :
    idTensorSuperop N (entangledPhi A) = choiResource N := by
  have hs (Z : Mat A) (c : ℂ) : N (c • Z) = c • N Z := by
    obtain ⟨m,K,hK⟩ := hN
    rw [hK, hK, kraus_apply_smul]
  ext p q
  have h : (Matrix.of fun i j => entangledPhi A (p.1,i) (q.1,j)) =
      (Fintype.card A : ℂ)⁻¹ • Matrix.single p.1 q.1 1 := by
    ext i j
    by_cases hp : p.1 = i <;> by_cases hq : q.1 = j <;>
      simp [hp, hq, Matrix.of_apply, entangledPhi, Matrix.single_apply]
  change N (Matrix.of fun i j => entangledPhi A (p.1,i) (q.1,j)) p.2 q.2 = _
  rw [h, hs]
  rfl

end Probe

end BicovariantTools
end ChoiProbeLemmas


noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate
open Matrix QAlgorithms BicovariantTools
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P06 (traceOutput)
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded supportPower)

namespace BicovariantConverse

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma density_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {F : Superop I J} (hF : IsChannel F) {X : Mat I} (hX : IsDensityMatrix X) :
    IsDensityMatrix (F X) :=
  ⟨channel_psd hF hX.1, (channel_trace hF X).trans hX.2⟩

private lemma density_single {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    IsDensityMatrix (Matrix.single i i 1) :=
  ⟨by
      have h : Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i (1 : ℂ))
          (star (Pi.single i (1 : ℂ))) := by
        ext x y
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
        by_cases hx : i = x <;> by_cases hy : i = y <;> simp [hx, hy, eq_comm]
      rw [h]
      exact Matrix.posSemidef_vecMulVec_self_star _, by simp⟩

private abbrev Schedule {a b c d : ℕ} (N : Superop (Fin a × Fin b) (Fin c × Fin d)) :=
  fun _ : ℕ => fixedSlot N

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private abbrev Input (j : ℕ) := (Fin (P.ma j) × Fin a) × (Fin (P.mb j) × Fin b)
private abbrev Output (j : ℕ) := (Fin (P.ma j) × Fin c) × (Fin (P.mb j) × Fin d)

private def run (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (m : Fin M) :
    (j : ℕ) → Mat (Input P j)
  | 0 => P.state m 0
  | j+1 => tensorAction (P.alice j) (P.bob j) (memoryCall L (run L m j))

private lemma run_real (m : Fin M) (j : ℕ) : run P N m j = P.state m j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, ih]; rfl

private def stepLocal (j : ℕ) : Superop (Output P j) (Input P (j+1)) :=
  tensorAction (P.alice j) (P.bob j)

private lemma stepLocal_channel (hP : P.Valid) {j : ℕ} (hj : j < n) :
    IsChannel (stepLocal P j) :=
  as_channel (local_tensor_channel (as_channel (hP.2.2.2.2 j hj).2.1)
    (as_channel (hP.2.2.2.2 j hj).2.2))

private lemma run_initial_density (hP : P.Valid) (m : Fin M) :
    IsDensityMatrix (P.state m 0) := by
  have he := density_map hP.2.1 (density_single m)
  have hb := hP.2.2.1
  change IsDensityMatrix ((P.encode (Matrix.single m m 1)) ⊗ₖ P.bobInitial)
  exact ⟨he.1.kronecker hb.1, by rw [Matrix.trace_kronecker, he.2, hb.2, one_mul]⟩

private lemma run_density (hP : P.Valid) (m : Fin M) (j : ℕ) (hj : j ≤ n) :
    IsDensityMatrix (run P N m j) := by
  induction j with
  | zero => exact run_initial_density P hP m
  | succ j ih =>
    change IsDensityMatrix (stepLocal P j (memoryCall N (run P N m j)))
    have hj' : j < n := by omega
    exact density_map (stepLocal_channel P hP hj')
      (density_map (as_channel (grouped_call_channel (as_channel (hP.2.2.2.2 j hj').1)))
        (ih (by omega)))

private def decoder : Superop (Input P n) (Fin M) := P.decode ∘ discardAlice

private lemma decoder_channel (hP : P.Valid) : IsChannel (decoder P) := by
  letI : DecidableEq (Fin (P.ma n) × Fin a) := Classical.decEq _
  letI : DecidableEq (Fin (P.mb n) × Fin b) := Classical.decEq _
  have hE := discardAlice_channel (A := Fin (P.ma n) × Fin a)
    (B := Fin (P.mb n) × Fin b)
  exact as_channel (channel_composition hE (as_channel hP.2.2.2.1))

private lemma output_density (hP : P.Valid) (m : Fin M) :
    IsDensityMatrix (P.output m) := by
  have h := density_map (decoder_channel P hP) (run_density P hP m n le_rfl)
  rw [run_real] at h
  exact h

end Code

section Cq

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {m : ℕ}

private def classicalEnsemble (p : Fin m → ℝ) (X : Fin m → Mat I) : Mat (Fin m × I) :=
  ∑ i, (p i : ℂ) • ((Matrix.single i i 1) ⊗ₖ X i)

private lemma classicalEnsemble_psd {p : Fin m → ℝ} {X : Fin m → Mat I}
    (hp : ∀ i, 0 ≤ p i) (hX : ∀ i, (X i).PosSemidef) :
    (classicalEnsemble p X).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact ((density_single i).1.kronecker (hX i)).smul (Complex.nonneg_iff.mpr ⟨by simpa using hp i, by simp⟩)

private lemma classicalEnsemble_trace {p : Fin m → ℝ} {X : Fin m → Mat I}
    (hX : ∀ i, (X i).trace = 1) : (classicalEnsemble p X).trace = ∑ i, (p i : ℂ) := by
  simp [classicalEnsemble, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, hX]

private lemma ensemble_block (p : Fin m → ℝ) (X : Fin m → Mat I) (i i' : Fin m) :
    (Matrix.of fun u v => classicalEnsemble p X (i,u) (i',v)) =
      if i = i' then (p i : ℂ) • X i else 0 := by
  ext u v
  by_cases h : i = i'
  · subst i'
    simp [classicalEnsemble, Matrix.sum_apply, Matrix.single_apply, Matrix.kroneckerMap_apply,
      Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]
  · simp [classicalEnsemble, Matrix.sum_apply, Matrix.single_apply, Matrix.kroneckerMap_apply,
      h, show ∀ k : Fin m, ¬ (k = i ∧ k = i') from fun k hk => h (hk.1.symm.trans hk.2),
      show ∀ k : Fin m, ¬ (i = k ∧ i' = k) from fun k hk => h (hk.1.trans hk.2.symm)]

private lemma cp_smul {F : Superop I J} (hF : CP F) (c : ℂ) (X : Mat I) :
    F (c • X) = c • F X := by
  obtain ⟨k,K,hK⟩ := hF
  rw [hK, hK, kraus_apply_smul]

private lemma idTensor_ensemble {F : Superop I J} (hF : CP F)
    (p : Fin m → ℝ) (X : Fin m → Mat I) :
    idTensorSuperop F (classicalEnsemble p X) = classicalEnsemble p (fun i => F (X i)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change F (of fun x y => classicalEnsemble p X (i,x) (j,y)) u v = _
  rw [ensemble_block]
  have h' := congrArg (fun Y : Mat J => Y u v) (ensemble_block p (fun t => F (X t)) i j)
  change classicalEnsemble p (fun t => F (X t)) (i,u) (j,v) = _ at h'
  rw [h']
  split
  · rw [cp_smul hF]
  · exact congrFun (congrFun (show F 0 = 0 from by simpa using cp_smul hF 0 (0 : Mat I)) u) v

end Cq

private lemma comparator_effect {m : ℕ} : @IsEffect (Fin m × Fin m) _ (Classical.decEq _) comparator := by
  have h : (comparator : Mat (Fin m × Fin m)) = diagonal (fun i => if i.1 = i.2 then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [comparator]
    · simp [comparator, Matrix.diagonal_apply_ne _ hij, hij]
  constructor
  · rw [h]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i => by split_ifs <;> simp)
  · letI : DecidableEq (Fin m × Fin m) := Classical.decEq _
    have h' : @OfNat.ofNat (Mat (Fin m × Fin m)) 1 (inferInstance) - (comparator : Mat (Fin m × Fin m)) =
        diagonal (fun i => if i.1 = i.2 then 0 else 1) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i.1 = i.2 <;> simp [comparator, Matrix.one_apply, hi]
      · simp [comparator, Matrix.one_apply, hij]
    convert (Matrix.posSemidef_diagonal_iff.mpr (fun i : Fin m × Fin m => by
      show 0 ≤ (if i.1 = i.2 then (0 : ℂ) else 1)
      split_ifs <;> simp)) using 1

private lemma error_to_success {m : ℕ} {eps : ℝ} {X Y : Mat (Fin m × Fin m)}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y)
    (hIdeal : effectProb comparator Y = 1)
    (herr : traceNorm (X - Y) / 2 ≤ eps) :
    1 - eps ≤ effectProb comparator X := by
  have htr : (X - Y).trace = 0 := by rw [Matrix.trace_sub, hX.2, hY.2, sub_self]
  letI : DecidableEq (Fin m × Fin m) := Classical.decEq _
  have hT := comparator_effect (m := m)
  have hc : IsEffect (1 - (comparator : Mat (Fin m × Fin m))) := by
    refine ⟨hT.2, ?_⟩
    simpa only [sub_sub_cancel] using hT.1
  have h := traceNorm_effect (hX.1.1.sub hY.1.1) htr hc
  have he : effectProb (1 - (comparator : Mat (Fin m × Fin m))) (X - Y) =
      1 - effectProb comparator X := by
    unfold effectProb at hIdeal ⊢
    simp only [sub_mul, one_mul, mul_sub, Matrix.trace_sub, Complex.sub_re, hX.2, hY.2,
      sub_self, zero_sub, hIdeal]
    ring
  rw [he] at h
  have hh : traceNorm (X - Y) / 2 ≤ eps := by
    convert herr using 3
  exact sub_le_comm.mp (h.trans hh)

private lemma effect_ensemble {m : ℕ} (p : Fin m → ℝ) (X : Fin m → Mat (Fin m)) :
    effectProb comparator (classicalEnsemble p X) = ∑ i, p i * (X i i i).re := by
  have hdiag : (comparator : Mat (Fin m × Fin m)) =
      diagonal (fun i => if i.1 = i.2 then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [comparator]
    · simp [comparator, hij]
  unfold effectProb
  rw [hdiag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_prod_type]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum, Finset.sum_eq_single i]
  · have hi := congrArg (fun Z : Mat (Fin m) => Z i i) (ensemble_block p X i i)
    simp only [Matrix.of_apply, if_true, Matrix.smul_apply, smul_eq_mul] at hi
    simp [hi, Complex.mul_re]
  · intro j _ hij
    simp [hij.symm]
  · simp

private lemma uniform_sum {m : ℕ} (hm : 0 < m) :
    (∑ _ : Fin m, ((m : ℝ)⁻¹ : ℂ)) = 1 := by
  simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne']

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private abbrev uniform (M : ℕ) : Fin M → ℝ := fun _ => (M : ℝ)⁻¹

private lemma cq_success (hP : P.Valid) (hM : 0 < M) {eps : ℝ}
    (herr : P.ErrorAtMost eps true) : 1 - eps ≤ effectProb comparator (P.cq (uniform M)) := by
  have hp : ∀ i : Fin M, 0 ≤ uniform M i := fun _ => by simp [uniform]
  have hpsum : (∑ i : Fin M, (uniform M i : ℂ)) = 1 := by
    simpa only [uniform, Complex.ofReal_inv] using uniform_sum hM
  change traceNorm (P.cq (uniform M) - idealCQ (uniform M)) / 2 ≤ eps at herr
  apply error_to_success (Y := idealCQ (uniform M)) _ _ _ herr
  · exact ⟨classicalEnsemble_psd hp (fun i => (output_density P hP i).1),
      (classicalEnsemble_trace (fun i => (output_density P hP i).2)).trans hpsum⟩
  · exact ⟨classicalEnsemble_psd hp (fun i => (density_single i).1),
      (classicalEnsemble_trace (fun i => (density_single i).2)).trans hpsum⟩
  · change effectProb comparator (classicalEnsemble (uniform M) (fun i => single i i 1)) = 1
    rw [effect_ensemble]
    have h := congrArg Complex.re hpsum
    simpa [Complex.re_sum, uniform] using h

end Code

end BicovariantConverse

noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Matrix QAlgorithms BicovariantTools
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P06 (traceOutput)
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantConverse

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma fromChoi_positive {I J : Type} [Fintype I] [Fintype J]
    {W : Mat (I × J)} (hW : W.PosSemidef) : CP (fromChoi W) := by
  let U := CFC.sqrt W
  let e := Fintype.equivFin (I × J)
  let K (k : Fin (Fintype.card (I × J))) : Matrix J I ℂ :=
    Matrix.of (fun y x => U (x,y) (e.symm k))
  have hU : U.IsHermitian := (CFC.sqrt_nonneg W).posSemidef.1
  have hs : U * U = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hK : choi (krausApply K) = W := by
    rw [choi_kraus, ← hs]
    ext p q
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, K, Matrix.of_apply, Matrix.mul_apply]
    rw [← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [hU.apply]
  exact ⟨_, K, fun X => congrFun (hK ▸ fromChoi_cp_eq ⟨_, K, fun _ => rfl⟩) X⟩

private def callLin {A B C D E F : Type} [Fintype A] [Fintype B]
    (W : Mat ((A × B) × (C × D))) : Mat ((E × A) × (F × B)) →ₗ[ℂ] Mat ((E × C) × (F × D)) where
  toFun := memoryCall (fromChoi W)
  map_add' X Y := by
    ext p q
    simp [memoryCall, fromChoi, add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    ext p q
    simp [memoryCall, fromChoi, Finset.mul_sum, mul_assoc]

private lemma callLin_add {A B C D E F : Type} [Fintype A] [Fintype B]
    (V W : Mat ((A × B) × (C × D))) :
    callLin (E := E) (F := F) (V + W) = callLin V + callLin W := by
  ext X p q
  simp [callLin, memoryCall, fromChoi, mul_add, Finset.sum_add_distrib]

private lemma callLin_sub {A B C D E F : Type} [Fintype A] [Fintype B]
    (V W : Mat ((A × B) × (C × D))) :
    callLin (E := E) (F := F) (V - W) = callLin V - callLin W := by
  ext X p q
  simp [callLin, memoryCall, fromChoi, mul_sub, Finset.sum_sub_distrib]

private lemma extend_positive {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {T : Superop I J} (hT : CP T) {X : Mat (R × I)} (hX : X.PosSemidef) :
    (idTensorSuperop T X).PosSemidef := by
  obtain ⟨k,K,hK⟩ := hT
  have h : T = krausApply K := funext hK
  rw [h]
  have eq : idTensorSuperop (krausApply K) X =
      krausApply (fun i : Fin k => (1 : Mat R) ⊗ₖ K i) X := by
    ext ⟨r,p⟩ ⟨s,q⟩
    simp [idTensorSuperop, krausApply, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ),
      ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [eq]
  exact kraus_apply_psd _ hX

private lemma callLin_positive {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {W : Mat ((A × B) × (C × D))} (hW : W.PosSemidef)
    {X : Mat ((E × A) × (F × B))} (hX : X.PosSemidef) :
    (callLin W X).PosSemidef := by
  let ei := Equiv.prodProdProdComm E A F B
  let eo := Equiv.prodProdProdComm E C F D
  have h := (extend_positive (fromChoi_positive hW) (hX.submatrix ei.symm)).submatrix eo
  exact h

private def Cone (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X : Mat (A × B)) : Prop :=
  (if ppt then transposeBob X else X).PosSemidef

private def Band (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X Y : Mat (A × B)) : Prop :=
  Cone ppt (Y + X) ∧ Cone ppt (Y - X)

private lemma half_psd {I : Type} [Fintype I] {X : Mat I} (hX : X.PosSemidef) :
    ((2 : ℂ)⁻¹ • X).PosSemidef := hX.smul (by rw [Complex.nonneg_iff]; norm_num)

private lemma callLin_band {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {V W : Mat ((A × B) × (C × D))}
    (hplus : (W + V).PosSemidef) (hminus : (W - V).PosSemidef)
    {X Y : Mat ((E × A) × (F × B))} (hXY : Band false X Y) :
    Band false (callLin V X) (callLin W Y) := by
  have hXplus : (Y + X).PosSemidef := hXY.1
  have hXminus : (Y - X).PosSemidef := hXY.2
  have hp := half_psd ((callLin_positive hplus hXplus).add (callLin_positive hminus hXminus))
  have hm := half_psd ((callLin_positive hplus hXminus).add (callLin_positive hminus hXplus))
  simp only [callLin_add, callLin_sub, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub] at hp hm
  constructor
  · change (callLin W Y + callLin V X).PosSemidef
    convert hp using 1
    module
  · change (callLin W Y - callLin V X).PosSemidef
    convert hm using 1
    module

private lemma choi_transpose_call {A B C D E F : Type} [Fintype A] [Fintype B]
    (W : Mat ((A × B) × (C × D))) (X : Mat ((E × A) × (F × B))) :
    callLin (transposeBobChoi W) (transposeBob X) = transposeBob (callLin W X) := by
  ext ⟨⟨e,c⟩,⟨f,d⟩⟩ ⟨⟨e',c'⟩,⟨f',d'⟩⟩
  simp only [callLin, LinearMap.coe_mk, AddHom.coe_mk, memoryCall, fromChoi, transposeBob, transposeBobChoi,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  let term (a' : A) (b b' : B) :=
    X ((e,a),(f',b')) ((e',a'),(f,b)) * W ((a,b'),(c,d')) ((a',b),(c',d))
  change (∑ b, ∑ a', ∑ b', term a' b b') = ∑ b, ∑ a', ∑ b', term a' b' b
  rw [Finset.sum_comm (f := fun b a' => ∑ b', term a' b b'),
    Finset.sum_comm (f := fun b a' => ∑ b', term a' b' b)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  exact Finset.sum_comm (f := term a')

private lemma callLin_pptBand {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {V W : Mat ((A × B) × (C × D))}
    (hplus : (transposeBobChoi (W + V)).PosSemidef)
    (hminus : (transposeBobChoi (W - V)).PosSemidef)
    {X Y : Mat ((E × A) × (F × B))} (hXY : Band true X Y) :
    Band true (callLin V X) (callLin W Y) := by
  have he : Band false (transposeBob X) (transposeBob Y) := hXY
  have h := callLin_band (V := transposeBobChoi V) (W := transposeBobChoi W) hplus hminus he
  rw [choi_transpose_call, choi_transpose_call] at h
  exact h

private lemma local_tensor_band {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ppt : Bool) {E : Superop A C} {F : Superop B D} (hE : IsChannel E) (hF : IsChannel F)
    {X Y : Mat (A × B)} (hXY : Band ppt X Y) :
    Band ppt (tensorAction E F X) (tensorAction E F Y) := by
  obtain ⟨m,L,_,hL⟩ := hE
  obtain ⟨l,K,_,hK⟩ := hF
  rw [show E = krausApply L from funext hL, show F = krausApply K from funext hK,
    kraus_tensor_eval, kraus_tensor_eval]
  unfold Band
  rw [← kraus_apply_add, ← kraus_apply_sub]
  cases ppt
  · exact ⟨kraus_apply_psd _ hXY.1, kraus_apply_psd _ hXY.2⟩
  · exact ⟨localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.1,
      localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.2⟩

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private lemma initial_ppt (hP : P.Valid) (msg : Fin M) :
    (transposeBob (P.state msg 0)).PosSemidef := by
  have hE := (density_map hP.2.1 (density_single msg)).1
  exact hE.kronecker hP.2.2.1.1.transpose

private lemma run_band (hP : P.Valid) (ppt : Bool)
    {V W : Mat ((Fin a × Fin b) × (Fin c × Fin d))}
    (hplus : (if ppt then transposeBobChoi (W + V) else W + V).PosSemidef)
    (hminus : (if ppt then transposeBobChoi (W - V) else W - V).PosSemidef)
    (msg : Fin M) (j : ℕ) (hj : j ≤ n) :
    Band ppt (run P (fromChoi V) msg j) (run P (fromChoi W) msg j) := by
  induction j with
  | zero =>
    change Band ppt (P.state msg 0) (P.state msg 0)
    constructor
    · cases ppt
      · exact (run_initial_density P hP msg).1.add (run_initial_density P hP msg).1
      · exact (initial_ppt P hP msg).add (initial_ppt P hP msg)
    · change Cone ppt (P.state msg 0 - P.state msg 0)
      rw [sub_self]
      cases ppt <;> exact Matrix.PosSemidef.zero
  | succ j ih =>
    have hstate := ih (by omega)
    have hstep : Band ppt (callLin V (run P (fromChoi V) msg j))
        (callLin W (run P (fromChoi W) msg j)) := by
      cases ppt
      · exact callLin_band hplus hminus hstate
      · exact callLin_pptBand hplus hminus hstate
    obtain ⟨_, hAl, hBo⟩ := hP.2.2.2.2 j (by omega)
    exact local_tensor_band ppt (as_channel hAl) (as_channel hBo) hstep

private lemma comparison_decoded_le (hP : P.Valid)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    {S V : Mat ((Fin a × Fin b) × (Fin c × Fin d))} (h : BetaFeasible L S V)
    (msg : Fin M) : (decoder P (run P (fromChoi S) msg n) msg msg).re ≥
      (decoder P (run P L msg n) msg msg).re := by
  have hv := (run_band P hP true h.2.2.1 h.2.2.2.1 msg n le_rfl).2
  have hs := (run_band P hP false h.2.2.2.2.1 h.2.2.2.2.2.1 msg n le_rfl).2
  have hconvert (dec : DecidableEq (Fin a × Fin b)) :
      fromChoi (@choi _ _ dec L) = L := by
    rw [show dec = Classical.decEq _ from Subsingleton.elim _ _]
    exact fromChoi_cp_eq hL
  rw [hconvert] at hv
  have h1 := discardAlice_psd_of_ppt hv
  change (run P (fromChoi S) msg n - run P (fromChoi V) msg n).PosSemidef at hs
  have h2 := channel_psd (as_channel discardAlice_channel) hs
  let D : Superop (Fin (P.mb n) × Fin b) (Fin M) := P.decode
  have hD : IsChannel D := hP.2.2.2.1
  have h3 := (channel_psd hD h1).diag_nonneg (i := msg)
  have h4 := (channel_psd hD h2).diag_nonneg (i := msg)
  have hsub (X Y : Mat (Fin (P.mb n) × Fin b)) : D (X - Y) = D X - D Y :=
    channel_sub (as_channel hD) Y X
  rw [discardAlice_sub, hsub, Matrix.sub_apply] at h3 h4
  exact (Complex.re_le_re (sub_nonneg.mp h3)).trans (Complex.re_le_re (sub_nonneg.mp h4))

end Code

section Marginal

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [Fintype E] [Fintype F]

private def bobChoi (S : Mat ((A × B) × (C × D))) : Mat (B × D) :=
  fun p q => (Fintype.card A : ℂ)⁻¹ * ∑ a : A, ∑ c : C, S ((a,p.1),(c,p.2)) ((a,q.1),(c,q.2))

private lemma bob_call (S : Mat ((A × B) × (C × D))) (hS : ChoiNS S)
    (X : Mat ((E × A) × (F × B))) :
    discardAlice (callLin S X) = idTensorSuperop (fromChoi (bobChoi S)) (discardAlice X) := by
  ext ⟨f,d⟩ ⟨f',d'⟩
  simp only [discardAlice, callLin, LinearMap.coe_mk, AddHom.coe_mk,
    memoryCall, fromChoi, idTensorSuperop, Matrix.of_apply, Fintype.sum_prod_type]
  let term (e : E) (a a' : A) (b b' : B) (c : C) :=
    X ((e,a),(f,b)) ((e,a'),(f',b')) * S ((a,b),(c,d)) ((a',b'),(c,d'))
  change (∑ e, ∑ c, ∑ a, ∑ b, ∑ a', ∑ b', term e a a' b b' c) = _
  have horder (e : E) : (∑ c, ∑ a, ∑ b, ∑ a', ∑ b', term e a a' b b' c) =
      ∑ b, ∑ b', ∑ a, ∑ a', ∑ c, term e a a' b b' c := by
    rw [Finset.sum_comm (f := fun c a => ∑ b, ∑ a', ∑ b', term e a a' b b' c)]
    simp_rw [Finset.sum_comm (f := fun c b => ∑ a', ∑ b', term e _ a' b b' c)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.sum_comm (f := fun c a' => ∑ b', term e _ a' b b' c),
      Finset.sum_comm (f := fun c b' => term e _ _ b b' c),
      Finset.sum_comm (f := fun a' b' => ∑ c, term e _ a' b b' c)]
    exact Finset.sum_comm
  simp_rw [horder]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm (a' : A) : (∑ c, term e a a' b b' c) =
      if a = a' then X ((e,a),(f,b)) ((e,a),(f',b')) * bobChoi S (b,d) (b',d') else 0 := by
    simp only [term, ← Finset.mul_sum, hS a a' b b' d d', bobChoi]
    split
    · next h => subst a'; simp [mul_assoc]
    · simp
  simp [hterm, Finset.sum_ite_eq']

end Marginal

private lemma feasible_S_psd {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {L : Superop (A × B) (C × D)} {S V : Mat ((A × B) × (C × D))}
    (h : BetaFeasible L S V) : S.PosSemidef := by
  have hp := half_psd (h.2.2.2.2.1.add h.2.2.2.2.2.1)
  convert hp using 1
  module

private lemma trace_callLin {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] (S : Mat ((A × B) × (C × D))) (X : Mat ((E × A) × (F × B))) :
    (callLin S X).trace = ∑ e : E, ∑ f : F,
      (((traceOutput S)ᵀ) * (Matrix.of fun p q : A × B => X ((e,p.1),(f,p.2)) ((e,q.1),(f,q.2)))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, callLin, LinearMap.coe_mk,
    AddHom.coe_mk, memoryCall, fromChoi, traceOutput, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  let t (e : E) (f : F) (c : C) (d : D) (a a' : A) (b b' : B) :=
    X ((e,a),(f,b)) ((e,a'),(f,b')) * S ((a,b),(c,d)) ((a',b'),(c,d))
  have he (e : E) : (∑ c, ∑ f, ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b') =
      ∑ f, ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, t e f c d a a' b b' := by
    rw [Finset.sum_comm (f := fun c f => ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b')]
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = ∑ p : (C × D), ∑ q : (A × B) × (A × B),
          t e f p.1 p.2 q.1.1 q.2.1 q.1.2 q.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  change (∑ e, ∑ c, ∑ f, ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b') = _
  simp_rw [he]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  symm
  calc
    _ = ∑ p : A × B, ∑ q : A × B, ∑ z : C × D, t e f z.1 z.2 q.1 p.1 q.2 p.2 := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul, t]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
    _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private lemma trace_call_bound {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {S : Mat ((A × B) × (C × D))} (hS : S.PosSemidef)
    {X : Mat ((E × A) × (F × B))} (hX : X.PosSemidef) :
    (callLin S X).trace.re ≤ specNorm (traceOutput S) * X.trace.re := by
  let T := traceOutput S
  have hT : T.PosSemidef := by
    have hEq : T = ∑ o : C × D, S.submatrix (fun i => (i,o)) (fun i => (i,o)) := by
      ext i j
      simp [T, traceOutput, Matrix.sum_apply]
    change T.PosSemidef
    rw [hEq]
    exact Matrix.posSemidef_sum _ (fun o _ => hS.submatrix _)
  letI : DecidableEq (A × B) := Classical.decEq _
  have hTle := hT.1.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hTle
  have hTtle : ((specNorm T : ℝ) • (1 : Mat (A × B)) - Tᵀ).PosSemidef := by
    have h := (Matrix.le_iff.mp hTle).transpose
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at h
    have hn : ‖T‖ = specNorm T := by unfold specNorm; congr 1
    simpa only [hn] using h
  let W (e : E) (f : F) : Mat (A × B) := Matrix.of fun p q => X ((e,p.1),(f,p.2)) ((e,q.1),(f,q.2))
  have hW (e : E) (f : F) : (W e f).PosSemidef := hX.submatrix _
  have htrace : X.trace = ∑ e, ∑ f, (W e f).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, W, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [trace_callLin S X, htrace]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
  have hx := trace_pair_nonneg hTtle (hW e f)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hx
  exact hx

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)
variable {S : Mat ((Fin a × Fin b) × (Fin c × Fin d))}

private lemma shadow_bob_independent (hP : P.Valid) (hS : ChoiNS S) (m m' : Fin M) (j : ℕ) (hj : j ≤ n) :
    discardAlice (run P (fromChoi S) m j) = discardAlice (run P (fromChoi S) m' j) := by
  induction j with
  | zero =>
    have h (i : Fin M) : discardAlice (run P (fromChoi S) i 0) = P.bobInitial := by
      have htr := (density_map hP.2.1 (density_single i)).2
      ext p q
      let Y : Mat (Fin (P.ma 0) × Fin a) := P.encode (single i i 1)
      change (∑ x, Y x x * P.bobInitial p q) = P.bobInitial p q
      rw [← Finset.sum_mul, show (∑ x, Y x x) = 1 from htr, one_mul]
    rw [h m, h m']
  | succ j ih =>
    obtain ⟨_,hAl,hBo⟩ := hP.2.2.2.2 j (by omega)
    let A : Superop (Fin (P.ma j) × Fin c) (Fin (P.ma (j+1)) × Fin a) := P.alice j
    let B : Superop (Fin (P.mb j) × Fin d) (Fin (P.mb (j+1)) × Fin b) := P.bob j
    change discardAlice (tensorAction A B (callLin S (run P (fromChoi S) m j))) =
      discardAlice (tensorAction A B (callLin S (run P (fromChoi S) m' j)))
    have hA : IsChannel A := hAl
    have hB : IsChannel B := hBo
    rw [local_tensor_bob_marginal A B (as_channel hA) (as_channel hB),
      local_tensor_bob_marginal A B (as_channel hA) (as_channel hB), bob_call S hS, bob_call S hS,
      ih (by omega)]

private lemma shadow_trace_bound (hP : P.Valid) (hS : S.PosSemidef) (m : Fin M) (j : ℕ) (hj : j ≤ n) :
    (run P (fromChoi S) m j).PosSemidef ∧ (run P (fromChoi S) m j).trace.re ≤ (specNorm (traceOutput S)) ^ j := by
  induction j with
  | zero =>
    have h := run_initial_density P hP m
    exact ⟨h.1, by change (P.state m 0).trace.re ≤ _; simp [h.2]⟩
  | succ j ih =>
    obtain ⟨hX, ht⟩ := ih (by omega)
    let X := run P (fromChoi S) m j
    have hlocal := stepLocal_channel P hP (show j < n by omega)
    have hpsd := callLin_positive hS hX
    change (stepLocal P j (callLin S X)).PosSemidef ∧
      (stepLocal P j (callLin S X)).trace.re ≤ (specNorm (traceOutput S)) ^ (j + 1)
    refine ⟨channel_psd hlocal hpsd, ?_⟩
    rw [channel_trace hlocal, pow_succ']
    exact (trace_call_bound hS hX).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private lemma decoded_comp_score (hP : P.Valid) {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    {V : Mat ((Fin a × Fin b) × (Fin c × Fin d))} (h : BetaFeasible L S V) (m : Fin M) :
    (∑ i, (decoder P (run P L i n) i i).re) ≤ (specNorm (traceOutput S)) ^ n := by
  calc
    _ ≤ ∑ i, (decoder P (run P (fromChoi S) i n) i i).re :=
      Finset.sum_le_sum (fun i _ => comparison_decoded_le P hP hL h i)
    _ = (decoder P (run P (fromChoi S) m n)).trace.re := by
      simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply]
      apply Finset.sum_congr rfl
      intro i _
      let D : Superop (Fin (P.mb n) × Fin b) (Fin M) := P.decode
      exact congrArg (fun X => (D X i i).re) (shadow_bob_independent P hP h.2.2.2.2.2.2 i m n le_rfl)
    _ ≤ _ := by
      rw [channel_trace (decoder_channel P hP)]
      exact (shadow_trace_bound P hP (feasible_S_psd h) m n le_rfl).2

end Code

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private lemma beta_score (hP : P.Valid) (hM : 0 < M)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hbeta : bipartiteBeta L ≤ 1) :
    ∑ i, (decoder P (run P L i n) i i).re ≤ 1 := by
  let m : Fin M := ⟨0,hM⟩
  let score := ∑ i, (decoder P (run P L i n) i i).re
  have hbound (t : ℝ) (ht : 1 < t) : score ≤ t ^ n := by
    have hInf : bipartiteBeta L < (t : EReal) := hbeta.trans_lt (by exact_mod_cast ht)
    obtain ⟨r,hr,hlt⟩ := sInf_lt_iff.mp hInf
    obtain ⟨S,V,hSV,rfl⟩ := hr
    have hn : 0 ≤ specNorm (traceOutput S) := by unfold specNorm; exact norm_nonneg _
    have hrr : specNorm (traceOutput S) ≤ t := EReal.coe_le_coe_iff.mp hlt.le
    exact (decoded_comp_score P hP hL hSV m).trans (pow_le_pow_left₀ hn hrr _)
  have hlim : Filter.Tendsto (fun t : ℝ => t ^ n) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ n) 1 := (continuous_id.pow n).continuousAt
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 1)
  exact ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin hbound)

private lemma cq_comparison_score (hP : P.Valid) (hM : 0 < M)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hbeta : bipartiteBeta L ≤ 1) :
    effectProb comparator (classicalEnsemble (uniform M) (fun i => decoder P (run P L i n))) ≤ (M : ℝ)⁻¹ := by
  rw [effect_ensemble]
  simp only [uniform, ← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (beta_score P hP hM hL hbeta)
    (inv_nonneg.mpr (Nat.cast_nonneg M) : 0 ≤ (M : ℝ)⁻¹)

end Code

end BicovariantConverse

section BipartiteTeleportation

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms BicovariantTools
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace BicovariantConverse

set_option maxHeartbeats 1200000

attribute [local instance] Classical.propDecidable Classical.decEq

private def productUnitary {A B : Type} [Fintype A] [Fintype B]
    (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) :
    @unitaryGroup (A × B) (Classical.decEq _) _ ℂ _ _ :=
  ⟨(U : Mat A) ⊗ₖ (V : Mat B), by
    have h := Matrix.kronecker_mem_unitary U.property V.property
    change (U : Mat A) ⊗ₖ (V : Mat B) ∈ @unitaryGroup (A × B) _ _ ℂ _ _ at h
    exact (congrArg (fun dec => (U : Mat A) ⊗ₖ (V : Mat B) ∈
      @unitaryGroup (A × B) dec _ ℂ _ _) (Subsingleton.elim _ _)) ▸ h⟩

private lemma unitary_kraus {A : Type} [Fintype A] (U : unitaryGroup A ℂ) :
    unitaryChannel U = krausApply (fun _ : Fin 1 => (U : Mat A)) := by
  funext X
  simp [unitaryChannel, conjSuperop, krausApply]

private lemma unitary_isChannel {A : Type} [Fintype A] (U : unitaryGroup A ℂ) :
    IsChannel (unitaryChannel U) := by
  rw [unitary_kraus]
  apply uniform_kraus_channel
  rw [Fin.sum_univ_one]
  exact Unitary.coe_star_mul_self U

private lemma tensor_unitary {A B : Type} [Fintype A] [Fintype B]
    (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) :
    tensorAction (unitaryChannel U) (unitaryChannel V) = unitaryChannel (productUnitary U V) := by
  funext X
  rw [unitary_kraus U, unitary_kraus V, unitary_kraus (productUnitary U V), kraus_tensor_eval]
  simp only [krausApply, Fintype.sum_prod_type, Fin.sum_univ_one, productUnitary]

private lemma productDesign {G H A B : Type} [Fintype G] [Fintype H] [Fintype A] [Fintype B]
    (U : G → unitaryGroup A ℂ) (V : H → unitaryGroup B ℂ)
    (hU : OneDesign U) (hV : OneDesign V) :
    OneDesign (fun gh : G × H => productUnitary (U gh.1) (V gh.2)) := by
  intro X
  ext p q
  simp only [← tensor_unitary, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, tensorAction,
    Fintype.card_prod, Nat.cast_mul, _root_.mul_inv_rev, Fintype.sum_prod_type]
  let f (g : G) (h : H) (i j : A) (k l : B) : ℂ := X (i,k) (j,l) *
    unitaryChannel (U g) (Matrix.single i j 1) p.1 q.1 *
    unitaryChannel (V h) (Matrix.single k l 1) p.2 q.2
  change ((Fintype.card H : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
    (∑ g, ∑ h, ∑ i, ∑ j, ∑ k, ∑ l, f g h i j k l) = _
  let e : G × (H × (A × (A × (B × B)))) ≃ A × (A × (B × (B × (G × H)))) :=
    { toFun := fun ⟨g,h,i,j,k,l⟩ => (i,j,k,l,g,h)
      invFun := fun ⟨i,j,k,l,g,h⟩ => (g,h,i,j,k,l)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs : (∑ g, ∑ h, ∑ i, ∑ j, ∑ k, ∑ l, f g h i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ g, ∑ h, f g h i j k l := by
    simpa only [Fintype.sum_prod_type] using
      (Fintype.sum_equiv e (fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (fun ⟨i,j,k,l,g,h⟩ => f g h i j k l) (fun _ => rfl))
  have havg (i j : A) (k l : B) :
      ((Fintype.card H : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) * (∑ g, ∑ h, f g h i j k l) =
      X (i,k) (j,l) *
        (if i = j ∧ p.1 = q.1 then (Fintype.card A : ℂ)⁻¹ else 0) *
        (if k = l ∧ p.2 = q.2 then (Fintype.card B : ℂ)⁻¹ else 0) := by
    simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
    have hg := design_entries U hU i j p.1 q.1
    have hh := design_entries V hV k l p.2 q.2
    simp only [unitaryChannel_single]
    convert congrArg₂ (fun x y : ℂ => X (i,k) (j,l) * x * y) hg hh using 1 <;> ring
  rw [hs]
  simp only [Finset.mul_sum, havg]
  rcases p with ⟨a,b⟩
  rcases q with ⟨a',b'⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [ha, hb, Matrix.one_apply, Prod.ext_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Fintype.sum_prod_type, Matrix.trace, Matrix.diag, mul_assoc, mul_comm, mul_left_comm, ← Finset.mul_sum]

private def rotated {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) (W : unitaryGroup C ℂ) (Y : unitaryGroup D ℂ)
    (M : Superop (A × B) (C × D)) : Superop (A × B) (C × D) :=
  tensorAction (unitaryChannel W⁻¹) (unitaryChannel Y⁻¹) ∘ M ∘
    tensorAction (unitaryChannel U) (unitaryChannel V)

private lemma rotated_eval {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) (W : unitaryGroup C ℂ) (Y : unitaryGroup D ℂ)
    (M : Superop (A × B) (C × D)) (X : Mat (A × B)) :
    rotated U V W Y M X = conjSuperop ((productUnitary W Y : Mat (C × D))ᴴ)
      (M (unitaryChannel (productUnitary U V) X)) := by
  unfold rotated
  rw [tensor_unitary, tensor_unitary]
  simp only [Function.comp_apply, unitaryChannel, productUnitary, Matrix.conjTranspose_kronecker,
    Unitary.coe_inv, Matrix.star_eq_conjTranspose]
  rfl

private lemma rotated_exact {G H A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : G → unitaryGroup A ℂ) (V : H → unitaryGroup B ℂ)
    (W : G × H → unitaryGroup C ℂ) (Y : G × H → unitaryGroup D ℂ)
    {N : Superop (A × B) (C × D)} (hcov : BiCovariant U V W Y N) (gh : G × H) :
    rotated (U gh.1) (V gh.2) (W gh) (Y gh) N = N := by
  funext X
  rw [rotated_eval, ← tensor_unitary, hcov, tensor_unitary]
  rcases gh with ⟨g,h⟩
  let Q := productUnitary (W (g,h)) (Y (g,h))
  simp only [unitaryChannel, conjSuperop, Matrix.conjTranspose_conjTranspose]
  change (Q : Mat (C × D))ᴴ * ((Q : Mat (C × D)) * N X * (Q : Mat (C × D))ᴴ) *
    (Q : Mat (C × D)) = N X
  let R : Mat (C × D) := Q
  have hQ : Rᴴ * R = 1 := by
    letI : DecidableEq (C × D) := Classical.decEq _
    have h : Rᴴ * R = (1 : Mat (C × D)) := Unitary.coe_star_mul_self Q
    convert h using 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc
    Rᴴ * (R * N X * Rᴴ) * R = (Rᴴ * R) * N X * (Rᴴ * R) := by simp only [Matrix.mul_assoc]
    _ = N X := by rw [hQ, Matrix.one_mul, Matrix.mul_one]

private def averageMap {K I J : Type} [Fintype K] (F : K → Superop I J) : Superop I J :=
  fun X => (Fintype.card K : ℂ)⁻¹ • ∑ k, F k X

private lemma averageMap_const {K I J : Type} [Fintype K] [Nonempty K] (F : Superop I J) :
    averageMap (fun _ : K => F) = F := by
  have hK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext X
  simp only [averageMap, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK, one_smul]


section Comparators

open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private lemma cp_comp {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {F : Superop I J} {E : Superop J K} (hE : CP E) (hF : CP F) : CP (E ∘ F) := by
  obtain ⟨m,L,hL⟩ := hE
  obtain ⟨n,K,hK⟩ := hF
  let e := (Fintype.equivFin (Fin m × Fin n)).symm
  refine ⟨_, fun k => L (e k).1 * K (e k).2, fun X => ?_⟩
  simp only [Function.comp_apply, hL, hK, kraus_composition]
  exact (e.sum_comp _).symm

private lemma choi_psd {I J : Type} [Fintype I] [Fintype J]
    {F : Superop I J} (hF : CP F) : (choi F).PosSemidef := by
  obtain ⟨k,K,hK⟩ := hF
  rw [show F = krausApply K from funext hK, choi_kraus]
  exact Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)

private lemma cp_mixture {I J : Type} [Fintype I] [Fintype J]
    {E F : Superop I J} (hE : CP E) (hF : CP F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CP (fun X => (a : ℂ) • E X + (b : ℂ) • F X) := by
  have h : (a • choi E + b • choi F).PosSemidef := ((choi_psd hE).smul ha).add ((choi_psd hF).smul hb)
  convert fromChoi_positive h using 1
  funext X
  rw [← congrFun (fromChoi_cp_eq hE) X, ← congrFun (fromChoi_cp_eq hF) X]
  ext u v
  simp only [fromChoi, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum,
    Finset.sum_add_distrib, mul_add]
  simp_rw [mul_comm (a : ℂ), mul_comm (b : ℂ), ← mul_assoc]

private lemma logExt_le_zero_iff (x : EReal) : logExt x ≤ 0 ↔ x ≤ 1 := by
  by_cases ht : x = ⊤
  · simp [ht, logExt, ← EReal.coe_one]
  by_cases hp : x ≤ 0
  · simp [logExt, ht, hp, hp.trans (by norm_num : (0 : EReal) ≤ 1)]
  have hbot : x ≠ ⊥ := ne_bot_of_gt (lt_of_not_ge hp)
  rw [logExt, if_neg ht, if_neg hp, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    Real.logb_nonpos_iff (by norm_num : 1 < (2 : ℝ))]
  · conv_rhs => rw [← EReal.coe_toReal ht hbot, ← EReal.coe_one, EReal.coe_le_coe_iff]
  · exact EReal.coe_lt_coe_iff.mp (by rw [EReal.coe_zero, EReal.coe_toReal ht hbot]; exact lt_of_not_ge hp)

variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

private lemma rotated_feasible
    (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) (W : unitaryGroup C ℂ) (Y : unitaryGroup D ℂ)
    {M : Superop (A × B) (C × D)} (hM : CP M) (hb : bipartiteBeta M ≤ 1) :
    CP (rotated U V W Y M) ∧ bipartiteBeta (rotated U V W Y M) ≤ 1 := by
  have localCP {I J : Type} [Fintype I] [Fintype J]
      (S : unitaryGroup I ℂ) (T : unitaryGroup J ℂ) : CP (tensorAction (unitaryChannel S) (unitaryChannel T)) :=
    channel_cp (as_channel (by rw [tensor_unitary]; exact unitary_isChannel _))
  refine ⟨cp_comp (localCP W⁻¹ Y⁻¹) (cp_comp hM (localCP U V)), ?_⟩
  apply (logExt_le_zero_iff _).mp
  change cBeta (rotated U V W Y M) ≤ 0
  unfold rotated
  rw [cBeta_localUnitary M hM U V W⁻¹ Y⁻¹]
  exact (logExt_le_zero_iff _).mpr hb

private lemma comparatorSet_convex :
    Convex ℝ {M : Superop (A × B) (C × D) | CP M ∧ bipartiteBeta M ≤ 1} := by
  intro F hF L hL a b ha hb hab
  change CP F ∧ bipartiteBeta F ≤ 1 at hF
  change CP L ∧ bipartiteBeta L ≤ 1 at hL
  have he : b = 1 - a := by linarith
  have h1 : a ≤ 1 := by linarith
  have hEq : a • F + b • L = fun X => (a : ℂ) • F X + (b : ℂ) • L X := by
    funext X
    ext i j
    rfl
  rw [Set.mem_ofPred_eq, hEq]
  refine ⟨cp_mixture hF.1 hL.1 ha hb, ?_⟩
  have h := beta_convex L F hL.1 hF.1 a ⟨ha, h1⟩
  rw [← he] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hF.2 (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left hL.2 (by exact_mod_cast hb))).trans ?_)
  rw [mul_one, mul_one, ← EReal.coe_add, hab, EReal.coe_one]

private lemma average_feasible {K : Type} [Fintype K] [Nonempty K]
    (F : K → Superop (A × B) (C × D))
    (hF : ∀ k, CP (F k) ∧ bipartiteBeta (F k) ≤ 1) :
    CP (averageMap F) ∧ bipartiteBeta (averageMap F) ≤ 1 := by
  have hsum : ∑ _ : K, (Fintype.card K : ℝ)⁻¹ = 1 := by
    simp [show (Fintype.card K : ℝ) ≠ 0 by positivity]
  have h := (comparatorSet_convex (A := A) (B := B) (C := C) (D := D)).sum_mem
    (t := Finset.univ) (w := fun _ : K => (Fintype.card K : ℝ)⁻¹)
    (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hsum (fun i _ => hF i)
  have he : (∑ i : K, (Fintype.card K : ℝ)⁻¹ • F i) = averageMap F := by
    funext X
    ext u v
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul, averageMap,
      Finset.mul_sum]
  rw [he] at h
  exact h

end Comparators

end BicovariantConverse
end BipartiteTeleportation

section Protocol

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate Topology
open Matrix QAlgorithms BicovariantTools
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded)

namespace BicovariantConverse

attribute [local instance] Classical.propDecidable Classical.decEq

set_option maxHeartbeats 1400000

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)
variable {K : Type} [Fintype K]
variable (U : K → @unitaryGroup (Fin a × Fin b) (Classical.decEq _) _ ℂ _ _)
variable (V : K → @unitaryGroup (Fin c × Fin d) (Classical.decEq _) _ ℂ _ _)

private abbrev Resource (a b c d : ℕ) := (Fin a × Fin b) × (Fin c × Fin d)
private abbrev Reference (j : ℕ) := Fin M × (Fin (P.ma j) × Fin (P.mb j))

private def regroup {R A B E F : Type} : R × ((E × A) × (F × B)) ≃ (R × (E × F)) × (A × B) :=
  { toFun := fun ⟨r,(e,a),f,b⟩ => ((r,e,f),a,b)
    invFun := fun ⟨(r,e,f),a,b⟩ => (r,(e,a),f,b)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def simStep (j : ℕ) :
    Superop ((Fin M × Input P j) × Resource a b c d) (Fin M × Input P (j+1)) :=
  fun X => idTensorSuperop (stepLocal P j)
    ((krausApply (withReference (R := Reference P j) U V)
      (X.submatrix (Equiv.prodCongr regroup.symm (Equiv.refl _))
        (Equiv.prodCongr regroup.symm (Equiv.refl _)))).submatrix regroup regroup)

private lemma simStep_channel [Nonempty K] [Nonempty (Fin a × Fin b)] (hU : OneDesign U)
    (hP : P.Valid) (j : ℕ) (hj : j < n) : IsChannel (simStep P U V j) := by
  let e : ((Reference P j × (Fin a × Fin b)) × Resource a b c d) ≃
      ((Fin M × Input P j) × Resource a b c d) := Equiv.prodCongr regroup.symm (Equiv.refl _)
  have hpre := reindex_channel e
  have hcall := teleport_channel (R := Reference P j) U hU V
  have hpost := reindex_channel (regroup (R := Fin M) (A := Fin c) (B := Fin d)
    (E := Fin (P.ma j)) (F := Fin (P.mb j)))
  have hend := extend_channel (K := Fin M) (stepLocal_channel P hP hj)
  have h1 := channel_composition (as_channel hpre) (as_channel hcall)
  have h2 := channel_composition (as_channel h1) (as_channel hpost)
  have h3 := channel_composition (as_channel h2) (as_channel hend)
  exact as_channel h3

private lemma simStep_resource [Nonempty (Fin a × Fin b)] (j : ℕ)
    {L F : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    (hF : ∀ X, F X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U k) X)))
    (X : Mat (Fin M × Input P j)) :
    simStep P U V j (X ⊗ₖ choiResource L) =
      idTensorSuperop (stepLocal P j) (idTensorSuperop (memoryCall F) X) := by
  change idTensorSuperop (stepLocal P j)
    ((krausApply (withReference (R := Reference P j) U V)
      (X.submatrix regroup.symm regroup.symm ⊗ₖ choiResource L)).submatrix regroup regroup) = _
  rw [teleport_apply U V L hL]
  have hf : (fun A => (Fintype.card K : ℂ)⁻¹ •
    ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U k) A))) = F :=
    (funext hF).symm
  rw [hf]
  rfl

private lemma extend_cp {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {F : Superop I J} (hF : CP F) : CP (idTensorSuperop (R := R) F) := by
  obtain ⟨k,K,hK⟩ := hF
  have h : F = krausApply K := funext hK
  rw [h]
  refine ⟨k, fun i => (1 : Mat R) ⊗ₖ K i, fun X => ?_⟩
  ext ⟨r,p⟩ ⟨s,q⟩
  simp [idTensorSuperop, krausApply, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ),
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma reindex_cp {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I) :
    CP (fun X : Mat I => X.submatrix e e) := channel_cp (as_channel (reindex_channel e))

private lemma memoryCall_cp {A B C D E F : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    {L : Superop (A × B) (C × D)} (hL : CP L) : CP (memoryCall (E := E) (F := F) L) := by
  let e := Equiv.prodProdProdComm E A F B
  let f := Equiv.prodProdProdComm E C F D
  exact cp_comp (reindex_cp f) (cp_comp (extend_cp (R := E × F) hL) (reindex_cp e.symm))

private def cqRun (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (j : ℕ) :
    Mat (Fin M × Input P j) := classicalEnsemble (uniform M) (fun m => run P L m j)

private lemma cqRun_zero (L : Superop (Fin a × Fin b) (Fin c × Fin d)) : cqRun P L 0 = cqRun P N 0 := rfl

private lemma cqRun_succ [Nonempty (Fin a × Fin b)] (hP : P.Valid) {j : ℕ} (hj : j < n)
    {L F : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hCP : CP F)
    (hF : ∀ X, F X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U k) X))) :
    cqRun P F (j+1) = simStep P U V j (cqRun P F j ⊗ₖ choiResource L) := by
  rw [simStep_resource P U V j hL hF]
  unfold cqRun
  rw [idTensor_ensemble (memoryCall_cp hCP), idTensor_ensemble (channel_cp (as_channel (stepLocal_channel P hP hj)))]
  congr 1

private lemma cqRun_density (hP : P.Valid) (hM : 0 < M) (j : ℕ) (hj : j ≤ n) :
    IsDensityMatrix (cqRun P N j) := by
  refine ⟨classicalEnsemble_psd (fun _ => by dsimp [uniform]; positivity)
    (fun m => (run_density P hP m j hj).1), ?_⟩
  exact (classicalEnsemble_trace (fun m => (run_density P hP m j hj).2)).trans (by
    simpa only [uniform, Complex.ofReal_inv, Complex.ofReal_natCast] using uniform_sum hM)

private lemma cqRun_decode (hP : P.Valid) (L : Superop (Fin a × Fin b) (Fin c × Fin d)) :
    idTensorSuperop (decoder P) (cqRun P L n) =
      classicalEnsemble (uniform M) (fun i => decoder P (run P L i n)) :=
  idTensor_ensemble (channel_cp (as_channel (decoder_channel P hP))) _ _

end Code

end BicovariantConverse
end Protocol

section SingleLetterConverse

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms BicovariantTools
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded)

namespace BicovariantConverse

attribute [local instance] Classical.propDecidable Classical.decEq

set_option maxHeartbeats 1800000

private lemma resource_le_channelD {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    {N L : Superop I J} (hN : IsChannel N) (hL : CP L) {alpha : ℝ} (ha : 1 < alpha) :
    simD alpha (choiResource N) (choiResource L) ≤ channelD (sandwichedD alpha) N L := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f := Equiv.prodCongr e (Equiv.refl I)
  let k := Equiv.prodCongr e (Equiv.refl J)
  let rho := (entangledPhi I).submatrix f f
  have hρ : IsDensityMatrix rho := ⟨(phi_density (A := I)).1.submatrix f,
    (reindex_trace f).trans (phi_density (A := I)).2⟩
  have houtput (F : Superop I J) (hF : CP F) :
      (idTensorSuperop F rho).submatrix k.symm k.symm = choiResource F := by
    rw [← idTensor_phi hF]
    ext ⟨i,p⟩ ⟨j,q⟩
    change F (Matrix.of fun x y => entangledPhi I (e (e.symm i), x) (e (e.symm j), y)) p q =
      F (Matrix.of fun x y => entangledPhi I (i,x) (j,y)) p q
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have hρ' : IsDensityMatrix (idTensorSuperop N rho) :=
    density_map (extend_channel (K := Fin (Fintype.card I)) hN) hρ
  have hY : (idTensorSuperop L rho).PosSemidef := by
    obtain ⟨m,K,hK⟩ := extend_cp (R := Fin (Fintype.card I)) hL
    rw [hK]
    exact kraus_apply_psd K hρ.1
  have h := sandwiched_channel_mono (as_channel (reindex_channel k.symm)) ha hρ' hY
  rw [houtput N (channel_cp hN), houtput L hL] at h
  have hm : simD alpha (choiResource N) (choiResource L) ≤
      simD alpha (idTensorSuperop N rho) (idTensorSuperop L rho) :=
    ((simD_eq _ _ _).le.trans h).trans (simD_eq _ _ _).symm.le
  refine hm.trans ?_
  let inp : {X : Mat (Fin (Fintype.card I) × I) // IsDensityMatrix X} := ⟨rho,hρ⟩
  unfold channelD
  refine le_trans ?_ (le_iSup _ (Fintype.card I))
  refine le_trans ?_ (le_iSup _ inp)
  exact (simD_eq _ _ _).le

private lemma simD_mono {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Superop I J} (hE : IsChannel E) {alpha : ℝ} (ha : 1 < alpha)
    {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    simD alpha (E X) (E Y) ≤ simD alpha X Y := by
  rw [simD_eq alpha (E X) (E Y), simD_eq alpha X Y]
  exact sandwiched_channel_mono hE ha hX hY

private lemma simD_tensor {I J : Type} [Fintype I] [Fintype J]
    {alpha : ℝ} (ha : 1 < alpha) {X Y : Mat I} {U V : Mat J}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hU : IsDensityMatrix U) (hV : V.PosSemidef)
    (hXY : SupportIncluded X Y) (hUV : SupportIncluded U V) :
    simD alpha (X ⊗ₖ U) (Y ⊗ₖ V) = simD alpha X Y + simD alpha U V := by
  rw [simD_eq alpha (X ⊗ₖ U) (Y ⊗ₖ V), simD_eq alpha X Y, simD_eq alpha U V]
  exact sandwichedD_kronecker_of_support ha hX hY hU hV hXY hUV

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable [Nonempty (Fin a)] [Nonempty (Fin b)] [Nonempty (Fin c)] [Nonempty (Fin d)]
variable (P : AdaptiveCode (Schedule N) n M)
variable {K : Type} [Fintype K] [Nonempty K]
variable (U : K → @unitaryGroup (Fin a × Fin b) (Classical.decEq _) _ ℂ _ _)
variable (V : K → @unitaryGroup (Fin c × Fin d) (Classical.decEq _) _ ℂ _ _)

private lemma protocol_information (hP : P.Valid) (hM : 0 < M) (hU : OneDesign U)
    {alpha : ℝ} (ha : 1 < alpha) {s : ℝ}
    {L F : Superop (Fin a × Fin b) (Fin c × Fin d)} (hN : CP N) (hL : CP L) (hCP : CP F)
    (hcov : ∀ X, N X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (N (unitaryChannel (U k) X)))
    (hF : ∀ X, F X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U k) X)))
    (hJ : IsDensityMatrix (choiResource N)) (hK : (choiResource L).PosSemidef)
    (hJK : SupportIncluded (choiResource N) (choiResource L))
    (hD : simD alpha (choiResource N) (choiResource L) = (s : EReal))
    (j : ℕ) (hj : j ≤ n) :
    (cqRun P F j).PosSemidef ∧ SupportIncluded (cqRun P N j) (cqRun P F j) ∧
      simD alpha (cqRun P N j) (cqRun P F j) ≤ ((((j : ℝ) * s : ℝ)) : EReal) := by
  induction j with
  | zero =>
    rw [cqRun_zero P F]
    have h := cqRun_density P hP hM 0 (Nat.zero_le _)
    refine ⟨h.1, le_rfl, ?_⟩
    have hzero : simD alpha (cqRun P N 0) (cqRun P N 0) = 0 := sandwiched_self ha h
    rw [hzero]
    simp
  | succ j ih =>
    have hj' : j < n := by omega
    obtain ⟨hY,hXY,hprev⟩ := ih hj'.le
    have hX := cqRun_density P hP hM j hj'.le
    let T := simStep P U V j
    have hT := simStep_channel P U V hU hP j hj'
    rw [cqRun_succ P U V hP hj' hN hN hcov, cqRun_succ P U V hP hj' hL hCP hF]
    let X := cqRun P N j ⊗ₖ choiResource N
    let Y := cqRun P F j ⊗ₖ choiResource L
    have hXX : IsDensityMatrix X := ⟨hX.1.kronecker hJ.1, by simp [X, trace_kronecker, hX.2, hJ.2]⟩
    have hYY : Y.PosSemidef := hY.kronecker hK
    have hsXY : SupportIncluded X Y := support_kronecker hY hK hXY hJK
    change (T Y).PosSemidef ∧ SupportIncluded (T X) (T Y) ∧ simD alpha (T X) (T Y) ≤ _
    refine ⟨channel_psd hT hYY, map_support (channel_cp (as_channel hT)) hXX.1 hYY hsXY, ?_⟩
    have hdpi : simD alpha (T X) (T Y) ≤ simD alpha X Y :=
      simD_mono (E := T) (as_channel hT) ha hXX hYY
    refine hdpi.trans ?_
    have hadd : simD alpha X Y = simD alpha (cqRun P N j) (cqRun P F j) +
        simD alpha (choiResource N) (choiResource L) :=
      simD_tensor ha hX hY hJ hK hXY hJK
    rw [hadd, hD]
    refine (add_le_add_left hprev _).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, Nat.cast_succ]
    ring_nf
    exact le_rfl

private lemma penalty_value {alpha epsilon : ℝ} (hepsilon : epsilon < 1) :
    penalty alpha epsilon = ((-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)) : ℝ) : EReal) := by
  unfold penalty logExt
  rw [if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast (show ¬ 1-epsilon ≤ 0 by linarith)),
    EReal.toReal_coe, ← EReal.coe_neg, ← EReal.coe_mul, mul_neg]


private lemma code_rate (hP : P.Valid) (hM : 0 < M) (hn : 0 < n) (hU : OneDesign U)
    {alpha epsilon : ℝ} (ha : 1 < alpha) (he : epsilon < 1)
    (herr : P.ErrorAtMost epsilon true)
    {L F : Superop (Fin a × Fin b) (Fin c × Fin d)}
    (hN : IsChannel N) (hL : CP L) (hCP : CP F) (hbeta : bipartiteBeta F ≤ 1)
    (hcov : ∀ X, N X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (N (unitaryChannel (U k) X)))
    (hF : ∀ X, F X = (Fintype.card K : ℂ)⁻¹ •
      ∑ k, conjSuperop ((V k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U k) X))) :
    ((Real.logb 2 M / n + (1 / (n : ℝ)) * (alpha/(alpha-1) * Real.logb 2 (1-epsilon)) : ℝ) : EReal) ≤
      channelD (sandwichedD alpha) N L := by
  have hJ := choiResource_density (as_channel hN)
  have hK := positive_resource hL
  refine le_trans ?_ (resource_le_channelD (as_channel hN) hL ha)
  by_cases hs : SupportIncluded (choiResource N) (choiResource L)
  · let s := Real.logb 2 (rawTrace alpha (choiResource N) (choiResource L)) / (alpha - 1)
    have hD : simD alpha (choiResource N) (choiResource L) = (s : EReal) :=
      (simD_eq _ _ _).trans (sandwichedD_of_support ha hJ hK hs).2
    obtain ⟨hY, _, hinfo⟩ := protocol_information P U V hP hM hU ha (channel_cp (as_channel hN)) hL hCP
      hcov hF hJ hK hs hD n le_rfl
    have hX := cqRun_density P hP hM n le_rfl
    let E := idTensorSuperop (R := Fin M) (decoder P)
    have hE : IsChannel E := by
      exact as_channel (extend_channel (K := Fin M) (as_channel (decoder_channel P hP)))
    let X := E (cqRun P N n)
    let Y := E (cqRun P F n)
    have hXp : IsDensityMatrix X := density_map hE hX
    have hYp : Y.PosSemidef := channel_psd hE hY
    have hp : 1 - epsilon ≤ effectProb comparator X := by
      change 1 - epsilon ≤ effectProb comparator (idTensorSuperop (decoder P) (cqRun P N n))
      rw [cqRun_decode P hP N]
      simp only [run_real]
      exact cq_success P hP hM herr
    have hq : effectProb comparator Y ≤ (M : ℝ)⁻¹ := by
      change effectProb comparator (idTensorSuperop (decoder P) (cqRun P F n)) ≤ _
      rw [cqRun_decode P hP F]
      exact cq_comparison_score P hP hM hCP hbeta
    have hp0 : 0 < 1 - epsilon := sub_pos.mpr he
    have hm := measured_lower_bound hXp hYp comparator_effect ha (hp0.trans_le hp) hq
    have hdpi : simD alpha X Y ≤ simD alpha (cqRun P N n) (cqRun P F n) :=
      simD_mono (E := E) (as_channel hE) ha hX hY
    have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ)) hp0 hp
    have hpen := mul_le_mul_of_nonneg_left hlog (show 0 ≤ alpha/(alpha-1) by positivity)
    have hlow : Real.logb 2 M + alpha/(alpha-1) * Real.logb 2 (1-epsilon) ≤ (n : ℝ) * s := by
      apply EReal.coe_le_coe_iff.mp
      refine (EReal.coe_le_coe_iff.mpr (add_le_add_right hpen _)).trans ?_
      exact (show _ ≤ simD alpha X Y from hm).trans (hdpi.trans hinfo)
    rw [hD, EReal.coe_le_coe_iff, one_div, inv_mul_eq_div, ← add_div]
    exact (div_le_iff₀ (by exact_mod_cast hn)).2 (by simpa [mul_comm] using hlow)
  · rw [simD_eq]
    unfold sandwichedD
    rw [if_pos ⟨ha, hs⟩]
    exact le_top

end Code
end BicovariantConverse

open BicovariantConverse

set_option maxHeartbeats 1800000 in
theorem solution {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (N : Superop (Fin a × Fin b) (Fin c × Fin d)) (hN : IsChannel N)
    (hcov : HasBiDesign N)
    (n : ℕ) (hn : 0 < n) (epsilon alpha : ℝ)
    (hepsilon : 0 ≤ epsilon ∧ epsilon < 1)
    (halpha : 1 < alpha) :
    finiteCapacity N n epsilon true ≤ upsilon (sandwichedD alpha) N +
      (((1 : ℝ)/n : ℝ) : EReal) * penalty alpha epsilon := by
  letI : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  letI : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  letI : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rcases hcov with ⟨g,h,gg,hh,U,V,W,Y,_,_,_,_,hU,hV,hcov⟩
  letI : Group (Fin g) := gg
  letI : Nonempty (Fin g) := ⟨1⟩
  letI : Group (Fin h) := hh
  letI : Nonempty (Fin h) := ⟨1⟩
  let U' := fun gh : Fin g × Fin h => productUnitary (U gh.1) (V gh.2)
  let V' := fun gh : Fin g × Fin h => productUnitary (W gh) (Y gh)
  let Q (L : Superop (Fin a × Fin b) (Fin c × Fin d)) :=
    averageMap (fun gh : Fin g × Fin h => rotated (U gh.1) (V gh.2) (W gh) (Y gh) L)
  have hQ (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (X : Mat (Fin a × Fin b)) :
      Q L X = (Fintype.card (Fin g × Fin h) : ℂ)⁻¹ •
        ∑ k, conjSuperop ((V' k : Mat (Fin c × Fin d))ᴴ) (L (unitaryChannel (U' k) X)) := by
    unfold Q averageMap
    simp only [rotated_eval, U', V']
  have hFix : Q N = N := by
    unfold Q
    simp only [rotated_exact U V W Y hcov, averageMap_const]
  have hDesign : OneDesign U' := productDesign U V hU hV
  unfold finiteCapacity codeCapacity
  apply sSup_le
  rintro _ ⟨M,hM,P,hP,herr,rfl⟩
  let p : ℝ := (1 / (n : ℝ)) * (-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)))
  let r : ℝ := Real.logb 2 M / n
  rw [penalty_value hepsilon.2, ← EReal.coe_mul]
  change (r : EReal) ≤ upsilon (sandwichedD alpha) N + (p : EReal)
  have hlo : ((r-p : ℝ) : EReal) ≤ upsilon (sandwichedD alpha) N := by
    unfold upsilon
    apply le_sInf
    rintro _ ⟨L,hL,hbL,rfl⟩
    have hrot (gh : Fin g × Fin h) :
        CP (rotated (U gh.1) (V gh.2) (W gh) (Y gh) L) ∧
          bipartiteBeta (rotated (U gh.1) (V gh.2) (W gh) (Y gh) L) ≤ 1 :=
      rotated_feasible (U gh.1) (V gh.2) (W gh) (Y gh) hL hbL
    have hfeas : CP (Q L) ∧ bipartiteBeta (Q L) ≤ 1 := by
      unfold Q
      exact average_feasible _ hrot
    obtain ⟨hQL,hβQ⟩ := hfeas
    have hcode := code_rate P U' V' hP hM hn hDesign halpha hepsilon.2 herr (as_channel hN)
      hL hQL hβQ (fun X => (congrFun hFix X).symm.trans (hQ N X)) (hQ L)
    simpa [r, p, mul_neg, sub_neg_eq_add] using hcode
  have h := add_le_add_left hlo (p : EReal)
  rwa [← EReal.coe_add, sub_add_cancel] at h

end SingleLetterConverse
