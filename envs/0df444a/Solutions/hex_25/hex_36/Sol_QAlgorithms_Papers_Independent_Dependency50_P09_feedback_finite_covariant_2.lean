-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Dependency50.P09.feedback_finite_covariant
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:42:32.510366+00:00
-- url     : https://prove2.me/submissions/79b31640-3925-4602-bb13-b21d8f63b40a

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone
import Theorems.hex_45.hex_a8.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_beta_pointChoi

noncomputable section

/-! ## Data processing for the matrix sandwiched divergence -/

section SandwichedDPILemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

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

end PointFeedback

end SandwichedDPILemmas

/-! ## Tensor additivity of finite sandwiched divergence -/

section SandwichedTensorLemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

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

end PointFeedback

end SandwichedTensorLemmas

/-! ## The binary testing bound -/

section BinaryBoundLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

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

end PointFeedback

end BinaryBoundLemmas

/-! ## Positive and partially transposed orders -/

section BetaWitnessLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

/-- Tensoring a dominance relation which holds with both signs preserves both bounds. -/
lemma psd_bothSigns_kronecker {X V : Mat A} {Y W : Mat B}
    (hx : (V+X).PosSemidef) (hx' : (V-X).PosSemidef)
    (hy : (W+Y).PosSemidef) (hy' : (W-Y).PosSemidef) :
    ((V ⊗ₖ W) + (X ⊗ₖ Y)).PosSemidef ∧ ((V ⊗ₖ W) - (X ⊗ₖ Y)).PosSemidef := by
  have half (P Q Z : Mat (A × B)) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
      (h : P + Q = (2 : ℝ) • Z) : Z.PosSemidef := by
    have hsum := hP.add hQ
    have hnonneg := Matrix.nonneg_iff_posSemidef.mpr hsum
    rw [h] at hnonneg
    apply Matrix.nonneg_iff_posSemidef.mp
    have hs := smul_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) hnonneg
    simpa [smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num] using hs
  constructor
  · refine half _ _ _ (hx.kronecker hy) (hx'.kronecker hy') ?_
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_ofNat, Matrix.add_apply, Matrix.sub_apply]
    ring
  · refine half _ _ _ (hx.kronecker hy') (hx'.kronecker hy) ?_
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_ofNat, Matrix.add_apply, Matrix.sub_apply]
    ring

end PointFeedback

end BetaWitnessLemmas

/-! ## Implementation of the binary test -/

section MeasurementLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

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

end PointFeedback

end MeasurementLemmas

/-! ## Calculus for Kraus maps -/

section KrausToolsLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

end PointFeedback

end KrausToolsLemmas

/-! ## Ancillary registers and changes of wire order -/

section RegistersLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

end PointFeedback

end RegistersLemmas

/-! ## Partial transposition of product Kraus operators -/

section PPTKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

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

end PointFeedback

end PPTKrausLemmas

/-! ## Teleportation using the input unitary one-design -/

section TeleportLemmas

open scoped Matrix Kronecker ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

lemma teleport_covariant [Fintype R] [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (N : Superop I O) (hN : CP N)
    (hcov : ∀ g X, N (unitaryChannel (U g) X) = unitaryChannel (V g) (N X))
    (X : Mat (R × I)) :
    krausApply (withReference (R := R) U V)
      (X ⊗ₖ ((Fintype.card I : ℂ)⁻¹ • choi N)) = idTensorSuperop N X := by
  rw [teleport_apply U V N hN]
  congr 1
  funext A
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hundo (g : G) : conjSuperop ((V g : Mat O)ᴴ) (N (unitaryChannel (U g) A)) = N A := by
    rw [hcov]
    have hv : (V g : Mat O)ᴴ * (V g : Mat O) = 1 := Unitary.coe_star_mul_self (V g)
    simp only [unitaryChannel, conjSuperop, Matrix.conjTranspose_conjTranspose]
    let W := (V g : Mat O)
    change Wᴴ * (W * N A * Wᴴ) * W = N A
    calc
      _ = (Wᴴ * W) * N A * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.one_mul, Matrix.mul_one]
  simp only [hundo, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hG, one_smul]

end PointFeedback

end TeleportLemmas

/-! ## Local operations and their effect on Bob’s marginal -/

section FeedbackKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

end PointFeedback

end FeedbackKrausLemmas

/-! ## One classical feedback slot -/

section BackwardStepLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

def sendClassicalAlice {A : Type} [Fintype A] {k : ℕ} (i : Fin k) :
    Matrix (A × Fin k) (A × Fin 1) ℂ :=
  fun p q => (1 : Mat A) p.1 q.1 * (if p.2 = i then 1 else 0)

def sendClassicalBob {B : Type} [Fintype B] {k : ℕ} (i : Fin k) :
    Matrix (B × Fin 1) (B × Fin k) ℂ :=
  fun p q => (1 : Mat B) p.1 q.1 * (if q.2 = i then 1 else 0)

set_option maxHeartbeats 500000 in
lemma sendClassical_kraus_eval {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (X : Mat ((A × Fin 1) × (B × Fin k))) :
    memoryCall (E := A) (F := B) (classicalBackward k).slot.map X =
      krausApply (fun i : Fin k => sendClassicalAlice (A := A) i ⊗ₖ sendClassicalBob (B := B) i) X := by
  ext ⟨⟨a,i⟩,⟨b,u⟩⟩ ⟨⟨a',i'⟩,⟨b',u'⟩⟩
  change Fin 1 at u u'
  change Fin k at i i'
  have hu : u = 0 := Subsingleton.elim _ _
  have hu' : u' = 0 := Subsingleton.elim _ _
  subst u
  subst u'
  let L (j : Fin k) := sendClassicalAlice (A := A) j ⊗ₖ sendClassicalBob (B := B) j
  have hL (j : Fin k) (a : A) (b : B) (i : Fin k) (x : (A × Fin 1) × (B × Fin k)) :
      L j ((a,i),(b,0)) x =
        if i = j ∧ x.2.2 = j ∧ a = x.1.1 ∧ b = x.2.1 then 1 else 0 := by
    simp [L, sendClassicalAlice, sendClassicalBob, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_and]
    split_ifs <;> simp_all
  have heL (j : Fin k) (a : A) (b : B) (i : Fin k) (x : (A × Fin 1) × (B × Fin k)) :
      L j ((a,i),(b,0)) x = if i = j ∧ x = ((a,0),(b,j)) then 1 else 0 := by
    rcases x with ⟨⟨c,u⟩,⟨d,l⟩⟩
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    rw [hL]
    simp only [Prod.ext_iff, and_true]
    by_cases h₁ : i = j <;> by_cases h₂ : l = j <;> by_cases h₃ : a = c <;> by_cases h₄ : b = d <;>
      simp [h₁, h₂, h₃, h₄, eq_comm]
  have hf (j : Fin k) : (L j * X * (L j)ᴴ) ((a,i),b,0) ((a',i'),b',0) =
      if i = j ∧ i' = j then X ((a,0),(b,j)) ((a',0),(b',j)) else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := L j), Matrix.conjTranspose_apply, heL, ite_mul, one_mul, zero_mul]
    by_cases hi : i = j <;> by_cases hi' : i' = j <;>
      simp [hi, hi', Finset.sum_ite_eq']
  change (if i = i' then X ((a,0),(b,i)) ((a',0),(b',i)) else 0) =
    (∑ j : Fin k, L j * X * (L j)ᴴ) ((a,i),b,0) ((a',i'),b',0)
  simp only [Matrix.sum_apply, hf]
  by_cases h : i = i'
  · subst i'
    simp [Finset.sum_ite_eq]
  · simp [h, show ∀ j : Fin k, ¬ (i = j ∧ i' = j) from fun _ hj => h (hj.1.trans hj.2.symm)]

lemma backward_step_bob_marginal {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (X : Mat ((A × Fin 1) × (B × Fin k))) :
    discardAlice (memoryCall (E := A) (F := B) (classicalBackward k).slot.map X) =
      (traceRight (discardAlice X)).submatrix Prod.fst Prod.fst := by
  ext ⟨b,u⟩ ⟨b',u'⟩
  unfold discardAlice memoryCall Backward.slot classicalBackward traceRight
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
  change (∑ p : A × Fin k, X ((p.1,0),(b,p.2)) ((p.1,0),(b',p.2))) =
    ∑ i : Fin k, ∑ p : A × Fin 1, X (p,(b,i)) (p,(b',i))
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_one] using
    (Finset.sum_comm (f := fun (a : A) (i : Fin k) => X ((a,0),(b,i)) ((a,0),(b',i))))

end PointFeedback

end BackwardStepLemmas

/-! ## One forward slot with a supplied Choi matrix -/

section ForwardStepLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B I O G : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype O] [Fintype G]

private def beforeForward : (A × I) × (B × Fin 1) ≃ (A × B) × I :=
  (Equiv.prodProdProdComm A I B (Fin 1)).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique _ _))

private def afterForward : (A × Fin 1) × (B × O) ≃ (A × B) × O :=
  (Equiv.prodProdProdComm A (Fin 1) B O).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.uniqueProd _ _))

lemma forward_reindex (N : Superop I O) (X : Mat ((A × I) × (B × Fin 1))) :
    memoryCall (E := A) (F := B) (pointMap N) X =
      (idTensorSuperop N (X.submatrix beforeForward.symm beforeForward.symm)).submatrix
        afterForward afterForward := rfl

/-- A simulator for one padded forward slot, with one resource matrix supplied. -/
def forwardSim (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (J : Mat (I × O)) (X : Mat ((A × I) × (B × Fin 1))) : Mat ((A × Fin 1) × (B × O)) :=
    (krausApply (withReference (R := A × B) U V)
      (X.submatrix beforeForward.symm beforeForward.symm ⊗ₖ J)).submatrix afterForward afterForward

def forwardInput (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (X : Mat (((A × I) × (B × Fin 1)) × (I × O))) : Mat ((A × Fin 1) × (B × O)) :=
  ((krausApply (withReference (R := A × B) U V))
    (X.submatrix (Equiv.prodCongr beforeForward.symm (Equiv.refl _))
      (Equiv.prodCongr beforeForward.symm (Equiv.refl _)))).submatrix
        afterForward afterForward

lemma forwardSim_input_channel [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (hU : OneDesign U) (V : G → Matrix.unitaryGroup O ℂ) :
    IsChannel (forwardInput (A := A) (B := B) U V) := by
  let e := Equiv.prodCongr (beforeForward (A := A) (B := B) (I := I)).symm (Equiv.refl (I × O))
  let f := afterForward (A := A) (B := B) (O := O)
  have h1 := channel_composition (F := krausApply (withReference (R := A × B) U V))
    (reindex_channel e) (by
      convert teleport_channel (R := A × B) U hU V using 1)
  have h2 := channel_composition (F := fun X : Mat ((A × B) × O) => X.submatrix f f)
    h1 (reindex_channel f)
  exact h2

lemma forwardSim_covariant [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (N : Superop I O) (hN : CP N)
    (hcov : ∀ g X, N (unitaryChannel (U g) X) = unitaryChannel (V g) (N X))
    (X : Mat ((A × I) × (B × Fin 1))) :
    forwardSim U V ((Fintype.card I : ℂ)⁻¹ • choi N) X = memoryCall (E := A) (F := B) (pointMap N) X := by
  rw [forwardSim, teleport_covariant U V N hN hcov, forward_reindex]

/-- Alice's teleportation measurement acts on the input and her half of the resource. -/
private def bellAlice (U : G → Matrix.unitaryGroup I ℂ) (g : G) :
    Matrix (A × Fin 1) ((A × I) × I) ℂ :=
  fun p q => (1 : Mat A) p.1 q.1.1 *
    ((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) q.2 q.1.2)

private def correctionBob (V : G → Matrix.unitaryGroup O ℂ) (g : G) :
    Matrix (B × O) ((B × Fin 1) × O) ℂ :=
  fun p q => (1 : Mat B) p.1 q.1.1 * (V g : Mat O)ᴴ p.2 q.2

private def groupResource := Equiv.prodProdProdComm (A × I) (B × Fin 1) I O

private lemma forwardSim_grouped_kraus
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ) (J : Mat (I × O))
    (X : Mat ((A × I) × (B × Fin 1))) :
    forwardSim U V J X = krausApply (fun i => bellAlice (A := A) U i ⊗ₖ correctionBob (B := B) V i)
      ((X ⊗ₖ J).submatrix (groupResource (A := A) (B := B) (I := I) (O := O)).symm groupResource.symm) := by
  let e := groupResource (A := A) (B := B) (I := I) (O := O)
  let f := (Equiv.prodCongr beforeForward.symm (Equiv.refl (I × O))).trans e
  let W := afterForward (A := A) (B := B) (O := O)
  let Z := (X ⊗ₖ J).submatrix e.symm e.symm
  have hZ : X.submatrix beforeForward.symm beforeForward.symm ⊗ₖ J = Z.submatrix f f := rfl
  have hK (g : G) : (withReference (R := A × B) U V g).submatrix W f.symm =
      bellAlice (A := A) U g ⊗ₖ correctionBob (B := B) V g := by
    ext p q
    have hOne : (@Matrix.one (A × B) ℂ (Classical.decEq (A × B)) _ _).one = (1 : Mat (A × B)) := by
      have hd : Classical.decEq (A × B) = (inferInstance : DecidableEq (A × B)) := Subsingleton.elim _ _
      exact congrArg (fun d => (@Matrix.one (A × B) ℂ d _ _).one) hd
    have he : (withReference (R := A × B) U V g).submatrix W f.symm p q =
      (1 : Mat (A × B)) (p.1.1,p.2.1) (q.1.1.1,q.2.1.1) *
        (((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) q.1.2 q.1.1.2) *
          (V g : Mat O)ᴴ p.2.2 q.2.2) := by
      have hL : (withReference (R := A × B) U V g).submatrix W f.symm p q =
        ((@Matrix.one (A × B) ℂ (Classical.decEq (A × B)) _ _).one)
          (p.1.1,p.2.1) (q.1.1.1,q.2.1.1) *
          (((Real.sqrt ((Fintype.card I : ℝ) / Fintype.card G) : ℂ) * (U g : Mat I) q.1.2 q.1.1.2) *
            (V g : Mat O)ᴴ p.2.2 q.2.2) := rfl
      rw [hL, hOne]
    rw [he]
    rw [← Matrix.one_kronecker_one (m := A) (n := B) (α := ℂ)]
    simp only [Matrix.kroneckerMap_apply, bellAlice, correctionBob]
    ring
  ext p q
  unfold forwardSim krausApply
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  have hg := hK g
  let L := withReference (R := A × B) U V g
  change (L * (X.submatrix beforeForward.symm beforeForward.symm ⊗ₖ J) * Lᴴ) (W p) (W q) = _
  have H : (L * Z.submatrix f f * Lᴴ).submatrix W W =
      L.submatrix W f.symm * Z * (L.submatrix W f.symm)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ W f.symm W,
      ← Matrix.submatrix_mul_equiv _ _ W f.symm f.symm, ← Matrix.conjTranspose_submatrix]
    congr 2
    ext j k
    simp
  rw [hZ]
  exact congrArg (fun Z : Mat ((A × Fin 1) × (B × O)) => Z p q) (H.trans (by rw [show L.submatrix W f.symm = _ from hg]))

lemma forwardSim_band (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    {X Y : Mat ((A × I) × (B × Fin 1))} {J K : Mat (I × O)}
    (hx : (Y+X).PosSemidef) (hx' : (Y-X).PosSemidef)
    (hj : (K+J).PosSemidef) (hj' : (K-J).PosSemidef) :
    (forwardSim U V K Y + forwardSim U V J X).PosSemidef ∧
      (forwardSim U V K Y - forwardSim U V J X).PosSemidef := by
  rw [forwardSim_grouped_kraus, forwardSim_grouped_kraus, ← kraus_apply_add, ← kraus_apply_sub]
  have h := psd_bothSigns_kronecker hx hx' hj hj'
  let e := groupResource (A := A) (B := B) (I := I) (O := O)
  exact ⟨kraus_apply_psd _ (h.1.submatrix e.symm), kraus_apply_psd _ (h.2.submatrix e.symm)⟩

lemma forwardSim_ppt_band (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    {X Y : Mat ((A × I) × (B × Fin 1))} {J K : Mat (I × O)}
    (hx : (transposeBob (Y+X)).PosSemidef) (hx' : (transposeBob (Y-X)).PosSemidef)
    (hj : (transposeBob (K+J)).PosSemidef) (hj' : (transposeBob (K-J)).PosSemidef) :
    (transposeBob (forwardSim U V K Y + forwardSim U V J X)).PosSemidef ∧
      (transposeBob (forwardSim U V K Y - forwardSim U V J X)).PosSemidef := by
  rw [forwardSim_grouped_kraus, forwardSim_grouped_kraus, ← kraus_apply_add, ← kraus_apply_sub]
  have h := psd_bothSigns_kronecker
    (X := transposeBob X) (V := transposeBob Y) (Y := transposeBob J) (W := transposeBob K)
    hx hx' hj hj'
  let e := groupResource (A := A) (B := B) (I := I) (O := O)
  exact ⟨localKraus_ppt _ _ (h.1.submatrix e.symm), localKraus_ppt _ _ (h.2.submatrix e.symm)⟩

private lemma replacer_choi (S : Mat O) :
    choi (fun X : Mat I => X.trace • S) = (1 : Mat I) ⊗ₖ S := by
  ext p q
  change ((Matrix.single p.1 q.1 (1 : ℂ)).trace • S) p.2 q.2 = _
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : p.1 = q.1
  · simp [Matrix.one_apply, h]
  · simp [Matrix.trace, h]

private lemma fromChoi_replacer (S : Mat O) :
    fromChoi (choi (fun X : Mat I => X.trace • S)) = fun X : Mat I => X.trace • S := by
  rw [replacer_choi]
  funext X
  ext p q
  simp [fromChoi, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.trace, Matrix.smul_apply,
    Finset.sum_mul, mul_assoc]

private lemma unitaryChannel_trace (U : Matrix.unitaryGroup I ℂ) (X : Mat I) :
    (unitaryChannel U X).trace = X.trace := by
  let W := (U : Mat I)
  change (W * X * Wᴴ).trace = X.trace
  have hu : Wᴴ * W = 1 := Unitary.coe_star_mul_self U
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private lemma averagedReplacer [Nonempty G] (U : G → Matrix.unitaryGroup I ℂ)
    (V : G → Matrix.unitaryGroup O ℂ) (S : Mat O) (X : Mat I) :
    (Fintype.card G : ℂ)⁻¹ • (∑ g, conjSuperop ((V g : Mat O)ᴴ) ((unitaryChannel (U g) X).trace • S)) =
      X.trace • ((Fintype.card G : ℂ)⁻¹ • (∑ g, conjSuperop ((V g : Mat O)ᴴ) S)) := by
  simp only [unitaryChannel_trace, conjSuperop, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  exact smul_comm _ _ _

abbrev meanState (V : G → Matrix.unitaryGroup O ℂ) (S : Mat O) : Mat O :=
  (Fintype.card G : ℂ)⁻¹ • (∑ g, conjSuperop ((V g : Mat O)ᴴ) S)

lemma meanState_trace [Nonempty G] (V : G → Matrix.unitaryGroup O ℂ) (S : Mat O) :
    (meanState V S).trace = S.trace := by
  have h : ∀ g, (conjSuperop ((V g : Mat O)ᴴ) S).trace = S.trace := by
    intro g
    let W := (V g : Mat O)
    have hu : W * Wᴴ = 1 := Unitary.coe_mul_star_self (V g)
    change (Wᴴ * S * Wᴴᴴ).trace = _
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [meanState, Matrix.trace_smul, Matrix.trace_sum, h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

abbrev replacementResource {I O : Type} [Fintype I] (S : Mat O) : Mat (I × O) :=
  (Fintype.card I : ℂ)⁻¹ • ((1 : Mat I) ⊗ₖ S)

lemma forwardSim_replacement [Nonempty G] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (V : G → Matrix.unitaryGroup O ℂ)
    (S : Mat O) (X : Mat ((A × I) × (B × Fin 1))) :
    discardAlice (forwardSim U V (replacementResource S) X) =
      ((discardAlice X).submatrix (fun b : B => (b,0)) (fun b : B => (b,0))) ⊗ₖ meanState V S := by
  rw [forwardSim, replacementResource, ← replacer_choi, teleport_apply_of_choi U V _ (fromChoi_replacer S)]
  simp_rw [averagedReplacer U V S]
  ext ⟨b,o⟩ ⟨b',o'⟩
  change (∑ p : A × Fin 1, (∑ i : I, X ((p.1,i),(b,0)) ((p.1,i),(b',0))) * meanState V S o o') =
    (∑ p : A × I, X (p,(b,0)) (p,(b',0))) * meanState V S o o'
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Finset.sum_mul]

end PointFeedback

end ForwardStepLemmas

/-! ## Induction over the alternating slots of a code -/

section CodeSimulationLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded supportPower)

namespace PointFeedback

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable Classical.decEq

abbrev feedbackSchedule {a d : ℕ} (N : Superop (Fin a) (Fin d)) (k : ℕ → ℕ) :=
  feedbackSlots N (fun i => classicalBackward (k i))

section Sim
variable {a d n M : ℕ} {N : Superop (Fin a) (Fin d)} {k : ℕ → ℕ}
variable {G : Type} [Fintype G] [Nonempty G] [Nonempty (Fin a)]
variable (U : G → @Matrix.unitaryGroup (Fin a) (Classical.decEq _) _ ℂ _ _) (V : G → @Matrix.unitaryGroup (Fin d) (Classical.decEq _) _ ℂ _ _)
variable (P : AdaptiveCode (feedbackSchedule N k) (2*n) M)

private abbrev InWire (j : ℕ) :=
  (Fin (P.ma j) × Fin ((feedbackSchedule N k j).a)) ×
    (Fin (P.mb j) × Fin ((feedbackSchedule N k j).b))

private abbrev OutWire (j : ℕ) :=
  (Fin (P.ma j) × Fin ((feedbackSchedule N k j).c)) ×
    (Fin (P.mb j) × Fin ((feedbackSchedule N k j).d))

private lemma forward_ports (j : ℕ) (hj : j % 2 ≠ 0) :
    feedbackSchedule N k j = ⟨a,1,1,d,pointMap N⟩ := by simp [feedbackSchedule, feedbackSlots, hj, fixedSlot]

private lemma backward_ports (j : ℕ) (hj : j % 2 = 0) :
    feedbackSchedule N k j = (classicalBackward (k (j/2))).slot := by
  simp [feedbackSchedule, feedbackSlots, hj]

private lemma inForward (j : ℕ) (h : j % 2 ≠ 0) : InWire P j =
    ((Fin (P.ma j) × Fin a) × (Fin (P.mb j) × Fin 1)) := by
  unfold InWire
  rw [forward_ports j h]

private lemma outForward (j : ℕ) (h : j % 2 ≠ 0) : OutWire P j =
    ((Fin (P.ma j) × Fin 1) × (Fin (P.mb j) × Fin d)) := by
  unfold OutWire
  rw [forward_ports j h]

/-- Input matrices of the simulator are carried in the wire order of the original code. -/
def simulatedCall (j : ℕ) (J : Mat (Fin a × Fin d)) (X : Mat (InWire P j)) : Mat (OutWire P j) :=
  if h : j % 2 = 0 then memoryCall ((feedbackSchedule N k j).map) X
  else
    (forwardSim U V J (X.submatrix (Equiv.cast (inForward P j h)).symm (Equiv.cast (inForward P j h)).symm)).submatrix
      (Equiv.cast (outForward P j h)) (Equiv.cast (outForward P j h))

private lemma simulatedCall_covariant (hN : CP N)
    (hcov : ∀ g X, N (unitaryChannel (U g) X) = unitaryChannel (V g) (N X))
    (j : ℕ) (X : Mat (InWire P j)) :
    simulatedCall U V P j ((Fintype.card (Fin a) : ℂ)⁻¹ • choi N) X =
      memoryCall (feedbackSchedule N k j).map X := by
  unfold simulatedCall
  split_ifs with h
  · rfl
  · have hh := forwardSim_covariant U V N hN hcov
        (X.submatrix (Equiv.cast (inForward P j h)).symm (Equiv.cast (inForward P j h)).symm)
    -- The Choi construction in this file uses the same classical equality instance as teleportation.
    rw [show (Fintype.card (Fin a) : ℂ)⁻¹ • choi N =
        (Fintype.card (Fin a) : ℂ)⁻¹ • @choi (Fin a) (Fin d) (Classical.decEq _) N by
      congr 2; exact Subsingleton.elim _ _]
    rw [hh]
    let ins (s : Slot) := (Fin (P.ma j) × Fin s.a) × (Fin (P.mb j) × Fin s.b)
    let outs (s : Slot) := (Fin (P.ma j) × Fin s.c) × (Fin (P.mb j) × Fin s.d)
    have transport (s t : Slot) (hst : s = t) (Z : Mat (ins s)) :
        (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) t.map
          (Z.submatrix (Equiv.cast (congrArg ins hst)).symm (Equiv.cast (congrArg ins hst)).symm)).submatrix
          (Equiv.cast (congrArg outs hst)) (Equiv.cast (congrArg outs hst)) = memoryCall s.map Z := by
      subst t
      rfl
    exact transport _ _ (forward_ports (N := N) (k := k) j h) X

private lemma simulatedCall_bwd_channel (j : ℕ) (he : j % 2 = 0)
    (hslot : IsChannel (feedbackSchedule N k j).map) (J : Mat (Fin a × Fin d)) :
    IsChannel (simulatedCall U V P j J) := by
  have heq : simulatedCall U V P j J = memoryCall (feedbackSchedule N k j).map := by
    funext X
    simp [simulatedCall, he]
  rw [heq]
  convert grouped_call_channel (I := Fin (P.ma j)) (J := Fin (P.mb j))
    (E := (feedbackSchedule N k j).map) (by convert hslot using 1) using 1

private def forwardInputMap (j : ℕ) (h : j % 2 ≠ 0) :
    Superop ((InWire P j) × (Fin a × Fin d)) (OutWire P j) := fun W =>
  let e := Equiv.prodCongr (Equiv.cast (inForward P j h)).symm (Equiv.refl (Fin a × Fin d))
  let f := Equiv.cast (outForward P j h)
  let L := fun Z : Mat (((Fin (P.ma j) × Fin a) × (Fin (P.mb j) × Fin 1)) × (Fin a × Fin d)) =>
    -- The two resource factors follow the code's input wires.
    (PointFeedback.forwardInput U V Z)
  (L (W.submatrix e e)).submatrix f f

private lemma forwardInputMap_channel (hU : OneDesign U) (j : ℕ) (h : j % 2 ≠ 0) :
    IsChannel (forwardInputMap U V P j h) := by
  let e := Equiv.prodCongr (Equiv.cast (inForward P j h)).symm (Equiv.refl (Fin a × Fin d))
  let f := Equiv.cast (outForward P j h)
  let F := PointFeedback.forwardInput (A := Fin (P.ma j)) (B := Fin (P.mb j)) U V
  let R : Superop _ (OutWire P j) := fun X => X.submatrix f f
  have hF : IsChannel F := by
    convert (forwardSim_input_channel (A := Fin (P.ma j)) (B := Fin (P.mb j)) U hU V) using 1
  have h2 := channel_composition (F := R) (channel_composition (F := F) (reindex_channel e) hF)
    (reindex_channel f)
  exact h2

private lemma forwardInputMap_on_tensor (j : ℕ) (h : j % 2 ≠ 0)
    (J : Mat (Fin a × Fin d)) (X : Mat (InWire P j)) :
    forwardInputMap U V P j h (X ⊗ₖ J) = simulatedCall U V P j J X := by
  simp only [simulatedCall, dif_neg h]
  rfl

/-- Iteration that counts a supplied Choi resource only at forward slots. -/
def runWithResource (J : Mat (Fin a × Fin d)) (msg : Fin M) : (j : ℕ) → Mat (InWire P j)
  | 0 => P.state msg 0
  | j+1 => tensorAction (P.alice j) (P.bob j)
      (simulatedCall U V P j J (runWithResource J msg j))

lemma runWithResource_exact (hN : CP N)
    (hcov : ∀ g X, N (unitaryChannel (U g) X) = unitaryChannel (V g) (N X)) (msg : Fin M) (j : ℕ) :
    runWithResource U V P ((Fintype.card (Fin a) : ℂ)⁻¹ • choi N) msg j = P.state msg j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runWithResource, ih, simulatedCall_covariant U V P hN hcov]
    rfl


private lemma matrix_unit_density (m : Fin M) : IsDensityMatrix (Matrix.single m m 1) := by
  have h : Matrix.single m m (1 : ℂ) = vecMulVec (Pi.single m (1 : ℂ)) (star (Pi.single m (1 : ℂ))) := by
    ext x y
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases hx : m = x <;> by_cases hy : m = y <;> simp [hx, hy, eq_comm]
  exact ⟨h ▸ (Matrix.posSemidef_vecMulVec_self_star (Pi.single m (1 : ℂ))), by simp⟩

private lemma initial_density (hP : P.Valid) (msg : Fin M) : IsDensityMatrix (P.state msg 0) := by
  have he : IsDensityMatrix (P.encode (Matrix.single msg msg 1)) := by
    refine ⟨channel_psd (by convert hP.2.1 using 1) (matrix_unit_density msg).1, ?_⟩
    exact (channel_trace (by convert hP.2.1 using 1) _).trans (matrix_unit_density msg).2
  have hb := hP.2.2.1
  change IsDensityMatrix ((P.encode (Matrix.single msg msg 1)) ⊗ₖ P.bobInitial)
  exact ⟨he.1.kronecker hb.1, by rw [Matrix.trace_kronecker, he.2, hb.2, one_mul]⟩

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

set_option maxHeartbeats 2000000 in
lemma run_resource_info (hP : P.Valid) (hU : OneDesign U) {J K : Mat (Fin a × Fin d)}
    (hJ : IsDensityMatrix J) (hK : K.PosSemidef) (hJK : SupportIncluded J K) (msg : Fin M)
    {alpha : ℝ} (ha : 1 < alpha) (j : ℕ) (hj : j ≤ 2*n) :
    let X := runWithResource U V P J msg j
    let Y := runWithResource U V P K msg j
    IsDensityMatrix X ∧ Y.PosSemidef ∧ SupportIncluded X Y ∧
      simD alpha X Y ≤ (((j / 2 : ℕ) : ℝ) : EReal) * simD alpha J K := by
  induction j with
  | zero =>
    simp only [runWithResource]
    have h0 := initial_density P hP msg
    refine ⟨h0, h0.1, le_rfl, ?_⟩
    have hD : simD alpha (P.state msg 0) (P.state msg 0) = 0 := by
      exact sandwiched_self ha h0
    rw [hD]
    norm_num
  | succ j ih =>
    obtain ⟨hX, hY, hXY, hD⟩ := ih (by omega)
    obtain ⟨hslot,hAl,hBo⟩ := hP.2.2.2.2 j (by omega)
    let T := tensorAction (P.alice j) (P.bob j)
    have hT : IsChannel T := by
      convert local_tensor_channel (E := P.alice j) (F := P.bob j)
        (by convert hAl using 1) (by convert hBo using 1) using 1
    let X := runWithResource U V P J msg j
    let Y := runWithResource U V P K msg j
    change IsDensityMatrix X at hX
    change Y.PosSemidef at hY
    change SupportIncluded X Y at hXY
    change simD alpha X Y ≤ _ at hD
    have haux {L L' : Type} [Fintype L] [Fintype L']
        (F : Superop L L') (hF : IsChannel F) {X Y : Mat L}
        (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hXY : SupportIncluded X Y) :
        IsDensityMatrix (F X) ∧ (F Y).PosSemidef ∧ SupportIncluded (F X) (F Y) ∧
          simD alpha (F X) (F Y) ≤ simD alpha X Y :=
      ⟨⟨channel_psd hF hX.1, (channel_trace hF X).trans hX.2⟩, channel_psd hF hY,
        map_support (channel_cp hF) hX.1 hY hXY, sandwiched_channel_mono hF ha hX hY⟩
    change IsDensityMatrix (T (simulatedCall U V P j J X)) ∧
      (T (simulatedCall U V P j K Y)).PosSemidef ∧
      SupportIncluded (T (simulatedCall U V P j J X)) (T (simulatedCall U V P j K Y)) ∧
        simD alpha (T (simulatedCall U V P j J X)) (T (simulatedCall U V P j K Y)) ≤ _
    by_cases he : j % 2 = 0
    · have hF := simulatedCall_bwd_channel U V P j he hslot J
      have hEq : simulatedCall U V P j K Y = simulatedCall U V P j J Y := by simp [simulatedCall, he]
      rw [hEq]
      have hcomp : IsChannel (T ∘ simulatedCall U V P j J) := by
        convert channel_composition (E := simulatedCall U V P j J) (F := T)
          (by convert hF using 1) (by convert hT using 1) using 1
      obtain ⟨hlo,hhi,hs,hℓ⟩ := haux (T ∘ simulatedCall U V P j J) (as_channel hcomp) hX hY hXY
      have heq : (j+1)/2 = j/2 := by omega
      exact ⟨hlo,hhi,hs,by simpa [heq, Function.comp_apply] using hℓ.trans hD⟩
    · let F := forwardInputMap U V P j he
      have hF := forwardInputMap_channel U V P hU j he
      rw [← forwardInputMap_on_tensor U V P j he J X, ← forwardInputMap_on_tensor U V P j he K Y]
      have hXX : IsDensityMatrix (X ⊗ₖ J) := ⟨hX.1.kronecker hJ.1, by simp [Matrix.trace_kronecker, hX.2, hJ.2]⟩
      have hcomp : @IsChannel (InWire P j × (Fin a × Fin d)) (InWire P (j+1)) _ _
          (Classical.decEq _) (T ∘ F) := by
        exact as_channel (channel_composition (E := F) (F := T) (as_channel hF) (as_channel hT))
      obtain ⟨hlo,hhi,hs,hℓ⟩ := haux (T ∘ F) hcomp hXX
        (hY.kronecker hK) (support_kronecker hY hK hXY hJK)
      have hadd : simD alpha (X ⊗ₖ J) (Y ⊗ₖ K) = simD alpha X Y + simD alpha J K := by
        rw [simD_eq alpha (X ⊗ₖ J) (Y ⊗ₖ K), simD_eq alpha X Y, simD_eq alpha J K]
        exact sandwichedD_kronecker_of_support ha hX hY hJ hK hXY hJK
      rw [hadd] at hℓ
      have heq : (j+1)/2 = j/2+1 := by omega
      obtain ⟨_, hfin⟩ := sandwichedD_of_support ha hJ hK hJK
      refine ⟨hlo,hhi,hs,hℓ.trans ((add_le_add_left hD _).trans ?_)⟩
      let r := Real.logb 2 (rawTrace alpha J K) / (alpha - 1)
      have hfin' : simD alpha J K = (r : EReal) := (simD_eq alpha J K).trans hfin
      rw [heq, hfin']
      have hreal : ((j / 2 : ℕ) : ℝ) * r + r = ((j / 2 + 1 : ℕ) : ℝ) * r := by
        push_cast
        ring
      exact le_of_eq (by simpa only [EReal.coe_mul, EReal.coe_add] using congrArg (fun t : ℝ => (t : EReal)) hreal)


private def slotCone (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X : Mat (A × B)) : Prop :=
  (if ppt then transposeBob X else X).PosSemidef

private def slotBand (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X Y : Mat (A × B)) : Prop :=
  slotCone ppt (Y + X) ∧ slotCone ppt (Y - X)

private abbrev InSlot (j : ℕ) (s : Slot) :=
  (Fin (P.ma j) × Fin s.a) × (Fin (P.mb j) × Fin s.b)

private abbrev OutSlot (j : ℕ) (s : Slot) :=
  (Fin (P.ma j) × Fin s.c) × (Fin (P.mb j) × Fin s.d)

private lemma inSlot_band_cast (ppt : Bool) (j : ℕ) {s t : Slot} (h : s = t)
    {X Y : Mat (InSlot P j s)} (hXY : slotBand ppt X Y) :
    let e := (Equiv.cast (congrArg (InSlot P j) h)).symm
    slotBand ppt (X.submatrix e e) (Y.submatrix e e) := by
  subst t
  exact hXY

private lemma outSlot_band_cast (ppt : Bool) (j : ℕ) {s t : Slot} (h : s = t)
    {X Y : Mat (OutSlot P j t)} (hXY : slotBand ppt X Y) :
    let e := Equiv.cast (congrArg (OutSlot P j) h)
    slotBand ppt (X.submatrix e e) (Y.submatrix e e) := by
  subst t
  exact hXY

set_option backward.isDefEq.respectTransparency false in
private lemma backward_slot_band (ppt : Bool) (j : ℕ) {s : Slot} {l : ℕ}
    (hs : s = (classicalBackward l).slot) {X Y : Mat (InSlot P j s)} (hXY : slotBand ppt X Y) :
    slotBand ppt (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) s.map X)
      (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) s.map Y) := by
  subst s
  change Mat ((Fin (P.ma j) × Fin 1) × (Fin (P.mb j) × Fin l)) at X Y
  rw [sendClassical_kraus_eval (A := Fin (P.ma j)) (B := Fin (P.mb j)) (k := l) X,
    sendClassical_kraus_eval (A := Fin (P.ma j)) (B := Fin (P.mb j)) (k := l) Y]
  unfold slotBand at hXY ⊢
  rw [← kraus_apply_add, ← kraus_apply_sub]
  cases ppt
  · exact ⟨kraus_apply_psd _ hXY.1, kraus_apply_psd _ hXY.2⟩
  · exact ⟨localKraus_ppt _ _ hXY.1, localKraus_ppt _ _ hXY.2⟩

private lemma simulatedCall_band (ppt : Bool) (j : ℕ) {X Y : Mat (InWire P j)}
    {J K : Mat (Fin a × Fin d)} (hXY : slotBand ppt X Y) (hJK : slotBand ppt J K) :
    slotBand ppt (simulatedCall U V P j J X) (simulatedCall U V P j K Y) := by
  by_cases h : j % 2 = 0
  · simp only [simulatedCall, dif_pos h]
    exact backward_slot_band P ppt j (backward_ports j h) hXY
  · simp only [simulatedCall, dif_neg h]
    apply outSlot_band_cast P ppt j (forward_ports j h)
    have hXY' := inSlot_band_cast P ppt j (forward_ports j h) hXY
    cases ppt
    · exact forwardSim_band U V hXY'.1 hXY'.2 hJK.1 hJK.2
    · exact forwardSim_ppt_band U V hXY'.1 hXY'.2 hJK.1 hJK.2

private lemma local_tensor_band {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ppt : Bool) {E : Superop A C} {F : Superop B D} (hE : IsChannel E) (hF : IsChannel F)
    {X Y : Mat (A × B)} (hXY : slotBand ppt X Y) :
    slotBand ppt (tensorAction E F X) (tensorAction E F Y) := by
  obtain ⟨m,L,_,hL⟩ := hE
  obtain ⟨l,K,_,hK⟩ := hF
  rw [show E = krausApply L from funext hL, show F = krausApply K from funext hK,
    kraus_tensor_eval, kraus_tensor_eval]
  unfold slotBand
  rw [← kraus_apply_add, ← kraus_apply_sub]
  cases ppt
  · exact ⟨kraus_apply_psd _ hXY.1, kraus_apply_psd _ hXY.2⟩
  · exact ⟨localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.1,
      localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.2⟩

private lemma initial_ppt (hP : P.Valid) (msg : Fin M) :
    (transposeBob (P.state msg 0)).PosSemidef := by
  have hE := channel_psd (as_channel hP.2.1) (matrix_unit_density msg).1
  have hB := hP.2.2.1.1.transpose
  change ((P.encode (Matrix.single msg msg 1)) ⊗ₖ P.bobInitial.transpose).PosSemidef
  exact hE.kronecker hB

set_option maxHeartbeats 1200000 in
lemma run_resource_band (hP : P.Valid) (ppt : Bool) {J K : Mat (Fin a × Fin d)} (hJK : slotBand ppt J K)
    (msg : Fin M) (j : ℕ) (hj : j ≤ 2*n) :
    slotBand ppt (runWithResource U V P J msg j) (runWithResource U V P K msg j) := by
  induction j with
  | zero =>
    simp only [runWithResource, slotBand, sub_self, slotCone]
    cases ppt
    · exact ⟨(initial_density P hP msg).1.add (initial_density P hP msg).1, Matrix.PosSemidef.zero⟩
    · exact ⟨(initial_ppt P hP msg).add (initial_ppt P hP msg), Matrix.PosSemidef.zero⟩
  | succ j ih =>
    have h := simulatedCall_band U V P ppt j (ih (by omega)) hJK
    obtain ⟨_, hAl, hBo⟩ := hP.2.2.2.2 j (by omega)
    exact local_tensor_band ppt (as_channel hAl) (as_channel hBo) h

private lemma traceRight_trace {A B : Type} [Fintype A] [Fintype B] (X : Mat (A × B)) :
    (traceRight X).trace = X.trace := by
  simp [traceRight, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma dropFinOne_trace {A : Type} [Fintype A] (X : Mat (A × Fin 1)) :
    (X.submatrix (fun a : A => (a,0)) (fun a : A => (a,0))).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.submatrix_apply, Fin.sum_univ_one]

private lemma copyFinOne_trace {A : Type} [Fintype A] (X : Mat A) :
    (X.submatrix (Prod.fst : A × Fin 1 → A) Prod.fst).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.submatrix_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma backward_slot_marginal (j : ℕ) {s : Slot} {l : ℕ}
    (hs : s = (classicalBackward l).slot) {X Y : Mat (InSlot P j s)}
    (heq : discardAlice X = discardAlice Y) :
    discardAlice (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) s.map X) =
      discardAlice (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) s.map Y) ∧
    (discardAlice (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) s.map X)).trace = (discardAlice X).trace := by
  subst s
  rw [backward_step_bob_marginal (A := Fin (P.ma j)) (B := Fin (P.mb j)) (k := l) X,
      backward_step_bob_marginal (A := Fin (P.ma j)) (B := Fin (P.mb j)) (k := l) Y]
  exact ⟨by rw [heq], (copyFinOne_trace _).trans (traceRight_trace _)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma forward_slot_marginal (S : Mat (Fin d)) (j : ℕ) {s : Slot}
    (hs : s = (⟨a,1,1,d,pointMap N⟩ : Slot)) {X Y : Mat (InSlot P j s)}
    (heq : discardAlice X = discardAlice Y) :
    let e := (Equiv.cast (congrArg (InSlot P j) hs)).symm
    let f := Equiv.cast (congrArg (OutSlot P j) hs)
    let L (Z : Mat (InSlot P j s)) := (forwardSim U V (replacementResource S) (Z.submatrix e e)).submatrix f f
    discardAlice (L X) = discardAlice (L Y) ∧
      (discardAlice (L X)).trace = (discardAlice X).trace * S.trace := by
  subst s
  change Mat ((Fin (P.ma j) × Fin a) × (Fin (P.mb j) × Fin 1)) at X Y
  change discardAlice (forwardSim U V (replacementResource S) X) =
      discardAlice (forwardSim U V (replacementResource S) Y) ∧
    (discardAlice (forwardSim U V (replacementResource S) X)).trace = (discardAlice X).trace * S.trace
  rw [forwardSim_replacement U V S X, forwardSim_replacement U V S Y, Matrix.trace_kronecker, meanState_trace, dropFinOne_trace]
  exact ⟨by rw [heq], rfl⟩

set_option maxHeartbeats 1500000 in
lemma run_replacement_marginal (hP : P.Valid) (S : Mat (Fin d)) (msg msg' : Fin M)
    (j : ℕ) (hj : j ≤ 2*n) :
    let X := discardAlice (runWithResource U V P (replacementResource S) msg j)
    let Y := discardAlice (runWithResource U V P (replacementResource S) msg' j)
    X = Y ∧ X.trace = S.trace ^ (j/2) := by
  induction j with
  | zero =>
    have hE (m : Fin M) : (P.encode (Matrix.single m m 1)).trace = 1 :=
      (channel_trace (as_channel hP.2.1) _).trans (matrix_unit_density m).2
    have h (m : Fin M) : discardAlice (P.state m 0) = P.bobInitial := by
      ext q q'
      change ∑ i, P.encode (Matrix.single m m 1) i i * P.bobInitial q q' = _
      rw [← Finset.sum_mul]
      change (P.encode (Matrix.single m m 1)).trace * _ = _
      rw [hE, one_mul]
    simp only [runWithResource, h, hP.2.2.1.2, Nat.zero_div, pow_zero, and_self]
  | succ j ih =>
    obtain ⟨hEq, hTrace⟩ := ih (by omega)
    obtain ⟨_, hAl, hBo⟩ := hP.2.2.2.2 j (by omega)
    let X := simulatedCall U V P j (replacementResource S) (runWithResource U V P (replacementResource S) msg j)
    let Y := simulatedCall U V P j (replacementResource S) (runWithResource U V P (replacementResource S) msg' j)
    have hs : discardAlice X = discardAlice Y ∧ (discardAlice X).trace = S.trace ^ ((j+1)/2) := by
      dsimp only [X, Y, simulatedCall]
      by_cases he : j % 2 = 0
      · simp only [dif_pos he]
        obtain ⟨heq, ht⟩ := backward_slot_marginal P j (backward_ports j he) hEq
        exact ⟨heq, by rw [ht, hTrace, show (j+1)/2 = j/2 by omega]⟩
      · simp only [dif_neg he]
        obtain ⟨heq, ht⟩ := forward_slot_marginal U V P S j (forward_ports j he) hEq
        refine ⟨heq, ?_⟩
        rw [ht, hTrace, show (j+1)/2 = j/2+1 by omega, pow_succ]
    change discardAlice (tensorAction (P.alice j) (P.bob j) X) =
      discardAlice (tensorAction (P.alice j) (P.bob j) Y) ∧
      (discardAlice (tensorAction (P.alice j) (P.bob j) X)).trace = _
    rw [local_tensor_bob_marginal _ _ (as_channel hAl) (as_channel hBo) X,
      local_tensor_bob_marginal _ _ (as_channel hAl) (as_channel hBo) Y,
      channel_trace (as_channel hBo)]
    exact ⟨congrArg (P.bob j) hs.1, hs.2⟩

lemma run_resource_ppt_order (hP : P.Valid) {J K : Mat (Fin a × Fin d)}
    (hplus : (transposeBob (K+J)).PosSemidef) (hminus : (transposeBob (K-J)).PosSemidef)
    (msg : Fin M) (j : ℕ) (hj : j ≤ 2*n) :
    (transposeBob (runWithResource U V P K msg j - runWithResource U V P J msg j)).PosSemidef :=
  (run_resource_band U V P hP true ⟨hplus,hminus⟩ msg j hj).2

lemma run_resource_psd_order (hP : P.Valid) {J K : Mat (Fin a × Fin d)}
    (hplus : (K+J).PosSemidef) (hminus : (K-J).PosSemidef)
    (msg : Fin M) (j : ℕ) (hj : j ≤ 2*n) :
    (runWithResource U V P K msg j - runWithResource U V P J msg j).PosSemidef :=
  (run_resource_band U V P hP false ⟨hplus,hminus⟩ msg j hj).2

end Sim

end PointFeedback

end CodeSimulationLemmas

/-! ## Decoder probabilities and the maximum-error criterion -/

section CodeOutputLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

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

private lemma proj_probability {I : Type} [Fintype I] (X : Mat I) (i : I) :
    effectProb (Matrix.single i i 1) X = (X i i).re := by
  unfold effectProb
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

lemma diagEffect {I : Type} [Fintype I] (i : I) : IsEffect (Matrix.single i i 1) := by
  have h : Matrix.single i i (1 : ℂ) = diagonal (fun j => if i = j then 1 else 0) := by
    ext j k
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp [hj, hk, show j = k ↔ k = j from eq_comm, Matrix.single_apply, Matrix.diagonal_apply]
  rw [h]
  have h' : (1 : Mat I) - diagonal (fun j => if i = j then 1 else 0) =
      diagonal (fun j => if i = j then 0 else 1) := by
    ext j k
    by_cases h : j = k
    · subst k; by_cases hj : i = j <;> simp [hj]
    · simp [Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr (fun j => ?_), ?_⟩
  · split_ifs <;> simp
  · rw [h']
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    split_ifs <;> simp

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

private lemma complementary_test {I : Type} [Fintype I] (i : I) :
    IsEffect ((1 : Mat I) - Matrix.single i i 1) := by
  refine ⟨(diagEffect i).2, ?_⟩
  simpa only [sub_sub_cancel] using (diagEffect i).1

private lemma complementary_eval {I : Type} [Fintype I] (i : I) (X : Mat I) (h : X.trace = 0) :
    effectProb ((1 : Mat I) - Matrix.single i i 1) X = -(X i i).re := by
  have hp := proj_probability X i
  unfold effectProb at hp ⊢
  simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, Complex.sub_re, h, Complex.zero_re, zero_sub, Complex.neg_re, hp]

section Output

variable {a d n M : ℕ} {N : Superop (Fin a) (Fin d)} {k : ℕ → ℕ}
variable (P : AdaptiveCode (feedbackSchedule N k) (2*n) M)

lemma decoded_success_of_error (hP : P.Valid) (msg : Fin M) {epsilon : ℝ}
    (herror : P.ErrorAtMost epsilon false) (hout : IsDensityMatrix (P.output msg)) :
    1 - epsilon ≤ (P.output msg msg msg).re := by
  let p : Fin M → ℝ := fun i => if i = msg then 1 else 0
  have hp : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; split_ifs <;> norm_num
  have hprob : (∑ i, p i) = 1 := by simp [p]
  have h := herror p hp hprob
  let I : Mat (Fin M) := Matrix.single msg msg 1
  let X := P.output msg
  have hdiff : P.cq p - idealCQ p = I ⊗ₖ (X-I) := by
    simp only [AdaptiveCode.cq, idealCQ, p, apply_ite, Complex.ofReal_one, Complex.ofReal_zero,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub, I, X]
    rfl
  have hI : I.PosSemidef := by
    change (Matrix.single msg msg (1 : ℂ)).PosSemidef
    convert (diagEffect msg).1 using 1 <;> ext <;> simp [Matrix.single_apply]
  have hIh := hI.1
  have hherm : (I ⊗ₖ (X-I)).IsHermitian := by
    change (I ⊗ₖ (X-I))ᴴ = I ⊗ₖ (X-I)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, hIh.eq, hout.1.1.eq]
  have htrace : (I ⊗ₖ (X-I)).trace = 0 := by
    rw [Matrix.trace_kronecker, Matrix.trace_sub, hout.2]
    simp [I]
  have ht := traceNorm_effect hherm htrace (complementary_test (msg,msg))
  rw [complementary_eval (msg,msg) _ htrace] at ht
  have hentry : -((I ⊗ₖ (X-I)) (msg,msg) (msg,msg)).re = 1 - (X msg msg).re := by
    simp [Matrix.kroneckerMap_apply, I]
  rw [hentry] at ht
  unfold AdaptiveCode.error at h
  rw [hdiff] at h
  change 1 - epsilon ≤ (X msg msg).re
  have he : traceNorm (I ⊗ₖ (X-I)) / 2 ≤ epsilon := by convert h using 1
  have hdc : Classical.decEq (Fin M × Fin M) = (inferInstance : DecidableEq (Fin M × Fin M)) := Subsingleton.elim _ _
  rw [hdc] at ht
  linarith only [ht, he]

variable {G : Type} [Fintype G] [Nonempty G] [Nonempty (Fin a)]
variable (U : G → @Matrix.unitaryGroup (Fin a) (Classical.decEq _) _ ℂ _ _)
variable (V : G → @Matrix.unitaryGroup (Fin d) (Classical.decEq _) _ ℂ _ _)

abbrev decodedResource (J : Mat (Fin a × Fin d)) (msg : Fin M) : Mat (Fin M) :=
  P.decode (discardAlice (runWithResource U V P J msg (2*n)))

lemma decoded_trace_order (hP : P.Valid) {J K L : Mat (Fin a × Fin d)}
    (hp : (transposeBob (K+J)).PosSemidef) (hm : (transposeBob (K-J)).PosSemidef)
    (hq : (L+K).PosSemidef) (hn : (L-K).PosSemidef) (msg : Fin M) :
    (decodedResource P U V J msg msg msg).re ≤ (decodedResource P U V L msg msg msg).re := by
  let p := runWithResource U V P J msg (2*n)
  let q := runWithResource U V P K msg (2*n)
  let r := runWithResource U V P L msg (2*n)
  have hqp : (discardAlice q - discardAlice p).PosSemidef := by
    rw [← discardAlice_sub]
    exact discardAlice_psd_of_ppt (run_resource_ppt_order U V P hP hp hm msg _ le_rfl)
  have hrq : (discardAlice r - discardAlice q).PosSemidef := by
    rw [← discardAlice_sub]
    exact channel_psd (as_channel discardAlice_channel) (run_resource_psd_order U V P hP hq hn msg _ le_rfl)
  have hd := as_channel (d₂ := Classical.decEq _) hP.2.2.2.1
  have hle (X Y : Mat _) (h : (Y-X).PosSemidef) : (P.decode X msg msg).re ≤ (P.decode Y msg msg).re := by
    have h' := @channel_psd _ _ _ _ (Classical.decEq _) P.decode hd _ h
    have hsub := @channel_sub _ _ _ _ P.decode hd X Y
    rw [hsub] at h'
    simpa using (Complex.nonneg_iff.mp (h'.diag_nonneg (i := msg))).1
  exact (hle _ _ hqp).trans (hle _ _ hrq)

private lemma re_pow_of_im_zero (z : ℂ) (hz : z.im = 0) (j : ℕ) : (z ^ j).re = z.re ^ j := by
  have h : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
  conv_lhs => rw [← h]
  exact_mod_cast (show ((z.re ^ j : ℝ) : ℂ).re = z.re ^ j from rfl)

lemma decoded_replacement_sum (hP : P.Valid) (S : Mat (Fin d)) (hS : S.PosSemidef) (msg₀ : Fin M) :
    ∑ msg : Fin M, (decodedResource P U V (replacementResource S) msg msg msg).re = S.trace.re ^ n := by
  have hEq (msg : Fin M) : decodedResource P U V (replacementResource S) msg =
      decodedResource P U V (replacementResource S) msg₀ :=
    congrArg P.decode (run_replacement_marginal U V P hP S msg msg₀ _ le_rfl).1
  simp_rw [hEq]
  change ∑ msg : Fin M, ((decodedResource P U V (replacementResource S) msg₀) msg msg).re = _
  have ht := (run_replacement_marginal U V P hP S msg₀ msg₀ (2*n) le_rfl).2
  have htr : (decodedResource P U V (replacementResource S) msg₀).trace = S.trace ^ n := by
    unfold decodedResource
    rw [channel_trace (as_channel hP.2.2.2.1), ht, show (2*n)/2 = n by omega]
  rw [← Complex.re_sum]
  change (decodedResource P U V (replacementResource S) msg₀).trace.re = _
  rw [htr, re_pow_of_im_zero _ (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm]

end Output

end PointFeedback

end CodeOutputLemmas

/-! ## The maximally entangled probe in the channel divergence -/

section ChoiProbeLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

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

section Reindex
variable {I J : Type} [Fintype I] [Fintype J]

lemma cp_reindex (ein : I ≃ A) (eout : J ≃ B) {M : Superop A B} (hM : CP M) :
    CP (fun X : Mat I => (M (X.submatrix ein.symm ein.symm)).submatrix eout eout) := by
  obtain ⟨m,K,hK⟩ := hM
  refine ⟨m, fun j => (K j).submatrix eout ein, ?_⟩
  intro X
  dsimp only
  rw [hK]
  ext p q
  simp only [krausApply, Matrix.sum_apply, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  let L := K j
  have hh : (L * X.submatrix ein.symm ein.symm * Lᴴ).submatrix eout eout =
      L.submatrix eout ein * X * (L.submatrix eout ein)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ eout ein eout,
      ← Matrix.submatrix_mul_equiv _ _ eout ein ein, Matrix.conjTranspose_submatrix]
    congr 2
    ext x y
    simp
  exact congrArg (fun T : Mat J => T p q) hh

end Reindex

abbrev pointUnpad (F : Superop (A × Fin 1) (Fin 1 × B)) : Superop A B :=
  fun X i j => F (X.submatrix Prod.fst Prod.fst) (0,i) (0,j)

lemma pointUnpad_cp {F : Superop (A × Fin 1) (Fin 1 × B)} (hF : CP F) : CP (pointUnpad F) :=
  cp_reindex (Equiv.prodUnique A (Fin 1)).symm (Equiv.uniqueProd B (Fin 1)).symm hF

lemma pointMap_unpad {F : Superop (A × Fin 1) (Fin 1 × B)} : pointMap (pointUnpad F) = F := by
  funext X
  ext p q
  have hp : p.1 = 0 := Subsingleton.elim _ _
  have hq : q.1 = 0 := Subsingleton.elim _ _
  have hx : (show Mat A from fun i j => X (i,0) (j,0)).submatrix (Prod.fst : A × Fin 1 → A) Prod.fst = X := by
    ext u v
    have hu : u.2 = 0 := Subsingleton.elim _ _
    have hv : v.2 = 0 := Subsingleton.elim _ _
    change X (u.1,0) (v.1,0) = X u v
    exact congrArg₂ (fun p q => X p q) (Prod.ext rfl hu.symm) (Prod.ext rfl hv.symm)
  change F _ (0,p.2) (0,q.2) = F X p q
  rw [hx]
  exact congrArg₂ (fun p q => F X p q) (Prod.ext hp.symm rfl) (Prod.ext hq.symm rfl)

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

lemma channelD_resource_le {a d : ℕ} [Nonempty (Fin a)] {N M : Superop (Fin a) (Fin d)}
    (hN : IsChannel N) (hM : CP M) {alpha : ℝ} (halpha : 1 < alpha) :
    simD alpha (choiResource N) (choiResource M) ≤ channelD (sandwichedD alpha) (pointMap N) (pointMap M) := by
  let ein := Equiv.prodCongr (Equiv.refl (Fin a)) (Equiv.prodUnique (Fin a) (Fin 1))
  let eout := Equiv.prodCongr (Equiv.refl (Fin a)) (Equiv.uniqueProd (Fin d) (Fin 1))
  let rho := (entangledPhi (Fin a)).submatrix ein ein
  have hrho : IsDensityMatrix rho := ⟨phi_density.1.submatrix ein, (reindex_trace ein).trans phi_density.2⟩
  let X := idTensorSuperop (pointMap N) rho
  let Y := idTensorSuperop (pointMap M) rho
  have heq (L : Superop (Fin a) (Fin d)) (hL : CP L) :
      idTensorSuperop (pointMap L) rho = (choiResource L).submatrix eout eout := by
    rw [← idTensor_phi hL]
    rfl
  have heqX : X = (choiResource N).submatrix eout eout := heq N (channel_cp (as_channel hN))
  have heqY : Y = (choiResource M).submatrix eout eout := heq M hM
  have hX : IsDensityMatrix X := by
    rw [heqX]
    have h := choiResource_density (as_channel hN)
    exact ⟨h.1.submatrix eout, (reindex_trace eout).trans h.2⟩
  have hY : Y.PosSemidef := by
    rw [heqY]
    exact (positive_resource hM).submatrix eout
  have hX' : X.submatrix eout.symm eout.symm = choiResource N := by
    rw [heqX]
    ext i j
    simp
  have hY' : Y.submatrix eout.symm eout.symm = choiResource M := by
    rw [heqY]
    ext i j
    simp
  have h := sandwiched_channel_mono (as_channel (reindex_channel eout.symm)) halpha hX hY
  change sandwichedD alpha (X.submatrix eout.symm eout.symm) (Y.submatrix eout.symm eout.symm) ≤ _ at h
  rw [hX', hY'] at h
  have hl : simD alpha (choiResource N) (choiResource M) ≤ simD alpha X Y := by
    simpa only [simD_eq] using h
  apply hl.trans
  have hterm : simD alpha X Y ≤ channelD (sandwichedD alpha) (pointMap N) (pointMap M) := by
    unfold channelD
    apply le_trans ?_ (le_iSup _ a)
    apply le_trans ?_ (le_iSup _ ⟨rho, hrho⟩)
    apply Eq.le
    exact congrArg (fun deq : DecidableEq (Fin a × (Fin 1 × Fin d)) =>
      @sandwichedD alpha _ _ deq X Y) (Subsingleton.elim _ _)
  exact hterm

end PointFeedback

end ChoiProbeLemmas

/-! ## Bound on comparison success from the β constraints -/

section ComparisonLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate Topology
open Matrix QAlgorithms Filter
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma replacement_psd {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    {S : Mat B} {V : Mat (A × B)} (hp : ((1 : Mat A) ⊗ₖ S + V).PosSemidef)
    (hm : ((1 : Mat A) ⊗ₖ S - V).PosSemidef) : S.PosSemidef := by
  let u : A := Classical.choice ‹Nonempty A›
  let e := fun i : B => (u,i)
  have hs := hp.add hm
  have he : ((1 : Mat A) ⊗ₖ S + V) + ((1 : Mat A) ⊗ₖ S - V) = (2 : ℝ) • ((1 : Mat A) ⊗ₖ S) := by
    rw [two_smul]
    abel
  rw [he] at hs
  have hs' := hs.smul (show (0 : ℝ) ≤ 1/2 by norm_num)
  have hS : ((1 : Mat A) ⊗ₖ S).PosSemidef := by simpa [smul_smul] using hs'
  have hh := hS.submatrix e
  have hseat : ((1 : Mat A) ⊗ₖ S).submatrix e e = S := by
    ext i j
    simp [e, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  rwa [hseat] at hh

private lemma transposeBob_smul {A B : Type} (c : ℂ) (X : Mat (A × B)) :
    transposeBob (c • X) = c • transposeBob X := rfl

section Code
variable {a d n M : ℕ} {N : Superop (Fin a) (Fin d)} {k : ℕ → ℕ}
variable {G : Type} [Fintype G] [Nonempty G] [Nonempty (Fin a)] [Nonempty (Fin d)]
variable (P : AdaptiveCode (feedbackSchedule N k) (2*n) M)
variable (U : G → @Matrix.unitaryGroup (Fin a) (Classical.decEq _) _ ℂ _ _)
variable (V : G → @Matrix.unitaryGroup (Fin d) (Classical.decEq _) _ ℂ _ _)

lemma comparison_score (hP : P.Valid) (hM : 0 < M) (L : Superop (Fin a) (Fin d))
    (hL : CP L) (hbeta : bipartiteBeta (pointMap L) ≤ 1) :
    ∃ msg : Fin M, (decodedResource P U V (choiResource L) msg msg msg).re ≤ (M : ℝ)⁻¹ := by
  let score (msg : Fin M) := (decodedResource P U V (choiResource L) msg msg msg).re
  let msg₀ : Fin M := ⟨0,hM⟩
  have hlo (t : ℝ) (ht : 1 < t) : ∑ msg, score msg ≤ t ^ n := by
    have hb := (beta_pointChoi L hL).symm.trans_le hbeta
    have hlt : pointBetaChoi L < (t : EReal) := hb.trans_lt (by exact_mod_cast ht)
    obtain ⟨_, ⟨S, W, _, _, hp, hm, hq, hn, rfl⟩, hS⟩ := sInf_lt_iff.mp hlt
    have hSpsd := replacement_psd hq hn
    have htrace : S.trace.re < t := EReal.coe_lt_coe_iff.mp hS
    let J := choiResource L
    let K := (Fintype.card (Fin a) : ℂ)⁻¹ • W
    let R : Mat (Fin a × Fin d) := replacementResource S
    have hp' : (transposeBob (K+J)).PosSemidef := by
      have h := inv_card_smul_psd (A := Fin a) hp
      simpa only [K,J,choiResource, ← smul_add, transposeBob_smul] using h
    have hm' : (transposeBob (K-J)).PosSemidef := by
      have h := inv_card_smul_psd (A := Fin a) hm
      simpa only [K,J,choiResource, ← smul_sub, transposeBob_smul] using h
    have hq' : (R+K).PosSemidef := by
      have h := inv_card_smul_psd (A := Fin a) hq
      dsimp only [R,K,replacementResource]
      rw [← smul_add]
      convert h using 2
      ext i j
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hn' : (R-K).PosSemidef := by
      have h := inv_card_smul_psd (A := Fin a) hn
      dsimp only [R,K,replacementResource]
      rw [← smul_sub]
      convert h using 2
      ext i j
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    calc
      _ ≤ ∑ msg, (decodedResource P U V R msg msg msg).re :=
        Finset.sum_le_sum fun msg _ => decoded_trace_order P U V hP hp' hm' hq' hn' msg
      _ = S.trace.re ^ n := decoded_replacement_sum P U V hP S hSpsd msg₀
      _ ≤ t ^ n := pow_le_pow_left₀ (Complex.nonneg_iff.mp hSpsd.trace_nonneg).1 htrace.le _
  have hsum : ∑ msg, score msg ≤ 1 := by
    have lim : Tendsto (fun t : ℝ => t ^ n) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (((continuous_pow n : Continuous (fun t : ℝ => t ^ n)).continuousAt (x := 1)).mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
    have hm : Set.Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ) := self_mem_nhdsWithin
    filter_upwards [hm] with t ht
    exact hlo t ht
  by_contra! hbad
  have hconst : ∑ _ : Fin M, (M : ℝ)⁻¹ = 1 := by
    simp [show (M : ℝ) ≠ 0 by positivity]
  have hgt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin M)))
    ⟨msg₀, Finset.mem_univ _⟩ (fun i _ => hbad i)
  rw [hconst] at hgt
  exact hsum.not_gt hgt

end Code
end PointFeedback

end ComparisonLemmas

/-! ## Rate bound and optimizations -/

section ConverseLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate Topology
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma penalty_value {alpha epsilon : ℝ} (hepsilon : epsilon < 1) :
    penalty alpha epsilon = ((-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)) : ℝ) : EReal) := by
  unfold penalty logExt
  rw [if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast (show ¬ 1-epsilon ≤ 0 by linarith)),
    EReal.toReal_coe, ← EReal.coe_neg, ← EReal.coe_mul, mul_neg]

private lemma effectProb_diag {I : Type} [Fintype I] (X : Mat I) (i : I) :
    effectProb (Matrix.single i i 1) X = (X i i).re := by
  unfold effectProb
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, Finset.sum_ite_eq]

set_option maxHeartbeats 1800000 in
private lemma code_rate {a d n M : ℕ} [Nonempty (Fin a)] [Nonempty (Fin d)]
    {N : Superop (Fin a) (Fin d)} (hN : IsChannel N) (hn : 0 < n)
    {G : Type} [Fintype G] [Nonempty G]
    (U : G → @Matrix.unitaryGroup (Fin a) (Classical.decEq _) _ ℂ _ _)
    (V : G → @Matrix.unitaryGroup (Fin d) (Classical.decEq _) _ ℂ _ _)
    (hU : OneDesign U) (hcov : ∀ g X, N (unitaryChannel (U g) X) = unitaryChannel (V g) (N X))
    {alpha epsilon : ℝ} (halpha : 1 < alpha) (hepsilon : epsilon < 1)
    {k : ℕ → ℕ} (P : AdaptiveCode (feedbackSchedule N k) (2*n) M)
    (hM : 0 < M) (hP : P.Valid) (herr : P.ErrorAtMost epsilon false)
    (C : Superop (Fin a) (Fin d)) (hC : CP C) (hbeta : bipartiteBeta (pointMap C) ≤ 1) :
    ((Real.logb 2 M / n - (1 / (n : ℝ)) * (-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)) : ℝ) : ℝ) : EReal) ≤
      channelD (sandwichedD alpha) (pointMap N) (pointMap C) := by
  let J := choiResource N
  let K := choiResource C
  have hJ : IsDensityMatrix J := choiResource_density (as_channel hN)
  have hK : K.PosSemidef := positive_resource hC
  refine le_trans ?_ (channelD_resource_le hN hC halpha)
  change _ ≤ simD alpha J K
  by_cases hs : SupportIncluded J K
  · obtain ⟨msg, hmsg⟩ := comparison_score P U V hP hM C hC hbeta
    let X := runWithResource U V P J msg (2*n)
    let Y := runWithResource U V P K msg (2*n)
    obtain ⟨hX, hY, _, hlo⟩ := run_resource_info U V P hP hU hJ hK hs msg halpha (2*n) le_rfl
    rw [show (2*n)/2 = n by omega] at hlo
    let E : Superop ((Fin (P.ma (2*n)) × Fin ((feedbackSchedule N k (2*n)).a)) ×
      (Fin (P.mb (2*n)) × Fin ((feedbackSchedule N k (2*n)).b))) (Fin M) :=
      P.decode ∘ discardAlice
    have hE : IsChannel E := by
      unfold E
      exact as_channel (channel_composition (F := P.decode)
        (as_channel discardAlice_channel) (as_channel hP.2.2.2.1))
    have hEX : IsDensityMatrix (E X) := ⟨channel_psd (as_channel hE) hX.1, (channel_trace (as_channel hE) X).trans hX.2⟩
    have hEY : (E Y).PosSemidef := channel_psd (as_channel hE) hY
    have hreal : E X = P.output msg := by
      have h := runWithResource_exact U V P (channel_cp (as_channel hN)) hcov msg (2*n)
      change P.decode (discardAlice X) = _
      have heq : X = P.state msg (2*n) := by
        refine (congrArg (fun R => runWithResource U V P R msg (2*n)) ?_).trans h
        exact congrArg (fun dec => (Fintype.card (Fin a) : ℂ)⁻¹ • @choi (Fin a) (Fin d) dec N)
          (Subsingleton.elim _ _)
      rw [heq]
      rfl
    let T : Mat (Fin M) := Matrix.single msg msg 1
    have hT : @IsEffect (Fin M) _ (Classical.decEq _) T := by
      convert diagEffect msg using 1 <;> ext <;> simp [T, Matrix.single_apply]
    have hprobZ (Z : Mat (Fin M)) : effectProb T Z = (Z msg msg).re := by
      convert effectProb_diag Z msg using 2 <;> ext <;> simp [T, Matrix.single_apply]
    have hp : 1-epsilon ≤ effectProb T (E X) := by
      rw [hprobZ, hreal]
      exact decoded_success_of_error P hP msg herr (hreal ▸ hEX)
    have hq : effectProb T (E Y) ≤ (M : ℝ)⁻¹ := by
      rw [hprobZ]
      exact hmsg
    have hepos : 0 < 1-epsilon := by linarith
    have hemon := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ)) hepos hp
    have hpen := mul_le_mul_of_nonneg_left hemon (show 0 ≤ alpha/(alpha-1) by positivity)
    have htest : ((Real.logb 2 M + alpha/(alpha-1) * Real.logb 2 (effectProb T (E X)) : ℝ) : EReal) ≤
        simD alpha (E X) (E Y) := measured_lower_bound hEX hEY hT halpha (hepos.trans_le hp) hq
    have hdpi : simD alpha (E X) (E Y) ≤ simD alpha X Y := by
      simpa only [simD_eq] using sandwiched_channel_mono (as_channel hE) halpha hX hY
    have hlower : ((Real.logb 2 M + alpha/(alpha-1) * Real.logb 2 (1-epsilon) : ℝ) : EReal) ≤
        ((n : ℝ) : EReal) * simD alpha J K :=
      (EReal.coe_le_coe_iff.mpr (add_le_add_right hpen _)).trans <|
        htest.trans (hdpi.trans hlo)
    have hfin := (sandwichedD_of_support halpha hJ hK hs).2
    rw [simD_eq alpha J K, hfin, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hlower
    rw [simD_eq alpha J K, hfin, EReal.coe_le_coe_iff]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_div, inv_mul_eq_div, ← sub_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [hlower]
  · rw [simD_eq]
    unfold sandwichedD
    rw [if_pos ⟨halpha, hs⟩]
    exact le_top

end PointFeedback

/-- The finite-use feedback converse for a channel with covariant one-design action. -/
theorem solution {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (N : Superop (Fin a) (Fin d)) (hN : IsChannel N)
    (hcov : HasPointDesign N)
    (n : ℕ) (hn : 0 < n) (epsilon alpha : ℝ)
    (hepsilon : 0 ≤ epsilon ∧ epsilon < 1) (halpha : 1 < alpha) :
    feedbackFinite N n epsilon ≤ pointUpsilon (sandwichedD alpha) N +
      (((1 : ℝ)/n : ℝ) : EReal) * penalty alpha epsilon := by
  classical
  letI : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rcases hcov with ⟨g, gg, U, V, _, _, hU, hc⟩
  letI : Group (Fin g) := gg
  letI : Nonempty (Fin g) := ⟨1⟩
  unfold feedbackFinite
  apply sSup_le
  rintro _ ⟨k, _, rfl⟩
  unfold codeCapacity
  apply sSup_le
  rintro _ ⟨M, hM, P, hP, herr, rfl⟩
  let c : ℝ := (1 / (n : ℝ)) * (-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)))
  let r : ℝ := Real.logb 2 M / n
  rw [PointFeedback.penalty_value hepsilon.2, ← EReal.coe_mul]
  change (r : EReal) ≤ pointUpsilon (sandwichedD alpha) N + (c : EReal)
  have hb : ((r-c : ℝ) : EReal) ≤ pointUpsilon (sandwichedD alpha) N := by
    unfold pointUpsilon upsilon
    apply le_sInf
    rintro _ ⟨F, hF, hbeta, rfl⟩
    let C : Superop (Fin a) (Fin d) := PointFeedback.pointUnpad F
    have heq : pointMap C = F := PointFeedback.pointMap_unpad
    rw [← heq] at hbeta ⊢
    exact PointFeedback.code_rate hN hn U V hU hc halpha hepsilon.2 P hM hP herr C
      (PointFeedback.pointUnpad_cp hF) hbeta
  have h := add_le_add_left hb (c : EReal)
  rw [← EReal.coe_add, sub_add_cancel] at h
  exact h

end ConverseLemmas
