-- Prove2me | solution 1 for DimFreeShadow.app_b_2_label_recovery
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:42:33.103931+00:00
-- url     : https://prove2.me/submissions/809d0625-2a70-4abd-9a1b-52f48bfd4500

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_22.hex_da.Def_QAlgorithms_Papers_Independent_Dependency50_P21
import Definitions.hex_50.hex_fd.Def_WildeQIT_Recover_spectralFun
import Theorems.hex_90.hex_c5.Thm_WildeQIT_Recover_theorem_12_5_1
import Theorems.hex_20.hex_e3.Thm_WildeQIT_Recover_rotatedPetz_channel_completion
import Theorems.hex_77.hex_e1.Thm_QAlgorithms_Papers_Independent_Dependency50_P21_hirschmanDensities
import Theorems.hex_ef.hex_5d.Thm_OCB2012_exists_kraus_of_cj_posSemidef
import Theorems.hex_27.hex_da.Thm_FuchsThesis_Fidelity_eq_3_82
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_61.hex_64.Def_DimFreeShadow_labelRecovery
import Theorems.hex_71.hex_58.Thm_DimFreeShadow_lemma_b_1

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy fidelityPenalty
  rotatedPetz recovery)

namespace W46C

/-! ### Spectral functions -/

section spec

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spec_eq (f : ℝ → ℂ) (X : Matrix n n ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.spectralFunction f X =
      WildeQIT.Recover.spectralFun f X := rfl

theorem spectralFun_congr (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (hfg : ∀ i, f (hX.eigenvalues i) = g (hX.eigenvalues i)) :
    WildeQIT.Recover.spectralFun f X = WildeQIT.Recover.spectralFun g X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; exact hfg i
  · rfl

theorem cfc_eq_spectralFun (f : ℝ → ℝ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc f X = WildeQIT.Recover.spectralFun (fun x => (f x : ℂ)) X := by
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

theorem imaginaryPower_eq (X : Matrix n n ℂ) (t : ℝ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower X t =
      WildeQIT.Recover.supportPow X ((t : ℂ) * Complex.I) := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower
    WildeQIT.Recover.supportPow
  rw [spec_eq]
  congr 1
  funext x
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryScalar
  split_ifs
  · rfl
  · congr 1; push_cast; ring

theorem sqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = WildeQIT.Recover.supportPow X (1 / 2) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

theorem invsqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc (fun x : ℝ => (Real.sqrt x)⁻¹) X = WildeQIT.Recover.supportPow X (-(1 / 2)) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

end spec

end W46C

namespace W46C

/-! ### Channels -/

section chan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A Kraus channel as a `QChannel`. -/
def toQ {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E) :
    WildeQIT.QChannel I J :=
  { ι := Fin m, K := E, complete := hE }

theorem toQ_apply {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix I I ℂ) : (toQ E hE).apply X = QAlgorithms.krausApply E X := rfl

theorem isChannel_of_Q (R : WildeQIT.QChannel J I) : QAlgorithms.IsChannel R.apply := by
  refine ⟨Fintype.card R.ι, fun j => R.K ((Fintype.equivFin R.ι).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← R.complete]
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => (R.K i)ᴴ * R.K i))
  · intro ρ
    unfold QAlgorithms.krausApply WildeQIT.QChannel.apply
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => R.K i * ρ * (R.K i)ᴴ)).symm

theorem kraus_psd {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (X : Matrix I I ℂ)
    (hX : X.PosSemidef) : (QAlgorithms.krausApply E X).PosSemidef := by
  unfold QAlgorithms.krausApply
  exact Matrix.posSemidef_sum _ (fun j _ => hX.mul_mul_conjTranspose_same (E j))

theorem kraus_single_apply {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (i j : I) (k l : J) :
    QAlgorithms.krausApply E (Matrix.single i j 1) k l = ∑ r, E r k i * star (E r l j) := by
  unfold QAlgorithms.krausApply
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have h1 : ∀ b, (E r * Matrix.single i j (1 : ℂ)) k b = if j = b then E r k i else 0 := by
    intro b
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply]
    by_cases hb : j = b
    · subst hb; simp
    · simp [hb]
  rw [Matrix.mul_apply]
  simp_rw [h1]
  simp [Matrix.conjTranspose_apply]

theorem sum3_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

theorem channelAdjoint_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.adjointMap (toQ E hE) X := by
  ext i j
  have lhs : QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint
      (QAlgorithms.krausApply E) X i j = ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    simp only [QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [kraus_single_apply, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    simp [Complex.star_def]
  have rhs : WildeQIT.Recover.adjointMap (toQ E hE) X i j =
      ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    unfold WildeQIT.Recover.adjointMap
    simp only [toQ, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [sum3_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro r _
    ring
  rw [lhs, rhs]

theorem petz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.petz σ (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.petzMap σ (toQ E hE) X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.petz WildeQIT.Recover.petzMap
  simp only
  rw [sqrt_eq_supportPow σ hσ, invsqrt_eq_supportPow _ (kraus_psd E σ hσ), channelAdjoint_eq E hE,
    toQ_apply]

theorem rotatedPetz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (t : ℝ) (X : Matrix J J ℂ) :
    rotatedPetz σ (QAlgorithms.krausApply E) t X =
      WildeQIT.Recover.rotatedPetz σ (toQ E hE) t X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.rotatedPetz
    WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU
  rw [imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq,
    petz_eq E hE σ hσ, toQ_apply]
  have e1 : ((-t : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := rfl
  have e2 : -(((-t : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by push_cast; ring
  have e3 : ((-t : ℝ) : ℂ) * Complex.I = -((t : ℂ) * Complex.I) := by push_cast; ring
  rw [e2, e3]

end chan

end W46C

namespace W46C

/-! ### Jensen's inequality for `Tr √·` -/

section jensen

variable {n : Type} [Fintype n] [DecidableEq n]

noncomputable def gTr (Y : Matrix n n ℂ) : ℝ := (CFC.sqrt Y).trace.re

theorem re_trace_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have h1 : (Y - X).PosSemidef := Matrix.le_iff.mp h
  have h2 := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at h2
  linarith

theorem gTr_concave : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr := by
  have h := CFC.concaveOn_sqrt (A := Matrix n n ℂ)
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h2 := h.2 hx hy ha hb hab
  have h3 := re_trace_mono h2
  simp only [smul_eq_mul]
  unfold gTr
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul] at h3
  exact h3

theorem gTr_cont : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)) := by
  have h := CFC.continuousOn_sqrt (A := Matrix n n ℂ)
  have hc : Continuous (fun Y : Matrix n n ℂ => Y.trace.re) :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  exact hc.comp_continuousOn h

theorem ici_closed : IsClosed (Set.Ici (0 : Matrix n n ℂ)) := isClosed_Ici

theorem jensen_hyp (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr)
    (hcc : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)))
    (hcl : IsClosed (Set.Ici (0 : Matrix n n ℂ)))
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  hc.le_map_integral hcc hcl (Filter.Eventually.of_forall hf0) hfi hgi

theorem jensen_gTr (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  jensen_hyp μ f gTr_concave gTr_cont ici_closed hf0 hfi hgi

end jensen

end W46C

namespace W46C

/-! ### The probability measure `β₀(t) dt` -/

section meas

open scoped ENNReal NNReal

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem betaZero_cont : Continuous betaZero := by
  unfold betaZero
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  have := Real.cosh_pos (Real.pi * t)
  positivity

theorem betaZero_nonneg (t : ℝ) : 0 ≤ betaZero t :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.1 t

theorem betaZero_int : Integrable betaZero :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.1

theorem betaZero_one : ∫ t : ℝ, betaZero t = 1 :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.2

/-- `β₀(t) dt` as a measure. -/
noncomputable def μβ : Measure ℝ := volume.withDensity (fun t => ((betaZero t).toNNReal : ℝ≥0∞))

theorem betaZero_nn_meas : Measurable (fun t => (betaZero t).toNNReal) :=
  (betaZero_cont.measurable).real_toNNReal

instance : IsProbabilityMeasure μβ := by
  constructor
  unfold μβ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal betaZero_int
    (Filter.Eventually.of_forall betaZero_nonneg)
  rw [betaZero_one, ENNReal.ofReal_one] at h
  rw [show (fun t => ((betaZero t).toNNReal : ℝ≥0∞)) = fun t => ENNReal.ofReal (betaZero t) from rfl]
  exact h.symm

theorem integral_μβ (F : ℝ → ℂ) : ∫ t, F t ∂μβ = ∫ t, (betaZero t : ℂ) * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), Complex.real_smul]

theorem integral_μβ_real (F : ℝ → ℝ) : ∫ t, F t ∂μβ = ∫ t, betaZero t * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), smul_eq_mul]

end meas

/-! ### Matrix-valued integrals -/

section matint

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_eq_sum (M : Matrix n n ℂ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [hi]
  · simp

theorem int_of_entries (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ)
    (h : ∀ i j, Integrable (fun t => f t i j) μ) : Integrable f μ := by
  have e : f = fun t => ∑ i, ∑ j, f t i j • Matrix.single i j (1 : ℂ) := by
    funext t; exact matrix_eq_sum (f t)
  rw [e]
  refine integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ?_))
  exact (h i j).smul_const _

theorem integral_entry (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ) (hf : Integrable f μ) (i j : n) :
    (∫ t, f t ∂μ) i j = ∫ t, f t i j ∂μ := by
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have := L.integral_comp_comm hf
  exact this.symm

end matint

end W46C

namespace W46C

/-! ### Bounded continuous matrix families -/

section bdd

variable {m m' m'' : Type} [Fintype m] [Fintype m'] [Fintype m''] [DecidableEq m]
  [DecidableEq m'] [DecidableEq m'']

/-- Entrywise bounded and continuous families of matrices. -/
def BC (F : ℝ → Matrix m m' ℂ) : Prop :=
  (∀ i j, Continuous fun t => F t i j) ∧ ∃ K : ℝ, ∀ t i j, ‖F t i j‖ ≤ K

theorem BC.const (A : Matrix m m' ℂ) : BC (fun _ : ℝ => A) := by
  refine ⟨fun i j => continuous_const, ?_⟩
  refine ⟨∑ i, ∑ j, ‖A i j‖, fun _ i j => ?_⟩
  have h1 : ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
    Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
  linarith

theorem BC.mul {F : ℝ → Matrix m m' ℂ} {G : ℝ → Matrix m' m'' ℂ} (hF : BC F) (hG : BC G) :
    BC (fun t => F t * G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun k _ => (hFc i k).mul (hGc k j))
  · refine ⟨Fintype.card m' * (KF * KG), fun t i j => ?_⟩
    beta_reduce
    rw [Matrix.mul_apply]
    calc ‖∑ k, F t i k * G t k j‖ ≤ ∑ k, ‖F t i k * G t k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : m', KF * KG := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (hKF t i k) (hKG t k j) (norm_nonneg _) (le_trans (norm_nonneg _) (hKF t i k))
      _ = Fintype.card m' * (KF * KG) := by simp [Finset.sum_const, Finset.card_univ]

theorem BC.add {F G : ℝ → Matrix m m' ℂ} (hF : BC F) (hG : BC G) : BC (fun t => F t + G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, KF + KG, fun t i j => ?_⟩
  · simp only [Matrix.add_apply]; exact (hFc i j).add (hGc i j)
  · beta_reduce
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hKF t i j) (hKG t i j))

theorem BC.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → Matrix m m' ℂ) (h : ∀ k ∈ s, BC (F k)) :
    BC (fun t => ∑ k ∈ s, F k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BC.const (0 : Matrix m m' ℂ)
  | insert a s ha ih =>
    have e : (fun t => ∑ k ∈ insert a s, F k t) = fun t => F a t + ∑ k ∈ s, F k t := by
      funext t; rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem BC.conjT {F : ℝ → Matrix m m' ℂ} (hF : BC F) : BC (fun t => (F t)ᴴ) := by
  obtain ⟨hFc, K, hK⟩ := hF
  refine ⟨fun i j => ?_, K, fun t i j => ?_⟩
  · simp only [Matrix.conjTranspose_apply]; exact (hFc j i).star
  · beta_reduce
    rw [Matrix.conjTranspose_apply, norm_star]; exact hK t j i

theorem BC.spectralFun (X : Matrix m m ℂ) (c : ℝ → ℝ → ℂ) (hc : ∀ x, Continuous fun s => c s x)
    (hb : ∀ s x, ‖c s x‖ ≤ 1) :
    BC (fun s => WildeQIT.Recover.spectralFun (c s) X) := by
  by_cases hX : X.IsHermitian
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun s =>
        (hX.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun i => c s (hX.eigenvalues i)) *
          (hX.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_pos hX]
    rw [e]
    refine ((BC.const _).mul ⟨fun i j => ?_, 1, fun s i j => ?_⟩).mul (BC.const _)
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hc _
      · exact continuous_const
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hb _ _
      · simp
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun _ => (0 : Matrix m m ℂ) := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_neg hX]
    rw [e]; exact BC.const _

theorem BC.supportPowI (X : Matrix m m ℂ) (a : ℝ) :
    BC (fun t : ℝ => WildeQIT.Recover.supportPow X (((a * t : ℝ) : ℂ) * Complex.I)) := by
  unfold WildeQIT.Recover.supportPow
  apply BC.spectralFun X (fun t x => if x = 0 then 0 else
    Complex.exp ((((a * t : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)))
  · intro x
    by_cases hx : x = 0
    · simp only [hx, if_true]; exact continuous_const
    · simp only [hx, if_false]; fun_prop
  · intro s x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, if_false]
      rw [Complex.norm_exp]
      have : ((((a * s : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [this, Real.exp_zero]

end bdd

end W46C

namespace W46C

section bcpetz

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem BC.adjointMap (N : WildeQIT.QChannel I J) {F : ℝ → Matrix J J ℂ} (hF : BC F) :
    BC (fun t => WildeQIT.Recover.adjointMap N (F t)) := by
  unfold WildeQIT.Recover.adjointMap
  exact BC.sum _ _ (fun i _ => ((BC.const _).mul hF).mul (BC.const _))

theorem BC_rotatedPetz (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (Y : Matrix J J ℂ) :
    BC (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) := by
  have e : (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) = fun t =>
      WildeQIT.Recover.supportPow τ ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) *
        (WildeQIT.Recover.supportPow τ (1 / 2) *
          WildeQIT.Recover.adjointMap N
            (WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2)) *
              (WildeQIT.Recover.supportPow (N.apply τ) ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) * Y *
                WildeQIT.Recover.supportPow (N.apply τ) ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I)) *
              WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2))) *
          WildeQIT.Recover.supportPow τ (1 / 2)) *
        WildeQIT.Recover.supportPow τ ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    have e1 : (((-(t / 2) : ℝ)) : ℂ) * Complex.I = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e2 : -((((-(t / 2) : ℝ)) : ℂ) * Complex.I) = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e3 : (((t / 2 : ℝ)) : ℂ) * Complex.I = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e4 : -((((t / 2 : ℝ)) : ℂ) * Complex.I) = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e2, e1, e4, e3]
  rw [e]
  refine ((BC.supportPowI τ _).mul ?_).mul (BC.supportPowI τ _)
  refine ((BC.const _).mul ?_).mul (BC.const _)
  refine BC.adjointMap N ?_
  refine ((BC.const _).mul ?_).mul (BC.const _)
  exact ((BC.supportPowI _ _).mul (BC.const _)).mul (BC.supportPowI _ _)

end bcpetz

end W46C

namespace W46C

/-! ### Spectral calculus identities -/

section specalg

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectralFun_mul (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun f X * WildeQIT.Recover.spectralFun g X =
      WildeQIT.Recover.spectralFun (fun x => f x * g x) X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX, dif_pos hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  calc U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * Uᴴ *
        (U * Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ)
      = U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f (hX.eigenvalues i) * g (hX.eigenvalues i)) * Uᴴ := by
        rw [hUU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem spectralFun_id (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun x => (x : ℂ)) X = X := by
  have h := cfc_eq_spectralFun (fun x => x) X hX
  rw [← h]
  exact cfc_id' ℝ X

theorem spectralFun_one (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun _ => (1 : ℂ)) X = 1 := by
  have h := cfc_eq_spectralFun (fun _ => (1 : ℝ)) X hX
  simp only [Complex.ofReal_one] at h
  rw [← h]
  exact cfc_const_one ℝ X

theorem supportProj_idem (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.supportProj X * WildeQIT.Recover.supportProj X =
      WildeQIT.Recover.supportProj X := by
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  congr 1
  funext x
  split_ifs <;> simp

theorem supportProj_herm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (WildeQIT.Recover.supportProj X).IsHermitian := by
  unfold WildeQIT.Recover.supportProj
  have h := cfc_eq_spectralFun (fun x => if x = 0 then 0 else 1) X hX
  have e : (fun x : ℝ => (((if x = 0 then 0 else 1 : ℝ)) : ℂ)) =
      fun x => if x = 0 then 0 else 1 := by
    funext x; split_ifs <;> simp
  rw [e] at h
  rw [← h]
  exact (cfc_predicate (fun x : ℝ => if x = 0 then 0 else 1) X : IsSelfAdjoint _)

/-- `X (1 - P) = 0` for `P` the support projection of `X`. -/
theorem mul_one_sub_supportProj (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X * (1 - WildeQIT.Recover.supportProj X) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs => rw [show X * WildeQIT.Recover.supportProj X =
    WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) X * WildeQIT.Recover.supportProj X by
      rw [spectralFun_id X hX]]
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  have e : (fun x : ℝ => (x : ℂ) * if x = 0 then 0 else 1) = fun x : ℝ => (x : ℂ) := by
    funext x; split_ifs with h <;> simp [h]
  rw [e, spectralFun_id X hX, sub_self]

theorem supp_of_PXP (P X : Matrix n n ℂ) (hP : P * P = P) (h : P * X * P = X) : P * X = X := by
  calc P * X = P * (P * X * P) := by rw [h]
    _ = (P * P) * X * P := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hP, h]

end specalg

end W46C

namespace W46C

/-! ### Channels: trace, positivity, supports, completions -/

section chanfacts

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Q_trace (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) : (R.apply X).trace = X.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ i, (R.K i * X * (R.K i)ᴴ).trace = ((R.K i)ᴴ * R.K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, R.complete, Matrix.one_mul]

theorem Q_psd (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) (hX : X.PosSemidef) :
    (R.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same (R.K i))

theorem supportProj_mul_of_supp (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : WildeQIT.Recover.SuppSubset A B) :
    WildeQIT.Recover.supportProj B * A = A := by
  set P := WildeQIT.Recover.supportProj B with hP
  have hBP : B * (1 - P) = 0 := mul_one_sub_supportProj B hB
  have hAP : A * (1 - P) = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : (1 - P) *ᵥ v ∈ LinearMap.ker (Matrix.toLin' B) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBP, Matrix.zero_mulVec]
    have := h hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at this
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact this
  have hPh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub (supportProj_herm B hB)
  have h2 : (1 - P) * A = 0 := by
    have := congrArg Matrix.conjTranspose hAP
    rw [Matrix.conjTranspose_mul, hPh.eq, hA.eq, Matrix.conjTranspose_zero] at this
    exact this
  rw [Matrix.sub_mul, Matrix.one_mul] at h2
  exact (sub_eq_zero.mp h2).symm

/-- The completed rotated Petz channel. -/
theorem completion (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J) (t : ℝ)
    (a0 : I) :
    ∃ R : WildeQIT.QChannel J I,
      (∀ Q : Matrix J J ℂ, R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)) ∧
      (∀ Q : Matrix J J ℂ, WildeQIT.Recover.supportProj (N.apply τ) * Q = Q →
        R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q) := by
  obtain ⟨R, h1, -, h3⟩ := WildeQIT.Recover.rotatedPetz_channel_completion τ hτ N t a0
  exact ⟨R, h1, h3⟩

theorem rotatedPetz_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).trace = Q.trace := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ, Q_trace]

theorem rotatedPetz_psd (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q)
    (hQp : Q.PosSemidef) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).PosSemidef := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ]
  exact Q_psd R Q hQp

theorem completed_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) :
    (WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)).trace = Q.trace := by
  obtain ⟨R, h1, -⟩ := completion τ hτ N t a0
  rw [← h1 Q, Q_trace]

end chanfacts

end W46C

namespace W46C

section rec

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem BC.int_beta {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => (betaZero t : ℂ) * F t i j) := by
  obtain ⟨hc, K, hK⟩ := hF
  have hb : Integrable (fun t => (betaZero t : ℂ)) := betaZero_int.ofReal
  exact hb.mul_bdd (c := K) (hc i j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem BC.int_μβ {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => F t i j) μβ := by
  obtain ⟨hc, K, hK⟩ := hF
  exact Integrable.of_bound (hc i j).aestronglyMeasurable K
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem recovery_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) (i j : I) :
    recovery τ (QAlgorithms.krausApply E) Q i j =
      ∫ t, (betaZero t : ℂ) * WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q i j := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.recovery
  simp only [rotatedPetz_eq E hE τ hτ]

theorem integral_beta_const (c : ℂ) : ∫ t, (betaZero t : ℂ) * c = c := by
  rw [integral_mul_const, integral_complex_ofReal, betaZero_one]
  simp

theorem recovery_trace_gen {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace =
      ∫ t, (betaZero t : ℂ) * (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace := by
  have hF := BC_rotatedPetz τ (toQ E hE) Q
  rw [Matrix.trace]
  simp only [Matrix.diag, recovery_eq E hE τ hτ]
  rw [← integral_finset_sum _ (fun i _ => BC.int_beta hF i i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [Matrix.trace, Finset.mul_sum]
  rfl

theorem recovery_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ)
    (hQ : WildeQIT.Recover.supportProj ((toQ E hE).apply τ) * Q = Q) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace = Q.trace := by
  rw [recovery_trace_gen E hE τ hτ]
  have htr : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace = Q.trace :=
    fun t => rotatedPetz_trace τ hτ (toQ E hE) (t / 2) a0 Q hQ
  simp_rw [htr]
  exact integral_beta_const _

end rec

end W46C

namespace W46C

section avgchan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem rp_add (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (Q1 Q2 : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (Q1 + Q2) =
      WildeQIT.Recover.rotatedPetz τ N t Q1 + WildeQIT.Recover.rotatedPetz τ N t Q2 := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem rp_smul (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (c : ℂ)
    (Q : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (c • Q) = c • WildeQIT.Recover.rotatedPetz τ N t Q := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The Choi matrix of a Kraus channel is positive semidefinite. -/
theorem cj_Q_psd (R : WildeQIT.QChannel J I) :
    (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2).PosSemidef := by
  have e : (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) =
      ∑ m, (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1)) *
        (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1))ᴴ := by
    ext r c
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      WildeQIT.QChannel.apply, Finset.univ_unique, Finset.sum_singleton, star_star]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single c.1]
      · simp [Matrix.single_apply, mul_comm]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _
        simp [Matrix.single_apply, Ne.symm hb]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose _)

end avgchan

end W46C

namespace W46C

section avg2

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem ext_of_trace_mul {k : Type} [Fintype k] [DecidableEq k] (A B : Matrix k k ℂ)
    (h : ∀ X : Matrix k k ℂ, (A * X).trace = (B * X).trace) : A = B := by
  ext a b
  have := h (Matrix.single b a 1)
  have e : ∀ K : Matrix k k ℂ, (K * Matrix.single b a 1).trace = K a b := by
    intro K
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [e, e] at this
  exact this

/-- The averaged completed map. -/
noncomputable def Ravg {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (a0 : I) (Q : Matrix J J ℂ) : Matrix I I ℂ :=
  recovery τ (QAlgorithms.krausApply E) Q +
    Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) •
      Matrix.single a0 a0 (1 : ℂ)

theorem recovery_add {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q1 Q2 : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (Q1 + Q2) =
      recovery τ (QAlgorithms.krausApply E) Q1 + recovery τ (QAlgorithms.krausApply E) Q2 := by
  ext i j
  rw [Matrix.add_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ,
    ← integral_add (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q1) i j)
      (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q2) i j)]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_add, Matrix.add_apply, mul_add]

theorem recovery_smul {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (c : ℂ) (Q : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (c • Q) =
      c • recovery τ (QAlgorithms.krausApply E) Q := by
  ext i j
  rw [Matrix.smul_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, smul_eq_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_smul, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def RavgL {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun Q := Ravg E hE τ a0 Q
  map_add' Q1 Q2 := by
    unfold Ravg
    rw [recovery_add E hE τ hτ, Matrix.mul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c Q := by
    unfold Ravg
    rw [recovery_smul E hE τ hτ, Matrix.mul_smul, Matrix.trace_smul, smul_add, smul_assoc,
      RingHom.id_apply]

theorem Ravg_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ) :
    (Ravg E hE τ a0 Q).trace = Q.trace := by
  unfold Ravg
  rw [Matrix.trace_add, recovery_trace_gen E hE τ hτ, Matrix.trace_smul]
  have h1 : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace =
      Q.trace - Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) := by
    intro t
    have := completed_trace τ hτ (toQ E hE) (t / 2) a0 Q
    rw [Matrix.trace_add, Matrix.trace_smul] at this
    have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single_apply]
    rw [hs, smul_eq_mul, mul_one] at this
    rw [← this]; ring
  simp_rw [h1]
  rw [integral_beta_const]
  have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
    simp [Matrix.trace, Matrix.single_apply]
  rw [hs, smul_eq_mul, mul_one]
  ring

end avg2

end W46C

namespace W46D

/-! ### Basis independence of spectral functions -/

section sfu

variable {n : Type} [Fintype n] [DecidableEq n]

theorem aeval_diag (p : Polynomial ℂ) (e : n → ℂ) :
    Polynomial.aeval (Matrix.diagonal e) p = Matrix.diagonal (fun i => p.eval (e i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Matrix.diagonal_add]
    congr 1
    funext i
    rw [Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Polynomial.eval_monomial]
    rfl

theorem conj_pow (V D : Matrix n n ℂ) (hV : Vᴴ * V = 1) (m : ℕ) :
    (V * D * Vᴴ) ^ m = V * D ^ m * Vᴴ := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  induction m with
  | zero => simp [hV']
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ m * Vᴴ * (V * D * Vᴴ) = V * D ^ m * (Vᴴ * V) * D * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ m * D) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem aeval_conj (p : Polynomial ℂ) (V D : Matrix n n ℂ) (hV : Vᴴ * V = 1) :
    Polynomial.aeval (V * D * Vᴴ) p = V * Polynomial.aeval D p * Vᴴ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, conj_pow V D hV,
      Algebra.algebraMap_eq_smul_one]
    simp only [smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem sf_unique (f : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (d : n → ℝ)
    (hXd : X = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    WildeQIT.Recover.spectralFun f X = V * Matrix.diagonal (fun i => f (d i)) * Vᴴ := by
  classical
  set S : Finset ℝ := Finset.image d Finset.univ ∪ Finset.image hX.eigenvalues Finset.univ
    with hS
  set p : Polynomial ℂ := Lagrange.interpolate S (fun x : ℝ => (x : ℂ)) (fun x => f x) with hp
  have hinj : Set.InjOn (fun x : ℝ => (x : ℂ)) (S : Set ℝ) :=
    fun x _ y _ h => Complex.ofReal_injective h
  have hpS : ∀ x ∈ S, p.eval (x : ℂ) = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (fun x => f x) hinj hx
  have key : ∀ W : Matrix n n ℂ, Wᴴ * W = 1 → ∀ e : n → ℝ, (∀ i, e i ∈ S) →
      Polynomial.aeval (W * Matrix.diagonal (fun i => (e i : ℂ)) * Wᴴ) p =
        W * Matrix.diagonal (fun i => f (e i)) * Wᴴ := by
    intro W hW e he
    rw [aeval_conj p W _ hW, aeval_diag,
      show (fun i => p.eval ((e i : ℂ))) = (fun i => f (e i)) from funext (fun i => hpS _ (he i))]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hXU : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h := W46C.spectralFun_id X hX
    unfold WildeQIT.Recover.spectralFun at h
    rw [dif_pos hX] at h
    exact h.symm
  have h1 : WildeQIT.Recover.spectralFun f X = Polynomial.aeval X p := by
    unfold WildeQIT.Recover.spectralFun
    rw [dif_pos hX]
    conv_rhs => rw [hXU]
    rw [key U hUU hX.eigenvalues (fun i => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  rw [h1]
  conv_lhs => rw [hXd]
  exact key V hV d (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end sfu

end W46D

namespace W46D

/-! ### Block-Kronecker operators `Σ_a |a⟩⟨a| ⊗ G_a ⊗ R` and their spectral functions -/

section bk

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

def BK (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then G p.1 p.2.1 q.2.1 * R p.2.2 q.2.2 else 0

theorem BK_apply (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) (p q : A × (κ × γ)) :
    BK G R p q = if p.1 = q.1 then G p.1 p.2.1 q.2.1 * R p.2.2 q.2.2 else 0 := rfl

theorem BK_mul (G G' : A → Matrix κ κ ℂ) (R R' : Matrix γ γ ℂ) :
    BK G R * BK G' R' = BK (fun a => G a * G' a) (R * R') := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [BK_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    by_cases h : a = a'
    · subst h
      simp only [if_true, Fintype.sum_prod_type, Matrix.mul_apply]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    · simp [h]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [Ne.symm hb]
  · simp

theorem BK_conjT (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    (BK G R)ᴴ = BK (fun a => (G a)ᴴ) Rᴴ := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [Matrix.conjTranspose_apply, BK_apply]
  by_cases h : a = a'
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

theorem BK_one : BK (fun _ : A => (1 : Matrix κ κ ℂ)) (1 : Matrix γ γ ℂ) = 1 := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    by_cases hk : k = k' <;> by_cases hc : c = c' <;> simp [hk, hc]
  · simp [h]

theorem BK_diag (l : A → κ → ℂ) (m : γ → ℂ) :
    BK (fun a => Matrix.diagonal (l a)) (Matrix.diagonal m) =
      Matrix.diagonal (fun p : A × (κ × γ) => l p.1 p.2.1 * m p.2.2) := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    by_cases hk : k = k' <;> by_cases hc : c = c' <;> simp [hk, hc]
  · simp [h]

theorem herm_eq_spec {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
        (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := W46C.spectralFun_id X hX
  unfold WildeQIT.Recover.spectralFun at h
  rw [dif_pos hX] at h
  exact h.symm

theorem unitary_cT_mul {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem sf_BK (g : ℝ → ℂ) (hg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x * y) = g x * g y)
    (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (R : Matrix γ γ ℂ) (hR : R.PosSemidef) :
    WildeQIT.Recover.spectralFun g (BK C R) =
      BK (fun a => WildeQIT.Recover.spectralFun g (C a)) (WildeQIT.Recover.spectralFun g R) := by
  set U : A → Matrix κ κ ℂ := fun a => ((hC a).1.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set V : Matrix γ γ ℂ := (hR.1.eigenvectorUnitary : Matrix γ γ ℂ) with hV
  set d : A × (κ × γ) → ℝ := fun p => (hC p.1).1.eigenvalues p.2.1 * hR.1.eigenvalues p.2.2 with hd
  have hW : (BK U V)ᴴ * BK U V = 1 := by
    rw [BK_conjT, BK_mul, ← BK_one]
    congr 1
    · funext a; exact unitary_cT_mul (C a) (hC a).1
    · exact unitary_cT_mul R hR.1
  have hdiag : Matrix.diagonal (fun p : A × (κ × γ) => ((d p : ℝ) : ℂ)) =
      BK (fun a => Matrix.diagonal (fun k => (((hC a).1.eigenvalues k : ℝ) : ℂ)))
        (Matrix.diagonal (fun c => ((hR.1.eigenvalues c : ℝ) : ℂ))) := by
    rw [BK_diag]; congr 1; funext p; simp [hd]
  have hBK : BK C R = BK U V * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * (BK U V)ᴴ := by
    rw [hdiag, BK_conjT, BK_mul, BK_mul]
    congr 1
    · funext a; exact herm_eq_spec (C a) (hC a).1
    · exact herm_eq_spec R hR.1
  have hherm : (BK C R).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [BK_conjT]
    congr 1
    · funext a; exact (hC a).1.eq
    · exact hR.1.eq
  rw [sf_unique g (BK C R) hherm (BK U V) hW d hBK]
  have hgd : Matrix.diagonal (fun p : A × (κ × γ) => g (d p)) =
      BK (fun a => Matrix.diagonal (fun k => g ((hC a).1.eigenvalues k)))
        (Matrix.diagonal (fun c => g (hR.1.eigenvalues c))) := by
    rw [BK_diag]; congr 1; funext p
    exact hg _ _ ((hC p.1).eigenvalues_nonneg _) (hR.eigenvalues_nonneg _)
  rw [hgd, BK_conjT, BK_mul, BK_mul]
  congr 1
  · funext a
    unfold WildeQIT.Recover.spectralFun
    rw [dif_pos (hC a).1]
  · unfold WildeQIT.Recover.spectralFun
    rw [dif_pos hR.1]

end bk

end W46D

namespace W46D

/-! ### Kronecker products, label-block-diagonal operators, the partial trace -/

section kron

open scoped Kronecker

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem sf_kron (g : ℝ → ℂ) (hg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x * y) = g x * g y)
    (B : Matrix κ κ ℂ) (hB : B.PosSemidef) (R : Matrix γ γ ℂ) (hR : R.PosSemidef) :
    WildeQIT.Recover.spectralFun g (B ⊗ₖ R) =
      WildeQIT.Recover.spectralFun g B ⊗ₖ WildeQIT.Recover.spectralFun g R := by
  set U : Matrix κ κ ℂ := (hB.1.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set V : Matrix γ γ ℂ := (hR.1.eigenvectorUnitary : Matrix γ γ ℂ) with hV
  set d : κ × γ → ℝ := fun p => hB.1.eigenvalues p.1 * hR.1.eigenvalues p.2 with hd
  have hW : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unitary_cT_mul B hB.1,
      unitary_cT_mul R hR.1, Matrix.one_kronecker_one]
  have hdiag : Matrix.diagonal (fun p : κ × γ => ((d p : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => ((hB.1.eigenvalues k : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun c => ((hR.1.eigenvalues c : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext p; simp [hd]
  have hK : B ⊗ₖ R = (U ⊗ₖ V) * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    rw [hdiag, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← herm_eq_spec B hB.1, ← herm_eq_spec R hR.1]
  have hherm : (B ⊗ₖ R).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_kronecker, hB.1.eq, hR.1.eq]
  rw [sf_unique g (B ⊗ₖ R) hherm (U ⊗ₖ V) hW d hK]
  have hgd : Matrix.diagonal (fun p : κ × γ => g (d p)) =
      Matrix.diagonal (fun k => g (hB.1.eigenvalues k)) ⊗ₖ
        Matrix.diagonal (fun c => g (hR.1.eigenvalues c)) := by
    rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext p
    exact hg _ _ (hB.eigenvalues_nonneg _) (hR.eigenvalues_nonneg _)
  rw [hgd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hB.1, dif_pos hR.1]

/-- Operators block diagonal in the label register. -/
def BD (F : A → Matrix (κ × γ) (κ × γ) ℂ) : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

theorem BD_mul (F F' : A → Matrix (κ × γ) (κ × γ) ℂ) :
    BD F * BD F' = BD (fun a => F a * F' a) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [BD, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    by_cases h : a = a'
    · subst h; simp only [if_true]; rw [Matrix.mul_apply]
    · simp [h]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro y _
    simp [Ne.symm hb]
  · simp

theorem BK_eq_BD (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    BK G R = BD (fun a => G a ⊗ₖ R) := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, BD, Matrix.of_apply, Matrix.kronecker_apply]

theorem traceLeft_BK (C : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    QAlgorithms.traceLeft (α := A) (β := κ × γ) (BK C R) = (∑ a, C a) ⊗ₖ R := by
  ext ⟨k, c⟩ ⟨k', c'⟩
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, BK_apply, if_true, Matrix.kronecker_apply,
    Matrix.sum_apply, Finset.sum_mul]

theorem chAdj_traceLeft (Y : Matrix (κ × γ) (κ × γ) ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint
      (QAlgorithms.traceLeft (α := A) (β := κ × γ)) Y = BD (fun _ => Y) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint, BD, Matrix.of_apply,
    QAlgorithms.traceLeft, Matrix.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · by_cases h : a = a'
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro l _ hl
      apply mul_eq_zero_of_left
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    apply mul_eq_zero_of_left
    simp [Ne.symm hk]
  · simp

theorem kron_one_sandwich (M M' : Matrix κ κ ℂ) (X : Matrix (κ × γ) (κ × γ) ℂ) (k k' : κ)
    (c c' : γ) :
    ((M ⊗ₖ (1 : Matrix γ γ ℂ)) * X * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) (k, c) (k', c') =
      (M * (Matrix.of fun i j => X (i, c) (j, c')) * M') k k' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single c']
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, if_true, mul_one, Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Matrix.kronecker_apply, Matrix.one_apply, hb]
  · simp

end kron

end W46D

namespace W46D

/-! ### Scalar identities for the powers in the rotated Petz map -/

section fns

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryScalar)

noncomputable def gs (x : ℝ) : ℂ := ((Real.sqrt x : ℝ) : ℂ)
noncomputable def gi (x : ℝ) : ℂ := (((Real.sqrt x)⁻¹ : ℝ) : ℂ)
noncomputable def spf (z : ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else Complex.exp (z * (Real.log x : ℂ))

theorem mult_gs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → gs (x * y) = gs x * gs y := by
  intro x y hx _
  unfold gs
  rw [Real.sqrt_mul hx]
  push_cast
  ring

theorem mult_gi : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → gi (x * y) = gi x * gi y := by
  intro x y hx _
  unfold gi
  rw [Real.sqrt_mul hx, mul_inv]
  push_cast
  ring

theorem mult_gt (s : ℝ) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → imaginaryScalar s (x * y) = imaginaryScalar s x * imaginaryScalar s y := by
  intro x y _ _
  unfold imaginaryScalar
  by_cases h1 : x = 0
  · simp [h1]
  by_cases h2 : y = 0
  · simp [h2]
  have hxy : x * y ≠ 0 := mul_ne_zero h1 h2
  rw [if_neg hxy, if_neg h1, if_neg h2, ← Complex.exp_add, Real.log_mul h1 h2]
  congr 1
  push_cast
  ring

theorem gs_exp (x : ℝ) (hx : 0 < x) : gs x = Complex.exp ((1 / 2 : ℂ) * (Real.log x : ℂ)) := by
  unfold gs
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gi_exp (x : ℝ) (hx : 0 < x) : gi x = Complex.exp ((-1 / 2 : ℂ) * (Real.log x : ℂ)) := by
  unfold gi
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gt_exp (s x : ℝ) (hx : x ≠ 0) :
    imaginaryScalar s x = Complex.exp (((s : ℂ) * Complex.I) * (Real.log x : ℂ)) := by
  unfold imaginaryScalar
  rw [if_neg hx]
  congr 1
  push_cast
  ring

theorem sf_mul_eq {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.PosSemidef)
    (f g h : ℝ → ℂ) (hfg : ∀ x : ℝ, 0 ≤ x → f x * g x = h x) :
    WildeQIT.Recover.spectralFun f X * WildeQIT.Recover.spectralFun g X =
      WildeQIT.Recover.spectralFun h X := by
  rw [W46C.spectralFun_mul _ _ X hX.1]
  exact W46C.spectralFun_congr _ _ X hX.1 (fun i => hfg _ (hX.eigenvalues_nonneg i))

theorem fn_i (u x : ℝ) (hx : 0 ≤ x) :
    imaginaryScalar (-(u / 2)) x * gs x = spf ((1 - (u : ℂ) * Complex.I) / 2) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gs_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_ii (u x : ℝ) (hx : 0 ≤ x) :
    gi x * imaginaryScalar (u / 2) x = spf (-((1 - (u : ℂ) * Complex.I) / 2)) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gi_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_iii (u x : ℝ) (hx : 0 ≤ x) :
    imaginaryScalar (-(u / 2)) x * gi x = spf (-((1 + (u : ℂ) * Complex.I) / 2)) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gi_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_iv (u x : ℝ) (hx : 0 ≤ x) :
    gs x * imaginaryScalar (u / 2) x = spf ((1 + (u : ℂ) * Complex.I) / 2) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gs_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_ind (z : ℂ) (x : ℝ) : spf z x * spf (-z) x = if x = 0 then 0 else 1 := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg h, ← Complex.exp_add]
    rw [show z * (Real.log x : ℂ) + -z * (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]

theorem fn_ind' (z : ℂ) (x : ℝ) : spf (-z) x * spf z x = if x = 0 then 0 else 1 := by
  rw [mul_comm]; exact fn_ind z x

theorem supportPow_eq_sf {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (z : ℂ) :
    WildeQIT.Recover.supportPow X z = WildeQIT.Recover.spectralFun (spf z) X := rfl

theorem supportProj_eq_sf {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    WildeQIT.Recover.supportProj X =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) X := rfl

end fns

end W46D

namespace W46D

/-! ### Part (6): the rotated Petz map of the classical-label reference -/

section part6

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryScalar)

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem BK_herm (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).IsHermitian) (R : Matrix γ γ ℂ)
    (hR : R.IsHermitian) : (BK C R).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [BK_conjT]
  exact congrArg₂ BK (funext fun a => (hC a).eq) hR.eq

theorem kron_herm (B : Matrix κ κ ℂ) (hB : B.IsHermitian) (R : Matrix γ γ ℂ)
    (hR : R.IsHermitian) : (B ⊗ₖ R).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, hB.eq, hR.eq]

theorem kron4 {A1 A2 A3 A4 : Matrix κ κ ℂ} {B1 B2 B3 B4 : Matrix γ γ ℂ}
    (Z : Matrix (κ × γ) (κ × γ) ℂ) :
    (A1 ⊗ₖ B1) * ((A2 ⊗ₖ B2) * ((A3 ⊗ₖ B3) * ((A4 ⊗ₖ B4) * Z))) =
      (((A1 * A2) * (A3 * A4)) ⊗ₖ ((B1 * B2) * (B3 * B4))) * Z := by
  have e1 : (A1 * A2 * A3 * A4) ⊗ₖ (B1 * B2 * B3 * B4) =
      (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  calc _ = (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) * Z := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← e1]; simp only [Matrix.mul_assoc]

theorem kron4' {A1 A2 A3 A4 : Matrix κ κ ℂ} {B1 B2 B3 B4 : Matrix γ γ ℂ} :
    (A1 ⊗ₖ B1) * ((A2 ⊗ₖ B2) * ((A3 ⊗ₖ B3) * (A4 ⊗ₖ B4))) =
      ((A1 * A2) * (A3 * A4)) ⊗ₖ ((B1 * B2) * (B3 * B4)) := by
  have e1 : (A1 * A2 * A3 * A4) ⊗ₖ (B1 * B2 * B3 * B4) =
      (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  calc _ = (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← e1]; simp only [Matrix.mul_assoc]


theorem blk (Ca B : Matrix κ κ ℂ) (hCa : Ca.PosSemidef) (hB : B.PosSemidef) (ωC : Matrix γ γ ℂ)
    (hω : ωC.PosSemidef) (u : ℝ) (X : Matrix (κ × γ) (κ × γ) ℂ)
    (hX : (WildeQIT.Recover.supportProj B ⊗ₖ WildeQIT.Recover.supportProj ωC) * X *
      (WildeQIT.Recover.supportProj B ⊗ₖ WildeQIT.Recover.supportProj ωC) = X) :
    (WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) Ca ⊗ₖ
        WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) ωC) *
      ((WildeQIT.Recover.spectralFun gs Ca ⊗ₖ WildeQIT.Recover.spectralFun gs ωC) *
          ((WildeQIT.Recover.spectralFun gi B ⊗ₖ WildeQIT.Recover.spectralFun gi ωC) *
              ((WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) B ⊗ₖ
                    WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) ωC) * X *
                (WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) B ⊗ₖ
                  WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) ωC)) *
            (WildeQIT.Recover.spectralFun gi B ⊗ₖ WildeQIT.Recover.spectralFun gi ωC)) *
        (WildeQIT.Recover.spectralFun gs Ca ⊗ₖ WildeQIT.Recover.spectralFun gs ωC)) *
      (WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) Ca ⊗ₖ
        WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) ωC) =
    ((WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) *
        WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2))) ⊗ₖ (1 : Matrix γ γ ℂ)) *
      (X * ((WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) *
        WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2)) ⊗ₖ (1 : Matrix γ γ ℂ))) := by
  simp only [Matrix.mul_assoc]
  rw [kron4, kron4']
  rw [sf_mul_eq Ca hCa _ _ _ (fn_i u), sf_mul_eq B hB _ _ _ (fn_ii u),
    sf_mul_eq ωC hω _ _ _ (fn_i u), sf_mul_eq ωC hω _ _ _ (fn_ii u),
    sf_mul_eq ωC hω _ _ _ (fun x _ => fn_ind ((1 - (u : ℂ) * Complex.I) / 2) x),
    sf_mul_eq B hB _ _ _ (fn_iii u), sf_mul_eq Ca hCa _ _ _ (fn_iv u),
    sf_mul_eq ωC hω _ _ _ (fn_iii u), sf_mul_eq ωC hω _ _ _ (fn_iv u),
    sf_mul_eq ωC hω _ _ _ (fun x _ => fn_ind' ((1 + (u : ℂ) * Complex.I) / 2) x)]
  rw [← supportProj_eq_sf, ← supportPow_eq_sf, ← supportPow_eq_sf, ← supportPow_eq_sf,
    ← supportPow_eq_sf]
  set P := WildeQIT.Recover.supportProj B
  set Q := WildeQIT.Recover.supportProj ωC
  set M := WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) *
    WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2))
  set M' := WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) *
    WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2)
  have hQQ : Q * Q = Q := W46C.supportProj_idem ωC hω.1
  have L1 : (M ⊗ₖ Q) * (P ⊗ₖ Q) = (M * P) ⊗ₖ Q := by rw [← Matrix.mul_kronecker_mul, hQQ]
  have L2 : (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q) = (M * P) ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have R1 : (P ⊗ₖ Q) * (M' ⊗ₖ Q) = (P * M') ⊗ₖ Q := by rw [← Matrix.mul_kronecker_mul, hQQ]
  have R2 : (P ⊗ₖ Q) * (M' ⊗ₖ (1 : Matrix γ γ ℂ)) = (P * M') ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc (M ⊗ₖ Q) * (X * (M' ⊗ₖ Q))
      = (M ⊗ₖ Q) * (((P ⊗ₖ Q) * X * (P ⊗ₖ Q)) * (M' ⊗ₖ Q)) := by rw [hX]
    _ = ((M ⊗ₖ Q) * (P ⊗ₖ Q)) * X * ((P ⊗ₖ Q) * (M' ⊗ₖ Q)) := by simp only [Matrix.mul_assoc]
    _ = ((M * P) ⊗ₖ Q) * X * ((P * M') ⊗ₖ Q) := by rw [L1, R1]
    _ = ((M ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q)) * X * ((P ⊗ₖ Q) * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by
        rw [L2, R2]
    _ = (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (((P ⊗ₖ Q) * X * (P ⊗ₖ Q)) * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (X * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by rw [hX]

theorem part6 (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (ωC : Matrix γ γ ℂ)
    (hω : ωC.PosSemidef) (u : ℝ) (X : Matrix (κ × γ) (κ × γ) ℂ)
    (hX : (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) * X *
      (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) = X) :
    rotatedPetz (BK C ωC) (QAlgorithms.traceLeft (α := A) (β := κ × γ)) (u / 2) X =
      Matrix.reindex (Equiv.prodAssoc A κ γ) (Equiv.prodAssoc A κ γ)
        (tensorIdRight (γ := γ) (labelRotated C u) X) := by
  set B := ∑ b, C b with hBdef
  have hB : B.PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have hτh := BK_herm C (fun a => (hC a).1) ωC hω.1
  have hNh := kron_herm B hB.1 ωC hω.1
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.rotatedPetz
    QAlgorithms.Papers.Independent.Dependency50.P21.petz
    QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower
  simp only [W46C.spec_eq]
  rw [traceLeft_BK]
  rw [W46C.cfc_eq_spectralFun _ _ hτh, W46C.cfc_eq_spectralFun _ _ hNh]
  rw [chAdj_traceLeft]
  rw [show (fun x : ℝ => ((Real.sqrt x : ℝ) : ℂ)) = gs from rfl,
    show (fun x : ℝ => (((Real.sqrt x)⁻¹ : ℝ) : ℂ)) = gi from rfl]
  rw [sf_BK gs mult_gs C hC ωC hω, sf_kron gi mult_gi B hB ωC hω,
    sf_BK _ (mult_gt (-(u / 2))) C hC ωC hω, sf_BK _ (mult_gt (u / 2)) C hC ωC hω,
    sf_kron _ (mult_gt (-(u / 2))) B hB ωC hω, sf_kron _ (mult_gt (u / 2)) B hB ωC hω]
  simp only [BK_eq_BD, BD_mul]
  have hblk := fun a => blk (C a) B (hC a) hB ωC hω u X hX
  simp only [hblk]
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BD, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, DimFreeShadow.tensorIdRight, DimFreeShadow.labelRotated,
    DimFreeShadow.blockDiag]
  by_cases h : a = a'
  · subst h
    simp only [if_true]
    rw [← Matrix.mul_assoc, kron_one_sandwich]
    simp only [Matrix.mul_assoc]
    rfl
  · simp [h]

end part6

end W46D

namespace W46D

/-! ### Parts (3)–(4): Kraus form and trace of the rotated label maps -/

section part34

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem supportPow_conjT (X : Matrix κ κ ℂ) (hX : X.IsHermitian) (z : ℂ) :
    (WildeQIT.Recover.supportPow X z)ᴴ = WildeQIT.Recover.supportPow X (star z) := by
  unfold WildeQIT.Recover.supportPow WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
  congr 2
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← Complex.star_def]

noncomputable def Mlab (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) : Matrix κ κ ℂ :=
  WildeQIT.Recover.supportPow (C a) ((1 - (u : ℂ) * Complex.I) / 2) *
    WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2))

theorem Mlab_conjT (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) (a : A) :
    (Mlab C u a)ᴴ = WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) *
      WildeQIT.Recover.supportPow (C a) ((1 + (u : ℂ) * Complex.I) / 2) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  unfold Mlab
  rw [Matrix.conjTranspose_mul, supportPow_conjT _ hB.1, supportPow_conjT _ (hC a).1]
  congr 2
  · simp [Complex.ext_iff, Complex.conj_re, Complex.conj_im]
  · simp [Complex.ext_iff, Complex.conj_re, Complex.conj_im]

theorem labelRotated_eq (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    labelRotated C u X = DimFreeShadow.blockDiag (fun a => Mlab C u a * X * (Mlab C u a)ᴴ) := by
  unfold labelRotated
  congr 1
  funext a
  rw [Mlab_conjT C hC u a]
  unfold Mlab
  simp only [Matrix.mul_assoc]

/-- The Kraus operators of the rotated label map. -/
noncomputable def Vlab (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) : Matrix (A × κ) κ ℂ :=
  Matrix.of fun p k => if p.1 = a then Mlab C u a p.2 k else 0

theorem labelRotated_kraus (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    labelRotated C u X = ∑ a, Vlab C u a * X * (Vlab C u a)ᴴ := by
  rw [labelRotated_eq C hC u X]
  ext ⟨b, k⟩ ⟨b', k'⟩
  simp only [DimFreeShadow.blockDiag, Matrix.of_apply, Matrix.sum_apply]
  have e : ∀ a, (Vlab C u a * X * (Vlab C u a)ᴴ) (b, k) (b', k') =
      if b = a ∧ b' = a then (Mlab C u a * X * (Mlab C u a)ᴴ) k k' else 0 := by
    intro a
    simp only [Matrix.mul_apply, Vlab, Matrix.of_apply, Matrix.conjTranspose_apply]
    by_cases h1 : b = a <;> by_cases h2 : b' = a <;> simp [h1, h2]
  simp_rw [e]
  by_cases h : b = b'
  · subst h
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

theorem spf_one_mul (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hz : z + (1 - z) = 1) :
    spf z x * spf (1 - z) x = (x : ℂ) := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, if_neg h, ← Complex.exp_add, ← add_mul, hz, one_mul,
      ← Complex.ofReal_exp, Real.exp_log hp]

theorem vlab_cTmul (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) :
    (Vlab C u a)ᴴ * Vlab C u a = (Mlab C u a)ᴴ * Mlab C u a := by
  ext k k'
  simp only [Matrix.mul_apply, Vlab, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem vlab_trace (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) (X : Matrix κ κ ℂ) :
    (Vlab C u a * X * (Vlab C u a)ᴴ).trace = ((Mlab C u a)ᴴ * Mlab C u a * X).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, vlab_cTmul]

theorem supportPow_half_mul (Ca : Matrix κ κ ℂ) (hCa : Ca.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2) *
      WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) = Ca := by
  rw [supportPow_eq_sf, supportPow_eq_sf,
    sf_mul_eq Ca hCa _ _ (fun x : ℝ => (x : ℂ)), W46C.spectralFun_id _ hCa.1]
  intro x hx
  have := spf_one_mul ((1 + (u : ℂ) * Complex.I) / 2) x hx (by ring)
  rw [show (1 : ℂ) - (1 + (u : ℂ) * Complex.I) / 2 = (1 - (u : ℂ) * Complex.I) / 2 by ring]
    at this
  exact this

theorem mlab_cTmul (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) (a : A) :
    (Mlab C u a)ᴴ * Mlab C u a =
      WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) * C a *
        WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2)) := by
  rw [Mlab_conjT C hC u a]
  unfold Mlab
  calc _ = WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) *
        (WildeQIT.Recover.supportPow (C a) ((1 + (u : ℂ) * Complex.I) / 2) *
          WildeQIT.Recover.supportPow (C a) ((1 - (u : ℂ) * Complex.I) / 2)) *
        WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [supportPow_half_mul (C a) (hC a) u]

theorem sandwich_proj (B : Matrix κ κ ℂ) (hB : B.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) * B *
        WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2)) =
      WildeQIT.Recover.supportProj B := by
  rw [supportPow_eq_sf, supportPow_eq_sf, supportProj_eq_sf]
  have h3 : WildeQIT.Recover.spectralFun (spf (-((1 + (u : ℂ) * Complex.I) / 2))) B *
      WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) B *
      WildeQIT.Recover.spectralFun (spf (-((1 - (u : ℂ) * Complex.I) / 2))) B =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) B := by
    rw [sf_mul_eq B hB _ _ (fun x => spf (-((1 + (u : ℂ) * Complex.I) / 2)) x * (x : ℂ))
      (fun x _ => rfl)]
    rw [sf_mul_eq B hB _ _ (fun x => if x = 0 then 0 else 1)]
    intro x hx
    unfold spf
    by_cases h : x = 0
    · simp [h]
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      rw [if_neg h, if_neg h, if_neg h]
      have hx' : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hp]
      rw [hx', ← Complex.exp_add, ← Complex.exp_add]
      rw [show -((1 + (u : ℂ) * Complex.I) / 2) * (Real.log x : ℂ) + (Real.log x : ℂ) +
          -((1 - (u : ℂ) * Complex.I) / 2) * (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]
  rw [W46C.spectralFun_id B hB.1] at h3
  exact h3

theorem sum_mlab (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) :
    ∑ a, (Mlab C u a)ᴴ * Mlab C u a = WildeQIT.Recover.supportProj (∑ b, C b) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  simp_rw [mlab_cTmul C hC u]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact sandwich_proj _ hB u

theorem labelRotated_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    (labelRotated C u X).trace = (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
  rw [labelRotated_kraus C hC u X, Matrix.trace_sum]
  simp_rw [vlab_trace]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_mlab C hC u]

end part34

end W46D

namespace W46D

/-! ### Integrability and trace of the averaged label recovery -/

section part4

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem BC.blockDiag (F : ℝ → A → Matrix κ κ ℂ) (h : ∀ a, W46C.BC (fun u => F u a)) :
    W46C.BC (fun u => DimFreeShadow.blockDiag (F u)) := by
  choose hc K hK using h
  refine ⟨fun p q => ?_, ∑ a, |K a|, fun u p q => ?_⟩
  · simp only [DimFreeShadow.blockDiag, Matrix.of_apply]
    split_ifs with h1
    · exact hc p.1 p.2 q.2
    · exact continuous_const
  · simp only [DimFreeShadow.blockDiag, Matrix.of_apply]
    have hsum : |K p.1| ≤ ∑ a, |K a| :=
      Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    split_ifs with h1
    · exact (hK p.1 u p.2 q.2).trans ((le_abs_self _).trans hsum)
    · simp only [norm_zero]
      exact (abs_nonneg _).trans hsum

theorem spf_split (z w : ℂ) (x : ℝ) (hx : 0 ≤ x) : spf z x * spf w x = spf (z + w) x := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg h, ← Complex.exp_add, ← add_mul]

theorem BC_Mlab (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (a : A) :
    W46C.BC (fun u : ℝ => Mlab C u a) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have e : (fun u : ℝ => Mlab C u a) = fun u =>
      (WildeQIT.Recover.supportPow (C a) (1 / 2) *
        WildeQIT.Recover.supportPow (C a) ((((-1 / 2) * u : ℝ) : ℂ) * Complex.I)) *
      (WildeQIT.Recover.supportPow (∑ b, C b) (-1 / 2) *
        WildeQIT.Recover.supportPow (∑ b, C b) ((((1 / 2) * u : ℝ) : ℂ) * Complex.I)) := by
    funext u
    unfold Mlab
    rw [supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf,
      supportPow_eq_sf, sf_mul_eq (C a) (hC a) _ _ _ (spf_split _ _),
      sf_mul_eq _ hB _ _ _ (spf_split _ _)]
    congr 2
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [e]
  exact ((W46C.BC.const _).mul (W46C.BC.supportPowI _ _)).mul
    ((W46C.BC.const _).mul (W46C.BC.supportPowI _ _))

theorem BC_labelRotated (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (X : Matrix κ κ ℂ) :
    W46C.BC (fun u : ℝ => labelRotated C u X) := by
  have e : (fun u : ℝ => labelRotated C u X) = fun u =>
      DimFreeShadow.blockDiag (fun a => Mlab C u a * X * (Mlab C u a)ᴴ) := by
    funext u; exact labelRotated_eq C hC u X
  rw [e]
  exact BC.blockDiag _ (fun a => ((BC_Mlab C hC a).mul (W46C.BC.const X)).mul (BC_Mlab C hC a).conjT)

theorem labelRecovery_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (X : Matrix κ κ ℂ) :
    (labelRecovery C X).trace = (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
  have hF := BC_labelRotated C hC X
  unfold labelRecovery
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply]
  rw [← integral_finset_sum _ (fun i _ => W46C.BC.int_beta hF i i)]
  have h1 : ∀ u : ℝ, ∑ i, (betaZero u : ℂ) * labelRotated C u X i i =
      (betaZero u : ℂ) * (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
    intro u
    rw [← Finset.mul_sum, ← labelRotated_trace C hC u X]
    rfl
  simp_rw [h1]
  exact W46C.integral_beta_const _

theorem labelRecovery_add (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (X Y : Matrix κ κ ℂ) :
    labelRecovery C (X + Y) = labelRecovery C X + labelRecovery C Y := by
  ext p q
  unfold labelRecovery
  simp only [Matrix.of_apply, Matrix.add_apply]
  rw [← integral_add (W46C.BC.int_beta (BC_labelRotated C hC X) p q)
    (W46C.BC.int_beta (BC_labelRotated C hC Y) p q)]
  apply integral_congr_ae
  filter_upwards with u
  rw [labelRotated_kraus C hC u, labelRotated_kraus C hC u, labelRotated_kraus C hC u]
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.add_apply, mul_add]

theorem labelRecovery_smul (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (c : ℂ)
    (X : Matrix κ κ ℂ) : labelRecovery C (c • X) = c • labelRecovery C X := by
  ext p q
  unfold labelRecovery
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [labelRotated_kraus C hC u, labelRotated_kraus C hC u]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.smul_apply, smul_eq_mul]
  ring

end part4

end W46D

namespace W46D

/-! ### Part (5): the completed averaged label recovery is a channel -/

section part5

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem cj_kraus_psd {ι : Type} [Fintype ι] (K : ι → Matrix I J ℂ) :
    (Matrix.of fun (r c : J × I) =>
      (∑ m, K m * Matrix.single c.1 r.1 (1 : ℂ) * (K m)ᴴ) c.2 r.2).PosSemidef := by
  have e : (Matrix.of fun (r c : J × I) =>
      (∑ m, K m * Matrix.single c.1 r.1 (1 : ℂ) * (K m)ᴴ) c.2 r.2) =
      ∑ m, (Matrix.of fun (r : J × I) (_ : Unit) => star (K m r.2 r.1)) *
        (Matrix.of fun (r : J × I) (_ : Unit) => star (K m r.2 r.1))ᴴ := by
    ext r c
    rw [Matrix.of_apply, Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Finset.sum_singleton, star_star, Matrix.single_apply]
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single c.1]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _
        simp [Ne.symm hb]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose _)

/-- An averaged family of Kraus maps whose `β₀`-average is a trace-preserving linear map is a
channel. -/
theorem avg_channel (Lc : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ)
    (Lu : ℝ → Matrix J J ℂ → Matrix I I ℂ)
    (hKr : ∀ u, ∃ (m : ℕ) (K : Fin m → Matrix I J ℂ), ∀ X, Lu u X = ∑ i, K i * X * (K i)ᴴ)
    (hint : ∀ r c : J × I,
      Integrable (fun u => Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) W46C.μβ)
    (hcj : ∀ r c : J × I, Lc (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 =
      ∫ u, (betaZero u : ℂ) * Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2)
    (htp : ∀ X, (Lc X).trace = X.trace) : QAlgorithms.IsChannel Lc := by
  set CJt : ℝ → Matrix (J × I) (J × I) ℂ := fun u => Matrix.of fun r c =>
    Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 with hCJt
  have hpsd : ∀ u, 0 ≤ CJt u := by
    intro u
    obtain ⟨m, K, hK⟩ := hKr u
    rw [Matrix.nonneg_iff_posSemidef]
    have := cj_kraus_psd K
    simp only [hCJt, hK]
    exact this
  have hint' : Integrable CJt W46C.μβ := W46C.int_of_entries W46C.μβ CJt (fun r c => hint r c)
  have hconv : Convex ℝ (Set.Ici (0 : Matrix (J × I) (J × I) ℂ)) :=
    (CFC.concaveOn_sqrt (A := Matrix (J × I) (J × I) ℂ)).1
  have hmem := hconv.integral_mem W46C.ici_closed (Filter.Eventually.of_forall hpsd) hint'
  have heq : ∫ u, CJt u ∂W46C.μβ = OCB2012.cjMatrix Lc := by
    ext r c
    rw [W46C.integral_entry W46C.μβ CJt hint' r c, W46C.integral_μβ]
    simp only [OCB2012.cjMatrix, Matrix.of_apply, hCJt]
    rw [hcj]
  have hcjp : (OCB2012.cjMatrix Lc).PosSemidef := by
    rw [← heq, ← Matrix.nonneg_iff_posSemidef]; exact hmem
  obtain ⟨K, hK⟩ := OCB2012.exists_kraus_of_cj_posSemidef Lc hcjp
  have hKF : ∑ x, (K x)ᴴ * K x = 1 := by
    apply W46C.ext_of_trace_mul
    intro X
    rw [Matrix.one_mul, ← htp X, hK X]
    unfold PeresTerno.krausUpdate
    rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.trace_mul_comm (K x * X), ← Matrix.mul_assoc]
  refine ⟨Fintype.card (J × I), fun j => K ((Fintype.equivFin (J × I)).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← hKF]
    exact Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => (K x)ᴴ * K x)
  · intro ρ
    rw [hK ρ]
    unfold PeresTerno.krausUpdate QAlgorithms.krausApply
    exact (Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => K x * ρ * (K x)ᴴ)).symm

end part5

end W46D

namespace W46D

section part5b

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

/-- The completed rotated label map. -/
noncomputable def Lu (C : A → Matrix κ κ ℂ) (u : ℝ) (X : Matrix κ κ ℂ) : Matrix (A × κ) (A × κ) ℂ :=
  labelRotated C u (WildeQIT.Recover.supportProj (∑ b, C b) * X *
      WildeQIT.Recover.supportProj (∑ b, C b)) +
    Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) * X) • DimFreeShadow.blockDiag C

/-- Kraus operators of the completed rotated label map. -/
noncomputable def Klab (C : A → Matrix κ κ ℂ) (u : ℝ) :
    A ⊕ ((A × κ) × κ) → Matrix (A × κ) κ ℂ
  | Sum.inl a => Vlab C u a * WildeQIT.Recover.supportProj (∑ b, C b)
  | Sum.inr ij => CFC.sqrt (DimFreeShadow.blockDiag C) * Matrix.single ij.1 ij.2 (1 : ℂ) *
      (1 - WildeQIT.Recover.supportProj (∑ b, C b))

theorem trace_part (S : Matrix (A × κ) (A × κ) ℂ) (hS : Sᴴ = S) (Q Y : Matrix κ κ ℂ)
    (hQ : Qᴴ = Q) :
    ∑ ij : (A × κ) × κ, (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q) * Y *
        (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q)ᴴ =
      (Q * Y * Q).trace • (S * S) := by
  have e1 : ∀ ij : (A × κ) × κ, (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q) * Y *
      (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q)ᴴ =
      S * Matrix.single ij.1 ij.1 ((Q * Y * Q) ij.2 ij.2) * S := by
    intro ij
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hQ, Matrix.conjTranspose_single,
      star_one]
    rw [show S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q * Y *
        (Q * (Matrix.single ij.2 ij.1 (1 : ℂ) * S)) =
        S * (Matrix.single ij.1 ij.2 (1 : ℂ) * (Q * Y * Q) * Matrix.single ij.2 ij.1 (1 : ℂ)) * S by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [e1]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have e2 : ∀ i : A × κ, ∑ j : κ, Matrix.single i i ((Q * Y * Q) j j) =
      Matrix.single i i ((Q * Y * Q).trace) := by
    intro i
    ext p q
    rw [Matrix.sum_apply]
    simp only [Matrix.single_apply]
    by_cases h : i = p ∧ i = q
    · have h1 : ∀ x : κ, (if i = p ∧ i = q then (Q * Y * Q) x x else 0) = (Q * Y * Q) x x :=
        fun x => if_pos h
      simp only [h1, if_pos h]
      rfl
    · have h1 : ∀ x : κ, (if i = p ∧ i = q then (Q * Y * Q) x x else 0) = 0 := fun x => if_neg h
      simp only [h1, if_neg h, Finset.sum_const_zero]
  simp_rw [e2]
  have e3 : ∑ i : A × κ, Matrix.single i i ((Q * Y * Q).trace) = (Q * Y * Q).trace • (1 : Matrix (A × κ) (A × κ) ℂ) := by
    ext p q
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.single_apply]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, smul_zero]
      exact Finset.sum_eq_zero (fun c _ => if_neg (fun hc => h (hc.1.symm.trans hc.2)))
  rw [e3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem Lu_kraus (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ : (DimFreeShadow.blockDiag C).PosSemidef) (u : ℝ) (X : Matrix κ κ ℂ) :
    Lu C u X = ∑ s, Klab C u s * X * (Klab C u s)ᴴ := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  unfold Lu
  rw [Fintype.sum_sum_type]
  simp only [Klab]
  set P := WildeQIT.Recover.supportProj (∑ b, C b) with hP
  have hPh : Pᴴ = P := (W46C.supportProj_herm _ hB.1).eq
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hPP : P * P = P := W46C.supportProj_idem _ hB.1
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hS : (CFC.sqrt (DimFreeShadow.blockDiag C))ᴴ = CFC.sqrt (DimFreeShadow.blockDiag C) := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hSS : CFC.sqrt (DimFreeShadow.blockDiag C) * CFC.sqrt (DimFreeShadow.blockDiag C) =
      DimFreeShadow.blockDiag C :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hσ)
  congr 1
  · rw [labelRotated_kraus C hC u]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.conjTranspose_mul, hPh]
    simp only [Matrix.mul_assoc]
  · rw [trace_part _ hS (1 - P) X hQh, hSS]
    congr 1
    rw [Matrix.trace_mul_comm ((1 - P) * X) (1 - P), ← Matrix.mul_assoc, hQQ]

end part5b

end W46D

namespace W46D

section part5c

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem labelCompletion_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ1 : (DimFreeShadow.blockDiag C).trace = 1) (X : Matrix κ κ ℂ) :
    (labelCompletion C X).trace = X.trace := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have hPP := W46C.supportProj_idem _ hB.1
  unfold labelCompletion
  rw [Matrix.trace_add, labelRecovery_trace C hC, Matrix.trace_smul, hσ1, smul_eq_mul, mul_one]
  set P := WildeQIT.Recover.supportProj (∑ b, C b)
  have e1 : (P * (P * X * P)).trace = (P * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
  rw [e1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  ring

theorem part5 (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ : (DimFreeShadow.blockDiag C).PosSemidef) (hσ1 : (DimFreeShadow.blockDiag C).trace = 1) :
    QAlgorithms.IsChannel (labelCompletion C) := by
  let LcL : Matrix κ κ ℂ →ₗ[ℂ] Matrix (A × κ) (A × κ) ℂ :=
    { toFun := labelCompletion C
      map_add' := fun X Y => by
        unfold labelCompletion
        rw [Matrix.mul_add, Matrix.add_mul, labelRecovery_add C hC, Matrix.mul_add,
          Matrix.trace_add, add_smul]
        abel
      map_smul' := fun c X => by
        unfold labelCompletion
        rw [Matrix.mul_smul, Matrix.smul_mul, labelRecovery_smul C hC, Matrix.mul_smul,
          Matrix.trace_smul, smul_add, smul_assoc, RingHom.id_apply] }
  have hKr : ∀ u, ∃ (m : ℕ) (K : Fin m → Matrix (A × κ) κ ℂ),
      ∀ X, Lu C u X = ∑ i, K i * X * (K i)ᴴ := by
    intro u
    refine ⟨Fintype.card (A ⊕ ((A × κ) × κ)),
      fun i => Klab C u ((Fintype.equivFin (A ⊕ ((A × κ) × κ))).symm i), fun X => ?_⟩
    rw [Lu_kraus C hC hσ u X]
    exact (Equiv.sum_comp (Fintype.equivFin (A ⊕ ((A × κ) × κ))).symm
      (fun s => Klab C u s * X * (Klab C u s)ᴴ)).symm
  have hint : ∀ r c : κ × (A × κ),
      Integrable (fun u => Lu C u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) W46C.μβ := by
    intro r c
    have h1 := W46C.BC.int_μβ (BC_labelRotated C hC (WildeQIT.Recover.supportProj (∑ b, C b) *
      Matrix.single c.1 r.1 (1 : ℂ) * WildeQIT.Recover.supportProj (∑ b, C b))) c.2 r.2
    have h2 := integrable_const (μ := W46C.μβ)
      ((Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) *
        Matrix.single c.1 r.1 (1 : ℂ)) • DimFreeShadow.blockDiag C) c.2 r.2)
    have := h1.add h2
    simp only [Lu, Matrix.add_apply]
    exact this
  have hcj : ∀ r c : κ × (A × κ), LcL (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 =
      ∫ u, (betaZero u : ℂ) * Lu C u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 := by
    intro r c
    simp only [LcL, LinearMap.coe_mk, AddHom.coe_mk, labelCompletion, Lu, Matrix.add_apply]
    simp_rw [mul_add]
    set Y := WildeQIT.Recover.supportProj (∑ b, C b) * Matrix.single c.1 r.1 (1 : ℂ) *
      WildeQIT.Recover.supportProj (∑ b, C b) with hY
    set w := (Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) *
      Matrix.single c.1 r.1 (1 : ℂ)) • DimFreeShadow.blockDiag C) c.2 r.2 with hw
    have h1 : Integrable (fun u : ℝ => (betaZero u : ℂ) * labelRotated C u Y c.2 r.2) :=
      W46C.BC.int_beta (BC_labelRotated C hC Y) c.2 r.2
    have h2 : Integrable (fun u : ℝ => (betaZero u : ℂ) * w) :=
      (W46C.betaZero_int.ofReal).mul_const _
    rw [integral_add h1 h2, W46C.integral_beta_const]
    rfl
  have htp : ∀ X, (LcL X).trace = X.trace := fun X => labelCompletion_trace C hC hσ1 X
  exact avg_channel LcL (Lu C) hKr hint hcj htp

end part5c

end W46D

namespace W46D

/-! ### Partial traces of states; parts (1)–(2) -/

section ptr

open scoped Kronecker

theorem traceLeft_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  have e : QAlgorithms.traceLeft M = ∑ a, (Matrix.of fun (b : β) (p : α × β) =>
      if p = (a, b) then (1 : ℂ) else 0) * M *
      (Matrix.of fun (b : β) (p : α × β) => if p = (a, b) then (1 : ℂ) else 0)ᴴ := by
    ext b b'
    simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (a, b')]
    · rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun a _ => hM.mul_mul_conjTranspose_same _)

theorem traceRight_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  have e : QAlgorithms.traceRight M = ∑ h, (Matrix.of fun (j : α) (p : α × β) =>
      if p = (j, h) then (1 : ℂ) else 0) * M *
      (Matrix.of fun (j : α) (p : α × β) => if p = (j, h) then (1 : ℂ) else 0)ᴴ := by
    ext j k
    simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single (k, h)]
    · rw [Finset.sum_eq_single (j, h)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun h _ => hM.mul_mul_conjTranspose_same _)

theorem traceLeft_trace {α β : Type} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (QAlgorithms.traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.traceLeft, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem traceRight_trace {α β : Type} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (QAlgorithms.traceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.traceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

theorem traceLeft_density {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : WildeQIT.IsDensityOperator M) :
    WildeQIT.IsDensityOperator (QAlgorithms.traceLeft M) :=
  ⟨traceLeft_psd M hM.1, by rw [traceLeft_trace]; exact hM.2⟩

theorem traceRight_density {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : WildeQIT.IsDensityOperator M) :
    WildeQIT.IsDensityOperator (QAlgorithms.traceRight M) :=
  ⟨traceRight_psd M hM.1, by rw [traceRight_trace]; exact hM.2⟩

end ptr

end W46D

namespace W46D

/-! ### Parts (1), (2), (7) -/

section part17

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

def Cof (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) : A → Matrix κ κ ℂ :=
  fun a => Matrix.of fun k k' => ∑ c, ω (a, (k, c)) (a, (k', c))

def ωCof (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) : Matrix γ γ ℂ :=
  Matrix.of fun c c' => ∑ a, ∑ k, ω (a, (k, c)) (a, (k, c'))

theorem pinv {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    WildeQIT.Recover.supportPow X (-1) * X = WildeQIT.Recover.supportProj X := by
  have h3 : WildeQIT.Recover.spectralFun (spf (-1)) X *
      WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) X =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) X := by
    rw [sf_mul_eq X hX _ _ (fun x => if x = 0 then 0 else 1)]
    intro x hx
    unfold spf
    by_cases h : x = 0
    · simp [h]
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      rw [if_neg h, if_neg h]
      have hx' : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hp]
      rw [hx', ← Complex.exp_add]
      rw [show (-1 : ℂ) * (Real.log x : ℂ) + (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]
  rw [W46C.spectralFun_id X hX.1] at h3
  exact h3

theorem part1 (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ x x' : κ × γ, ω (a, x) (a', x') = 0) :
    IsSupported ω (BK (Cof ω) (ωCof ω)) ∧
      (DimFreeShadow.blockDiag (Cof ω)).PosSemidef ∧ (DimFreeShadow.blockDiag (Cof ω)).trace = 1 := by
  set e := Equiv.prodAssoc A κ γ with he
  set ω' : Matrix ((A × κ) × γ) ((A × κ) × γ) ℂ := ω.submatrix e e with hω'
  have hω'd : WildeQIT.IsDensityOperator ω' := by
    refine ⟨hω.1.submatrix e, ?_⟩
    rw [← hω.2]
    simp only [hω', Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun z => ω z z)
  have hTR : QAlgorithms.traceRight ω' = DimFreeShadow.blockDiag (Cof ω) := by
    ext ⟨a, k⟩ ⟨a', k'⟩
    simp only [QAlgorithms.traceRight, DimFreeShadow.blockDiag, Cof, Matrix.of_apply, hω',
      Matrix.submatrix_apply, he, Equiv.prodAssoc_apply]
    by_cases h : a = a'
    · subst h; simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun c _ => hcl a a' h _ _)
  have hTL : QAlgorithms.traceLeft ω' = ωCof ω := by
    ext c c'
    simp only [QAlgorithms.traceLeft, ωCof, Matrix.of_apply, hω', Matrix.submatrix_apply, he,
      Equiv.prodAssoc_apply]
    rw [Fintype.sum_prod_type]
  have hbd : (DimFreeShadow.blockDiag (Cof ω)).PosSemidef := by
    rw [← hTR]; exact traceRight_psd ω' hω'd.1
  have hbd1 : (DimFreeShadow.blockDiag (Cof ω)).trace = 1 := by
    rw [← hTR, traceRight_trace]; exact hω'd.2
  have hωC : (ωCof ω).PosSemidef := by
    rw [← hTL]; exact traceLeft_psd ω' hω'd.1
  refine ⟨?_, hbd, hbd1⟩
  have h38 := (DimFreeShadow.lemma_b_1 (U := A × κ) (V := γ) (n := Unit) (m := Unit)).1 ω' hω'd
  rw [hTR, hTL] at h38
  set Pk := WildeQIT.Recover.supportProj (DimFreeShadow.blockDiag (Cof ω)) with hPk
  set Q := WildeQIT.Recover.supportProj (ωCof ω) with hQ
  have hPkh : Pkᴴ = Pk := (W46C.supportProj_herm _ hbd.1).eq
  have hQh : Qᴴ = Q := (W46C.supportProj_herm _ hωC.1).eq
  have hR : ω' * (Pk ⊗ₖ Q) = ω' := by
    have := congrArg Matrix.conjTranspose h38
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hPkh, hQh, hω'd.1.1.eq] at this
    exact this
  have hpk : Pk ⊗ₖ Q = (WildeQIT.Recover.supportPow (DimFreeShadow.blockDiag (Cof ω)) (-1) ⊗ₖ
      WildeQIT.Recover.supportPow (ωCof ω) (-1)) * (DimFreeShadow.blockDiag (Cof ω) ⊗ₖ ωCof ω) := by
    rw [← Matrix.mul_kronecker_mul, pinv _ hbd, pinv _ hωC]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  set v' : (A × κ) × γ → ℂ := fun y => v (e y) with hv'
  have h1 : (DimFreeShadow.blockDiag (Cof ω) ⊗ₖ ωCof ω) *ᵥ v' = 0 := by
    funext x
    have := congrFun hv (e x)
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, hv']
    rw [← Equiv.sum_comp e (fun z => BK (Cof ω) (ωCof ω) (e x) z * v z)]
    apply Finset.sum_congr rfl
    rintro ⟨⟨a', k'⟩, c'⟩ _
    obtain ⟨⟨a, k⟩, c⟩ := x
    simp only [Matrix.kronecker_apply, DimFreeShadow.blockDiag, Matrix.of_apply, BK_apply, he,
      Equiv.prodAssoc_apply]
    split_ifs <;> simp
  have h2 : (Pk ⊗ₖ Q) *ᵥ v' = 0 := by
    rw [hpk, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  have h3 : ω' *ᵥ v' = 0 := by
    rw [← hR, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  funext z
  have := congrFun h3 (e.symm z)
  rw [Pi.zero_apply] at this ⊢
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, hω', hv', Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact (Equiv.sum_comp e (fun w => ω z w * v w)).symm

end part17

end W46D

namespace W46D

section part7

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero recovery)

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem blocks_supp (P : Matrix κ κ ℂ) (Q : Matrix γ γ ℂ) (hPP : P * P = P)
    (X : Matrix (κ × γ) (κ × γ) ℂ) (hX : (P ⊗ₖ Q) * X * (P ⊗ₖ Q) = X) (c c' : γ) :
    P * (Matrix.of fun k k' => X (k, c) (k', c')) * P = Matrix.of fun k k' => X (k, c) (k', c') := by
  have hL : (P ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q) = P ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, hPP, Matrix.one_mul]
  have hR : (P ⊗ₖ Q) * (P ⊗ₖ (1 : Matrix γ γ ℂ)) = P ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, hPP, Matrix.mul_one]
  have h1 : (P ⊗ₖ (1 : Matrix γ γ ℂ)) * X * (P ⊗ₖ (1 : Matrix γ γ ℂ)) = X := by
    calc (P ⊗ₖ (1 : Matrix γ γ ℂ)) * X * (P ⊗ₖ (1 : Matrix γ γ ℂ))
        = (P ⊗ₖ (1 : Matrix γ γ ℂ)) * ((P ⊗ₖ Q) * X * (P ⊗ₖ Q)) * (P ⊗ₖ (1 : Matrix γ γ ℂ)) := by
          rw [hX]
      _ = ((P ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q)) * X * ((P ⊗ₖ Q) * (P ⊗ₖ (1 : Matrix γ γ ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hL, hR, hX]
  ext k k'
  have := congrFun (congrFun h1 (k, c)) (k', c')
  rw [kron_one_sandwich] at this
  rw [this, Matrix.of_apply]

theorem part7 (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (ωC : Matrix γ γ ℂ)
    (hω : ωC.PosSemidef) (X : Matrix (κ × γ) (κ × γ) ℂ)
    (hX : (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) * X *
      (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) = X) :
    recovery (BK C ωC) (QAlgorithms.traceLeft (α := A) (β := κ × γ)) X =
      Matrix.reindex (Equiv.prodAssoc A κ γ) (Equiv.prodAssoc A κ γ)
        (tensorIdRight (γ := γ) (labelCompletion C) X) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have hPP := W46C.supportProj_idem _ hB.1
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.recovery
  simp only [part6 C hC ωC hω _ X hX]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    DimFreeShadow.tensorIdRight, Matrix.of_apply, labelCompletion, Matrix.add_apply,
    Matrix.smul_apply]
  have hY := blocks_supp _ _ hPP X hX c c'
  have hT : ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) *
      (Matrix.of fun k k' => X (k, c) (k', c'))).trace = 0 := by
    conv_lhs => rw [← hY]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  rw [hY, hT]
  simp only [zero_smul, zero_mul, Matrix.zero_apply, add_zero]
  unfold labelRecovery
  rfl

end part7

end W46D

open DimFreeShadow
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported rotatedPetz recovery)

theorem solution {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ]
    [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ x x' : κ × γ, ω (a, x) (a', x') = 0) :
    let C : A → Matrix κ κ ℂ := fun a => Matrix.of fun k k' => ∑ c, ω (a, (k, c)) (a, (k', c))
    let ωC : Matrix γ γ ℂ := Matrix.of fun c c' => ∑ a, ∑ k, ω (a, (k, c)) (a, (k, c'))
    let τ : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ :=
      Matrix.of fun p q => blockDiag C (p.1, p.2.1) (q.1, q.2.1) * ωC p.2.2 q.2.2
    let P : Matrix κ κ ℂ := WildeQIT.Recover.supportProj (∑ a, C a)
    let PQ : Matrix (κ × γ) (κ × γ) ℂ := Matrix.kroneckerMap (· * ·) P (WildeQIT.Recover.supportProj ωC)
    IsSupported ω τ ∧ PQ * QAlgorithms.traceLeft ω = QAlgorithms.traceLeft ω ∧
    (∀ u : ℝ, (∃ Vk : A → Matrix (A × κ) κ ℂ,
        ∀ X : Matrix κ κ ℂ, labelRotated C u X = ∑ a, Vk a * X * (Vk a).conjTranspose) ∧
      ∀ X : Matrix κ κ ℂ, (labelRotated C u X).trace = (P * X).trace) ∧
    (∀ X : Matrix κ κ ℂ, P * X * P = X → (labelRecovery C X).trace = X.trace) ∧
    QAlgorithms.IsChannel (labelCompletion C) ∧
    (∀ u : ℝ, ∀ X : Matrix (κ × γ) (κ × γ) ℂ, PQ * X * PQ = X →
      rotatedPetz τ (QAlgorithms.traceLeft (α := A) (β := κ × γ)) (u / 2) X =
        Matrix.reindex (Equiv.prodAssoc A κ γ) (Equiv.prodAssoc A κ γ)
          (tensorIdRight (γ := γ) (labelRotated C u) X)) ∧
    recovery τ (QAlgorithms.traceLeft (α := A) (β := κ × γ)) (QAlgorithms.traceLeft ω) =
      Matrix.reindex (Equiv.prodAssoc A κ γ) (Equiv.prodAssoc A κ γ)
        (tensorIdRight (γ := γ) (labelCompletion C) (QAlgorithms.traceLeft ω)) := by
  intro C ωC τ P PQ
  have hτ : τ = W46D.BK C ωC := by
    ext ⟨a, k, c⟩ ⟨a', k', c'⟩
    simp only [τ, W46D.BK_apply, DimFreeShadow.blockDiag, Matrix.of_apply]
    split_ifs <;> simp
  obtain ⟨h1, hσ, hσ1⟩ := W46D.part1 ω hω hcl
  have hC : ∀ a, (C a).PosSemidef := by
    intro a
    have e : C a = QAlgorithms.traceRight (ω.submatrix (fun x : κ × γ => (a, x))
        (fun x : κ × γ => (a, x))) := by
      ext k k'; rfl
    rw [e]
    exact W46D.traceRight_psd _ (hω.1.submatrix _)
  set X := QAlgorithms.traceLeft (α := A) (β := κ × γ) ω with hXdef
  have hXd : WildeQIT.IsDensityOperator X := W46D.traceLeft_density ω hω
  have hTR : QAlgorithms.traceRight X = ∑ a, C a := by
    ext k k'
    simp only [QAlgorithms.traceRight, QAlgorithms.traceLeft, hXdef, Matrix.of_apply,
      Matrix.sum_apply, C]
    rw [Finset.sum_comm]
  have hTL : QAlgorithms.traceLeft X = ωC := by
    ext c c'
    simp only [QAlgorithms.traceLeft, hXdef, Matrix.of_apply, ωC]
    rw [Finset.sum_comm]
  have hωC : ωC.PosSemidef := by rw [← hTL]; exact W46D.traceLeft_psd X hXd.1
  have hB : (∑ a, C a).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have h2 : PQ * X = X := by
    have := (DimFreeShadow.lemma_b_1 (U := κ) (V := γ) (n := Unit) (m := Unit)).1 X hXd
    rw [hTR, hTL] at this
    exact this
  have hPQh : PQᴴ = PQ := by
    simp only [PQ]
    rw [Matrix.conjTranspose_kronecker, (W46C.supportProj_herm _ hB.1).eq,
      (W46C.supportProj_herm _ hωC.1).eq]
  have h2' : X * PQ = X := by
    have := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, hPQh, hXd.1.1.eq] at this
    exact this
  have hXPQ : PQ * X * PQ = X := by rw [h2, h2']
  refine ⟨?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hτ]; exact h1
  · intro u
    exact ⟨⟨W46D.Vlab C u, W46D.labelRotated_kraus C hC u⟩, W46D.labelRotated_trace C hC u⟩
  · intro Y hY
    rw [W46D.labelRecovery_trace C hC,
      W46C.supp_of_PXP _ Y (W46C.supportProj_idem _ hB.1) hY]
  · exact W46D.part5 C hC hσ hσ1
  · intro u Y hY
    rw [hτ]
    exact W46D.part6 C hC ωC hωC u Y hY
  · rw [hτ]
    exact W46D.part7 C hC ωC hωC X hXPQ
