-- Prove2me | Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
-- name    : CVQKD_Heterodyne_Resolution
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:05.568497+00:00
-- url     : https://prove2.me/theorems/4bd47470-3a7a-534c-a994-6c65c13828e3
-- title:
--   CVQKD definitions for Heterodyne / Resolution
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.Resolution` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Full optical coherent-state resolution of the identity The scalar analysis map is constructed from the checked Gaussian moments. Its `L²` representative is identified almost everywhere with the actual full-Fock coherent overlap by taking convergent subsequences of finite occupation sums. No resolution-of-identity hypothesis or occupation cutoff is imposed. Specifically, it provides `continuous_opticalAmplitude`, `integrable_opticalAmplitude_inner`, `integrable_opticalAmplitude_inner_volume`, `integrable_opticalAmplitude_norm_sq`, `integrable_opticalAmplitude_norm_sq_volume`, `integral_opticalAmplitude_inner`, `integral_opticalAmplitude_norm_sq`, `integral_opticalAmplitude_norm_sq_volume`, `integral_opticalCoeff_inner_opticalMeasure`, `lintegral_opticalAmplitude_norm_sq`, and 11 further auxiliary declarations (21 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.Resolution` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Resolution.lean#L23-L199

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Full optical coherent-state resolution of the identity

The scalar analysis map is constructed from the checked Gaussian moments. Its
`L²` representative is identified almost everywhere with the actual full-Fock
coherent overlap by taking convergent subsequences of finite occupation sums.
No resolution-of-identity hypothesis or occupation cutoff is imposed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology ENNReal
open MeasureTheory Filter

namespace CVQKD.Heterodyne
open CVQKD.Fock

/-- The ordinary optical measure `π^(-|M|) d²α`, without a Gaussian density. -/
def opticalMeasure (M : Type*) [Fintype M] : Measure (Amplitudes M) :=
  ENNReal.ofReal ((Real.pi ^ Fintype.card M)⁻¹) • volume

instance opticalMeasure_sigmaFinite (M : Type*) [Fintype M] : SigmaFinite (opticalMeasure M) :=
  inferInstanceAs (SigmaFinite (Real.toNNReal ((Real.pi ^ Fintype.card M)⁻¹) •
    (volume : Measure (Amplitudes M))))

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The actual coherent-state overlap in the full occupation Hilbert space. -/
def opticalAmplitude (v : Space M) (α : Amplitudes M) : ℂ :=
  inner ℂ (opticalCoherent α) v

theorem continuous_opticalAmplitude (v : Space M) : Continuous (opticalAmplitude v) :=
  continuous_opticalCoherent.inner continuous_const

theorem integral_opticalCoeff_inner_opticalMeasure (d e : Occupation M) :
    (∫ α, conj (opticalCoeff α d) * opticalCoeff α e ∂opticalMeasure M) =
      if d = e then 1 else 0 := by
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_opticalCoeff_inner]
  by_cases h : d = e
  · simp only [if_pos h]
    rw [Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (pow_ne_zero (Fintype.card M) Real.pi_ne_zero))
  · simp only [if_neg h, smul_zero]

omit [DecidableEq M] in
 theorem memLp_conj_opticalCoeff (d : Occupation M) :
    MemLp (fun α : Amplitudes M => conj (opticalCoeff α d)) 2 (opticalMeasure M) := by
  have hc : Continuous (fun α : Amplitudes M => conj (opticalCoeff α d)) := by
    simp only [opticalCoeff, exponentialCoeff]
    fun_prop
  have hi := (integrable_opticalCoeff_inner d d).norm
  simp only [norm_mul, Complex.norm_conj, ← pow_two] at hi
  have hm : MemLp (fun α : Amplitudes M => conj (opticalCoeff α d)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    simpa only [Complex.norm_conj] using hi
  exact hm.smul_measure ENNReal.ofReal_ne_top

 def coefficientL2 (d : Occupation M) : Lp ℂ 2 (opticalMeasure M) :=
  (memLp_conj_opticalCoeff d).toLp (fun α => conj (opticalCoeff α d))

omit [DecidableEq M] in
 theorem coefficientL2_ae (d : Occupation M) :
    coefficientL2 d =ᵐ[opticalMeasure M] fun α => conj (opticalCoeff α d) :=
  (memLp_conj_opticalCoeff d).coeFn_toLp

 theorem coefficientL2_orthonormal : Orthonormal ℂ (coefficientL2 (M := M)) := by
  rw [orthonormal_iff_ite]
  intro d e
  rw [L2.inner_def]
  calc
    _ = ∫ α, conj (opticalCoeff α e) * opticalCoeff α d ∂opticalMeasure M := by
      apply integral_congr_ae
      filter_upwards [coefficientL2_ae d, coefficientL2_ae e] with α hd he
      simp [hd, he, RCLike.inner_apply]
    _ = _ := by rw [integral_opticalCoeff_inner_opticalMeasure]; simp only [eq_comm]

/-- The isometric scalar optical analysis map, constructed from coefficient moments. -/
def opticalAnalysis : Space M →ₗᵢ[ℂ] Lp ℂ 2 (opticalMeasure M) :=
  coefficientL2_orthonormal.orthogonalFamily.linearIsometry

 theorem hasSum_opticalAnalysis (v : Space M) :
    HasSum (fun d => v d • coefficientL2 d) (opticalAnalysis v) := by
  exact coefficientL2_orthonormal.orthogonalFamily.hasSum_linearIsometry v

/-- Identification with the actual coherent overlap, rather than an abstract
`L²` function defined only through its occupation expansion. -/
theorem opticalAnalysis_ae (v : Space M) :
    opticalAnalysis v =ᵐ[opticalMeasure M] opticalAmplitude v := by
  classical
  have hc : ∀ᵐ α ∂opticalMeasure M, ∀ d : Occupation M,
      coefficientL2 d α = conj (opticalCoeff α d) :=
    ae_all_iff.mpr coefficientL2_ae
  have hm : ∀ᵐ α ∂opticalMeasure M, ∀ d : Occupation M,
      (v d • coefficientL2 d : Lp ℂ 2 (opticalMeasure M)) α = v d * coefficientL2 d α :=
    ae_all_iff.mpr (fun d => Lp.coeFn_smul (v d) (coefficientL2 d))
  have hfin : ∀ᵐ α ∂opticalMeasure M, ∀ s : Finset (Occupation M),
      (∑ d ∈ s, v d • coefficientL2 d : Lp ℂ 2 (opticalMeasure M)) α =
        ∑ d ∈ s, v d * conj (opticalCoeff α d) := by
    apply ae_all_iff.mpr
    intro s
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun d => v d • coefficientL2 d), hc, hm]
      with α hs hαc hαm
    rw [hs]
    exact Finset.sum_congr rfl (fun d _ => by rw [hαm, hαc])
  have hp (α : Amplitudes M) :
      HasSum (fun d => v d * conj (opticalCoeff α d)) (opticalAmplitude v α) := by
    simpa only [opticalAmplitude, RCLike.inner_apply, opticalCoherent_apply] using
      lp.hasSum_inner (𝕜 := ℂ) (opticalCoherent α) v
  obtain ⟨s, hs, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hasSum_opticalAnalysis v)).exists_seq_tendsto_ae'
  filter_upwards [hlim, hfin] with α hαlim hαfin
  have hl : Tendsto (fun k => ∑ d ∈ s k, v d * conj (opticalCoeff α d)) atTop
      (𝓝 (opticalAnalysis v α)) := by
    simpa only [hαfin] using hαlim
  exact tendsto_nhds_unique hl ((hp α).comp hs)

/-- Square integrability of every actual full-Fock coherent overlap. -/
theorem memLp_opticalAmplitude (v : Space M) :
    MemLp (opticalAmplitude v) 2 (opticalMeasure M) :=
  MemLp.ae_eq (opticalAnalysis_ae v) (Lp.memLp (opticalAnalysis v))

theorem integrable_opticalAmplitude_inner (v w : Space M) :
    Integrable (fun α => conj (opticalAmplitude v α) * opticalAmplitude w α)
      (opticalMeasure M) := by
  have h := L2.integrable_inner (𝕜 := ℂ) (opticalAnalysis v) (opticalAnalysis w)
  apply h.congr
  filter_upwards [opticalAnalysis_ae v, opticalAnalysis_ae w] with α hv hw
  simp only [hv, hw, RCLike.inner_apply, mul_comm]

/-- The weak matrix-element resolution of the identity on the entire Fock space. -/
theorem integral_opticalAmplitude_inner (v w : Space M) :
    (∫ α, conj (opticalAmplitude v α) * opticalAmplitude w α ∂opticalMeasure M) =
      inner ℂ v w := by
  calc
    _ = inner ℂ (opticalAnalysis v) (opticalAnalysis w) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [opticalAnalysis_ae v, opticalAnalysis_ae w] with α hv hw
      simp only [hv, hw, RCLike.inner_apply, mul_comm]
    _ = _ := opticalAnalysis.inner_map_map v w

theorem integrable_opticalAmplitude_norm_sq (v : Space M) :
    Integrable (fun α => ‖opticalAmplitude v α‖ ^ 2) (opticalMeasure M) :=
  (memLp_opticalAmplitude v).integrable_norm_pow (by norm_num)

/-- Exact full-Fock Parseval identity with the optical normalization. -/
theorem integral_opticalAmplitude_norm_sq (v : Space M) :
    (∫ α, ‖opticalAmplitude v α‖ ^ 2 ∂opticalMeasure M) = ‖v‖ ^ 2 := by
  have h := integral_opticalAmplitude_inner v v
  have hi : (∫ α, conj (opticalAmplitude v α) * opticalAmplitude v α ∂opticalMeasure M) =
      ((∫ α, ‖opticalAmplitude v α‖ ^ 2 ∂opticalMeasure M) : ℝ) := by
    simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact integral_complex_ofReal
  rw [hi, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  exact Complex.ofReal_injective h

/-- The same Parseval identity for ordinary unscaled Euclidean volume. -/
theorem integral_opticalAmplitude_norm_sq_volume (v : Space M) :
    (∫ α : Amplitudes M, ‖opticalAmplitude v α‖ ^ 2) =
      Real.pi ^ Fintype.card M * ‖v‖ ^ 2 := by
  have h := integral_opticalAmplitude_norm_sq v
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  calc
    _ = Real.pi ^ Fintype.card M *
        ((Real.pi ^ Fintype.card M)⁻¹ * ∫ α, ‖opticalAmplitude v α‖ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
    _ = _ := by rw [h]

/-- Tonelli-ready form of the exact optical Parseval identity. -/
theorem lintegral_opticalAmplitude_norm_sq (v : Space M) :
    (∫⁻ α, ENNReal.ofReal (‖opticalAmplitude v α‖ ^ 2) ∂opticalMeasure M) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_opticalAmplitude_norm_sq v)
    (Filter.Eventually.of_forall (fun α => sq_nonneg _)),
    integral_opticalAmplitude_norm_sq]

theorem integrable_opticalAmplitude_norm_sq_volume (v : Space M) :
    Integrable (fun α : Amplitudes M => ‖opticalAmplitude v α‖ ^ 2) volume := by
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalAmplitude_norm_sq v)

theorem integrable_opticalAmplitude_inner_volume (v w : Space M) :
    Integrable (fun α : Amplitudes M => conj (opticalAmplitude v α) * opticalAmplitude w α)
      volume := by
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalAmplitude_inner v w)

end CVQKD.Heterodyne


