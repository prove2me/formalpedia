-- Prove2me | Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
-- name    : CVQKD_Components_Squeezing
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:01.593837+00:00
-- url     : https://prove2.me/theorems/e7b81b3a-7680-5174-9603-954c793277cb
-- title:
--   CVQKD definitions for Components / Squeezing
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.Squeezing` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The specialised two-mode squeezing unitary. Optical Parseval and the absolutely integrable Gaussian identity prove the Gram identity. Both signs are constructed; the adjoint kernel then proves the full inverse, rather than mistaking a Gram-preserving isometry for a surjective operator. Specifically, it provides `squeezedCoherentCombination`, `squeezedCoherentCombination_inner`, `squeezedCoherentCombination_norm`, `squeezedCoherent_gram`, `squeezing`, `squeezingIsometry`, `squeezingKernel_adjoint`, `squeezingMap`, `squeezingMap_adjoint`, `squeezingMap_coherent`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.Squeezing` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/Squeezing.lean#L15-L217

import Definitions.hex_49.hex_fb.Def_CVQKD_Components_OffDiagonalGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_ee.hex_82.Def_CVQKD_Components_SqueezedCoherent
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

/-! The specialised two-mode squeezing unitary. Optical Parseval and the
absolutely integrable Gaussian identity prove the Gram identity. Both signs
are constructed; the adjoint kernel then proves the full inverse, rather
than mistaking a Gram-preserving isometry for a surjective operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne

 def squeezeGramConstant (z : ℂ) (u v : ℂ × ℂ) : ℂ :=
  -((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 -
    z * conj u.1 * conj u.2 - conj z * v.1 * v.2

 theorem squeezingKernel_gram_factorization {z : ℂ} (hz : ‖z‖ < 1)
    (u v t : ℂ × ℂ) :
    conj (squeezingKernel z t u) * squeezingKernel z t v =
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.exp (squeezeGramConstant z u v)) *
        twoModeGaussianOffDiagonal 1 z
          ((squeezingScale z : ℂ) * conj u.1) ((squeezingScale z : ℂ) * conj u.2)
          ((squeezingScale z : ℂ) * v.1) ((squeezingScale z : ℂ) * v.2) t.1 t.2 := by
  simp only [squeezingKernel, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [twoModeGaussianOffDiagonal]
  calc
    _ = (squeezingScale z : ℂ) ^ 2 * Complex.exp
      (conj (-((‖t.1‖ ^ 2 + ‖t.2‖ ^ 2 + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 : ℝ) : ℂ) / 2 +
        z * conj t.1 * conj t.2 - conj z * u.1 * u.2 +
        (squeezingScale z : ℂ) * (conj t.1 * u.1 + conj t.2 * u.2)) +
       (-((‖t.1‖ ^ 2 + ‖t.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
        z * conj t.1 * conj t.2 - conj z * v.1 * v.2 +
        (squeezingScale z : ℂ) * (conj t.1 * v.1 + conj t.2 * v.2))) := by
          simp only [Complex.exp_add]
          ring
    _ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.exp
      (squeezeGramConstant z u v +
        (-(‖t.1‖ : ℂ) ^ 2 - (‖t.2‖ : ℂ) ^ 2 +
          (1 : ℂ) * conj z * t.1 * t.2 + z * conj t.1 * conj t.2 +
          ((squeezingScale z : ℂ) * conj u.1) * t.1 +
          ((squeezingScale z : ℂ) * conj u.2) * t.2 +
          ((squeezingScale z : ℂ) * v.1) * conj t.1 +
          ((squeezingScale z : ℂ) * v.2) * conj t.2)) := by
      rw [← Complex.ofReal_pow, squeezingScale_sq hz]
      congr 2
      simp only [squeezeGramConstant, map_add, map_sub, map_neg, map_div₀, map_mul,
        Complex.conj_ofReal, map_ofNat, starRingEnd_self_apply]
      push_cast
      ring
    _ = _ := by simp only [Complex.exp_add, Complex.ofReal_one]; ring

 theorem squeezingGram_sources {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    (((squeezingScale z : ℂ) * conj u.1) * ((squeezingScale z : ℂ) * v.1) +
      ((squeezingScale z : ℂ) * conj u.2) * ((squeezingScale z : ℂ) * v.2) +
      z * ((squeezingScale z : ℂ) * conj u.1) * ((squeezingScale z : ℂ) * conj u.2) +
      conj z * ((squeezingScale z : ℂ) * v.1) * ((squeezingScale z : ℂ) * v.2)) /
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) =
      conj u.1 * v.1 + conj u.2 * v.2 + z * conj u.1 * conj u.2 + conj z * v.1 * v.2 := by
  rw [← squeezingScale_sq hz, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr (squeezingScale_pos hz).ne']

/-- The coherent Gram identity is evaluated through full optical Parseval. -/
theorem squeezedCoherent_gram {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    inner ℂ (squeezedCoherent z u) (squeezedCoherent z v) =
      inner ℂ (twoModeCoherent u) (twoModeCoherent v) := by
  rw [← integral_opticalAmplitude_inner]
  simp only [opticalAmplitude, squeezedCoherent_opticalKernel hz]
  simp_rw [squeezingKernel_gram_factorization hz]
  rw [integral_const_mul]
  have hm : opticalMeasure (ABModes 1) =
      ENNReal.ofReal ((Real.pi ^ 2)⁻¹) • (volume : Measure (Amplitudes (ABModes 1))) := by
    simp [opticalMeasure, ABModes]
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  change (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.exp (squeezeGramConstant z u v)) *
    ((((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) * (∫ α : Amplitudes (ABModes 1),
      twoModeGaussianOffDiagonal 1 z ((squeezingScale z : ℂ) * conj u.1)
        ((squeezingScale z : ℂ) * conj u.2) ((squeezingScale z : ℂ) * v.1)
        ((squeezingScale z : ℂ) * v.2) (α (0,0)) (α (0,1)))) = _
  rw [integral_oneCopyABCoordinates (fun t => twoModeGaussianOffDiagonal 1 z
    ((squeezingScale z : ℂ) * conj u.1) ((squeezingScale z : ℂ) * conj u.2)
    ((squeezingScale z : ℂ) * v.1) ((squeezingScale z : ℂ) * v.2) t.1 t.2),
    integral_twoModeGaussian_offDiagonal (by norm_num : (0 : ℝ) ≤ 1) le_rfl hz]
  simp only [Complex.ofReal_one, one_mul]
  rw [squeezingGram_sources hz, twoModeCoherent_inner]
  have hg : (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg z]
  have hcoeff : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) *
      ((Real.pi ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    have hgc : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hg
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hgc]
  calc
    _ = (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) *
          ((Real.pi ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) *
        (Complex.exp (squeezeGramConstant z u v) *
          Complex.exp (conj u.1 * v.1 + conj u.2 * v.2 +
            z * conj u.1 * conj u.2 + conj z * v.1 * v.2)) := by ring
    _ = _ := by
      rw [hcoeff, one_mul, ← Complex.exp_add]
      congr 1
      unfold squeezeGramConstant
      ring

def twoModeCoherentCombination : ((ℂ × ℂ) →₀ ℂ) →ₗ[ℂ] Space (ABModes 1) :=
  Finsupp.linearCombination ℂ twoModeCoherent

def squeezedCoherentCombination (z : ℂ) : ((ℂ × ℂ) →₀ ℂ) →ₗ[ℂ] Space (ABModes 1) :=
  Finsupp.linearCombination ℂ (squeezedCoherent z)

theorem twoModeCoherentCombination_denseRange : DenseRange twoModeCoherentCombination := by
  have ho : (Submodule.span ℂ (Set.range twoModeCoherent))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply eq_zero_of_optical_inner_eq_zero
    intro α
    rw [← twoModeAmplitude_eq α]
    exact (Submodule.mem_orthogonal _ v).mp hv (twoModeCoherent (α (0,0), α (0,1)))
      (Submodule.subset_span ⟨(α (0,0), α (0,1)), rfl⟩)
  have hd : (Submodule.span ℂ (Set.range twoModeCoherent)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ho]
    simp
  change Dense (LinearMap.range twoModeCoherentCombination : Set (Space (ABModes 1)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  simpa only [twoModeCoherentCombination, Finsupp.range_linearCombination] using hd

theorem squeezedCoherentCombination_inner {z : ℂ} (hz : ‖z‖ < 1)
    (p q : (ℂ × ℂ) →₀ ℂ) :
    inner ℂ (squeezedCoherentCombination z p) (squeezedCoherentCombination z q) =
      inner ℂ (twoModeCoherentCombination p) (twoModeCoherentCombination q) := by
  simp only [squeezedCoherentCombination, twoModeCoherentCombination,
    Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, squeezedCoherent_gram hz]

theorem squeezedCoherentCombination_norm {z : ℂ} (hz : ‖z‖ < 1) (p : (ℂ × ℂ) →₀ ℂ) :
    ‖squeezedCoherentCombination z p‖ = ‖twoModeCoherentCombination p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    squeezedCoherentCombination_inner hz]

def squeezingMap (z : ℂ) : Space (ABModes 1) →L[ℂ] Space (ABModes 1) :=
  (squeezedCoherentCombination z).extendOfNorm twoModeCoherentCombination

theorem squeezingMap_combination {z : ℂ} (hz : ‖z‖ < 1) (p : (ℂ × ℂ) →₀ ℂ) :
    squeezingMap z (twoModeCoherentCombination p) = squeezedCoherentCombination z p := by
  apply LinearMap.extendOfNorm_eq twoModeCoherentCombination_denseRange
  exact ⟨1, fun q => by simpa using (squeezedCoherentCombination_norm hz q).le⟩

theorem squeezingMap_coherent {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ × ℂ) :
    squeezingMap z (twoModeCoherent u) = squeezedCoherent z u := by
  have h := squeezingMap_combination hz (Finsupp.single u 1)
  simpa only [twoModeCoherentCombination, squeezedCoherentCombination,
    Finsupp.linearCombination_single, one_smul] using h

theorem squeezingMap_norm {z : ℂ} (hz : ‖z‖ < 1) (x : Space (ABModes 1)) :
    ‖squeezingMap z x‖ = ‖x‖ := by
  refine twoModeCoherentCombination_denseRange.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [squeezingMap_combination hz, squeezedCoherentCombination_norm hz]

def squeezingIsometry (z : ℂ) (hz : ‖z‖ < 1) : Space (ABModes 1) →ₗᵢ[ℂ] Space (ABModes 1) where
  toLinearMap := (squeezingMap z).toLinearMap
  norm_map' := squeezingMap_norm hz

theorem squeezingMap_opticalKernel {z : ℂ} (hz : ‖z‖ < 1) (α β : Amplitudes (ABModes 1)) :
    inner ℂ (opticalCoherent α) (squeezingMap z (opticalCoherent β)) =
      squeezingKernel z (α (0,0), α (0,1)) (β (0,0), β (0,1)) := by
  have h := squeezingMap_coherent hz (β (0,0), β (0,1))
  simp only [twoModeCoherent, twoModeAmplitude_eq] at h
  rw [h, squeezedCoherent_opticalKernel hz]

theorem squeezingKernel_adjoint (z : ℂ) (u v : ℂ × ℂ) :
    squeezingKernel (-z) u v = conj (squeezingKernel z v u) := by
  simp only [squeezingKernel, squeezingScale_neg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2
  simp only [map_add, map_sub, map_neg, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, starRingEnd_self_apply]
  push_cast
  ring

/-- The separately constructed negative-parameter isometry is the full adjoint. -/
theorem squeezingMap_adjoint {z : ℂ} (hz : ‖z‖ < 1) :
    (squeezingMap z).adjoint = squeezingMap (-z) := by
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    squeezingMap_opticalKernel hz,
    squeezingMap_opticalKernel (by simpa only [norm_neg] using hz), squeezingKernel_adjoint]

theorem squeezingMap_neg_comp {z : ℂ} (hz : ‖z‖ < 1) :
    (squeezingMap (-z)).comp (squeezingMap z) =
      ContinuousLinearMap.id ℂ (Space (ABModes 1)) := by
  rw [← squeezingMap_adjoint hz]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v ((squeezingMap z).adjoint (squeezingMap z x)) = inner ℂ v x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (squeezingIsometry z hz).inner_map_map v x

/-- A genuine unitary on the full two-mode space, including both inverse laws. -/
def squeezing (z : ℂ) (hz : ‖z‖ < 1) : Space (ABModes 1) ≃ₗᵢ[ℂ] Space (ABModes 1) where
  toLinearEquiv :=
    { (squeezingMap z).toLinearMap with
      invFun := squeezingMap (-z)
      left_inv := fun x => congrArg (fun T : Space (ABModes 1) →L[ℂ] Space (ABModes 1) => T x)
        (squeezingMap_neg_comp hz)
      right_inv := fun x => by
        have h := congrArg (fun T : Space (ABModes 1) →L[ℂ] Space (ABModes 1) => T x)
          (squeezingMap_neg_comp (z := -z) (by simpa only [norm_neg] using hz))
        change squeezingMap z (squeezingMap (-z) x) = x
        simpa only [neg_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h }
  norm_map' := squeezingMap_norm hz

end CVQKD.Components


