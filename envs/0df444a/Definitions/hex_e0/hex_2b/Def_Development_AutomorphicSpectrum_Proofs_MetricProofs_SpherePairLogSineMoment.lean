-- Prove2me | Definitions.hex_e0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpherePairLogSineMoment
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SpherePairLogSineMoment
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:33:29.621767+00:00
-- url     : https://prove2.me/theorems/e02b1198-fff0-5c69-a401-67e766f2f512
-- title:
--   Sphere Pair Log Sine Moment
-- statement:
--   Definitions and structural lemmas for Sphere Pair Log Sine Moment, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SpherePairLogSineMoment.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
import Theorems.hex_09.hex_43.Thm_GlobalTheory_CompanionTheory_Relay_sphere_measure_stereographic_integral
import Theorems.hex_98.hex_c0.Thm_GlobalTheory_T_sphere_measure_stereographic_integral
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp
import Theorems.hex_c5.hex_f8.Thm_PositivityTheory_Xgp_fib_stereo_map_stereo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.FibN ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
namespace GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
noncomputable section
def crd (m : S2) : Fin 3 → ℝ := fun i => (m : E3) i
def dens (a : ℂ) : ℝ := Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2
def stereoMeasure : Measure ℂ := volume.withDensity fun a => ENNReal.ofReal (dens a)
theorem continuous_crd : Continuous crd :=
  continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
theorem dens_nonneg (a : ℂ) : 0 ≤ dens a := by
  unfold dens
  have := Real.pi_pos
  positivity
theorem measurable_nS : Measurable nS := by
  have : Continuous nS := by
    refine continuous_pi fun i => ?_
    unfold nS
    refine Continuous.div ?_ (by fun_prop) fun a => by positivity
    fin_cases i <;> simp <;> fun_prop
  exact this.measurable
theorem stereo_hyp (f : (Fin 3 → ℝ) → ℝ) (hf : Measurable f) :
    (Integrable (fun a : ℂ => f (nS a) * dens a) ↔ Integrable (fun m : S2 => f (crd m)) sphereMeasure) ∧
      ∫ a : ℂ, f (nS a) * dens a = ∫ m : S2, f (crd m) ∂sphereMeasure :=
  (GlobalTheory.T.sphere_measure_stereographic_integral).1 f hf
theorem map_stereo : stereoMeasure.map nS = sphereMeasure.map crd := by
  have := FibreLocal.isProbabilityMeasure_sphere
  ext s hs
  rw [Measure.map_apply measurable_nS hs, Measure.map_apply continuous_crd.measurable hs]
  have hpre := continuous_crd.measurable hs
  have hpre' := measurable_nS hs
  have hf : Measurable (s.indicator (1 : (Fin 3 → ℝ) → ℝ)) := measurable_one.indicator hs
  have hfI : Integrable (fun m : S2 => s.indicator (1 : (Fin 3 → ℝ) → ℝ) (crd m)) sphereMeasure :=
    (integrable_const (1 : ℝ)).indicator hpre
  obtain ⟨h1, h2⟩ := stereo_hyp _ hf
  have hI := h1.2 hfI
  have hnn : 0 ≤ᵐ[volume] fun a => s.indicator (1 : (Fin 3 → ℝ) → ℝ) (nS a) * dens a :=
    Eventually.of_forall fun a => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (dens_nonneg a)
  calc stereoMeasure (nS ⁻¹' s) = ∫⁻ a in nS ⁻¹' s, ENNReal.ofReal (dens a) := withDensity_apply _ hpre'
    _ = ∫⁻ a, ENNReal.ofReal (s.indicator (1 : (Fin 3 → ℝ) → ℝ) (nS a) * dens a) := by
        rw [← lintegral_indicator hpre']
        refine lintegral_congr fun a => ?_
        by_cases ha : nS a ∈ s
        · simp [Set.indicator, ha]
        · simp [Set.indicator, ha]
    _ = ENNReal.ofReal (∫ a, s.indicator (1 : (Fin 3 → ℝ) → ℝ) (nS a) * dens a) :=
        (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    _ = ENNReal.ofReal (∫ m, s.indicator (1 : (Fin 3 → ℝ) → ℝ) (crd m) ∂sphereMeasure) := by rw [h2]
    _ = sphereMeasure (crd ⁻¹' s) := by
        have h3 : ∫ m, s.indicator (1 : (Fin 3 → ℝ) → ℝ) (crd m) ∂sphereMeasure =
            sphereMeasure.real (crd ⁻¹' s) := integral_indicator_one hpre
        rw [h3]
        exact ofReal_measureReal
instance : IsFiniteMeasure stereoMeasure := by
  have := FibreLocal.isProbabilityMeasure_sphere
  constructor
  have h := congrArg (fun μ => μ Set.univ) map_stereo
  simp only [Measure.map_apply measurable_nS MeasurableSet.univ,
    Measure.map_apply continuous_crd.measurable MeasurableSet.univ, Set.preimage_univ] at h
  rw [h]
  simp
def dp {Ω : Type*} (u : Ω → Fin 3 → ℝ) : MvPolynomial (Fin 3) (Ω → ℝ) :=
  ∑ i, X i * C (fun q => u q i)
def pp {Ω : Type*} (u v : Ω → Fin 3 → ℝ) (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) (Ω → ℝ) :=
  aeval ![dp u, dp v] Q
def ker (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := (1 / 2) * Real.log ((1 - ∑ i, p.1 i * p.2 i) / 2)
end
end GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo


