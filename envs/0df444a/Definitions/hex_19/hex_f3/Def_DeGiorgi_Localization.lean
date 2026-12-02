-- Prove2me | Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
-- name    : DeGiorgi_Localization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:13:12.937896+00:00
-- url     : https://prove2.me/theorems/19f38841-78bf-56c9-b8e9-79e1c17b5d49
-- title:
--   Localization
-- statement:
--   Definitions and structural lemmas for Localization, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace EllipticCoeff
noncomputable def restrict
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    EllipticCoeff d Ω' where
  a := A.a
  lam := A.lam
  Λ := A.Λ
  measurable_comp := A.measurable_comp
  hlam := A.hlam
  hΛ := A.hΛ
  coercive := ae_restrict_of_ae_restrict_of_subset hsub A.coercive
  coercive_inv := ae_restrict_of_ae_restrict_of_subset hsub A.coercive_inv
@[simp] theorem restrict_a
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).a = A.a := rfl
@[simp] theorem restrict_lam
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).lam = A.lam := rfl
@[simp] theorem restrict_Λ
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).Λ = A.Λ := rfl
end EllipticCoeff
namespace NormalizedEllipticCoeff
noncomputable def restrict
    {Ω Ω' : Set E} (A : NormalizedEllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    NormalizedEllipticCoeff d Ω' := by
  refine ⟨A.1.restrict hsub, by simp⟩
end NormalizedEllipticCoeff
noncomputable def affineMeasurableEmbedding
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding (fun z : E => x₀ + R • z) :=
  ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
    ((Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv.measurableEmbedding)
noncomputable def ballIndicatorWitnessOn
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r)) :
    MemW1pWitness 2 ((Metric.ball c r).indicator φ) Ω := by
  let hφ0_real : MemW01p (ENNReal.ofReal (2 : ℝ)) φ (Metric.ball c r) := by
    simpa using hφ0
  let hφ_real : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) φ (Metric.ball c r) := by
    refine
      { memLp := ?_
        weakGrad := hφ.weakGrad
        weakGrad_component_memLp := ?_
        isWeakGrad := hφ.isWeakGrad }
    · simpa using hφ.memLp
    · intro i
      simpa using hφ.weakGrad_component_memLp i
  let hφExtUniv : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) ((Metric.ball c r).indicator φ) Set.univ :=
    zeroExtend_memW1pWitness_p (d := d) Metric.isOpen_ball
      (p := 2) (by norm_num : (1 : ℝ) < 2) hφ0_real hφ_real
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by
    norm_num
  simpa [htwo] using hφExtUniv.restrict hΩ (by intro x hx; simp)
omit [NeZero d] in
@[simp] lemma cast_MemW1pWitness_weakGrad
    {p q : ENNReal} {Ω : Set E} {f : E → ℝ}
    (hpq : p = q) (h : MemW1pWitness p f Ω) :
    (Eq.mp (by cases hpq; rfl : MemW1pWitness p f Ω = MemW1pWitness q f Ω) h).weakGrad =
      h.weakGrad := by
  cases hpq
  rfl
@[simp] lemma ballIndicatorWitnessOn_weakGrad_apply
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r))
    (x : E) (i : Fin d) :
    (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ).weakGrad x i =
      (Metric.ball c r).indicator (fun y => hφ.weakGrad y i) x := by
  let hφ0_real : MemW01p (ENNReal.ofReal (2 : ℝ)) φ (Metric.ball c r) := by
    simpa using hφ0
  let hφ_real : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) φ (Metric.ball c r) := by
    refine
      { memLp := ?_
        weakGrad := hφ.weakGrad
        weakGrad_component_memLp := ?_
        isWeakGrad := hφ.isWeakGrad }
    · simpa using hφ.memLp
    · intro j
      simpa using hφ.weakGrad_component_memLp j
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by
    norm_num
  let hφExtUniv : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) ((Metric.ball c r).indicator φ) Set.univ :=
    zeroExtend_memW1pWitness_p (d := d) Metric.isOpen_ball
      (p := 2) (by norm_num : (1 : ℝ) < 2) hφ0_real hφ_real
  let hφExt : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) ((Metric.ball c r).indicator φ) Ω :=
    hφExtUniv.restrict hΩ (by intro y hy; simp)
  have hcast :
      (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ).weakGrad = hφExt.weakGrad := by
    unfold ballIndicatorWitnessOn
    simpa [htwo, hφExtUniv, hφExt] using
      cast_MemW1pWitness_weakGrad htwo hφExt
  have hraw :
      hφExt.weakGrad x i = (Metric.ball c r).indicator (fun y => hφ.weakGrad y i) x := by
    simp [hφExt, hφExtUniv, zeroExtend_memW1pWitness_p, MemW1pWitness.restrict, hφ_real]
  simpa [hcast] using hraw
noncomputable def MemW1pWitness.of_ae_eq
    {Ω : Set E} {f g : E → ℝ}
    (hfg : f =ᵐ[volume.restrict Ω] g)
    (hw : MemW1pWitness 2 f Ω) :
    MemW1pWitness 2 g Ω := by
  refine
    { memLp := (memLp_congr_ae hfg).1 hw.memLp
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := hw.weakGrad_component_memLp
      isWeakGrad := ?_ }
  intro i φ hφ hφ_supp hφ_sub
  have hweak := hw.isWeakGrad i φ hφ hφ_supp hφ_sub
  have hcongr :
      (fun x => g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Ω]
        (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    filter_upwards [hfg] with x hx
    simp [hx]
  calc
    ∫ x in Ω, g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
            exact integral_congr_ae hcongr
    _ = -∫ x in Ω, hw.weakGrad x i * φ x := hweak
end DeGiorgi


