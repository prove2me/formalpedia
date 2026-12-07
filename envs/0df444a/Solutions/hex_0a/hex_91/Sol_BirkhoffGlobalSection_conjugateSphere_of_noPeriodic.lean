-- Prove2me | solution 1 for BirkhoffGlobalSection.conjugateSphere_of_noPeriodic
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T09:47:39.576025+00:00
-- url     : https://prove2.me/submissions/11c5c240-9c94-4813-a5c8-074944984be5

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval
import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
import Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
import Theorems.hex_95.hex_91.Thm_BirkhoffGlobalSection_exitSetup_rotation_exists
import Theorems.hex_f7.hex_f8.Thm_BirkhoffGlobalSection_conjData_exists
import Theorems.hex_48.hex_d8.Thm_BirkhoffGlobalSection_conjugateSphere_of_conjData
namespace BirkhoffGlobalSection
section
open Set Filter Topology
open scoped ContDiff NNReal
universe u
namespace SmoothFlow
noncomputable section
lemma natle' (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤))
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : ℝ → E → E} {R : ℝ}
end
end SmoothFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
open SmoothFlow
lemma nrm_eq_zero {y : Phase} (h : nrm y = 0) : y = 0 := by
  simp only [nrm, phaseDot] at h
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]
variable {W : ℝ → Phase → Phase}
variable {X : ℝ → Phase → Phase} {R : ℝ}
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
open SmoothFlow
variable {γ₁ γ₂ : Plane → Phase} (hγ₁ : TKnot γ₁) (hγ₂ : TKnot γ₂) (T : Tube γ₁)
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
def p0pt : Phase := ![0, 1, 0, 0]
lemma LuFun_p0 (p : Phase) : LuFun p p0pt = p := by
  ext i; fin_cases i <;> simp [LuFun, p0pt]
lemma LuFun_nrm (p y : Phase) : nrm (LuFun p y) = nrm p * nrm y := by
  simp only [nrm, phaseDot, LuFun]; simp; ring
lemma LuFun_lam (p y v : Phase) :
    phaseRadialContact (LuFun p y) (LuFun p v) = nrm p * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, nrm, phaseDot, LuFun]; simp; ring
lemma LuAdj_LuFun {p : Phase} (hp : nrm p = 1) (y : Phase) : LuAdj p (LuFun p y) = y := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i
  · simp [LuAdj, LuFun]; linear_combination (y 0) * h
  · simp [LuAdj, LuFun]; linear_combination (y 1) * h
  · simp [LuAdj, LuFun]; linear_combination (y 2) * h
  · simp [LuAdj, LuFun]; linear_combination (y 3) * h
lemma LuFun_LuAdj {p : Phase} (hp : nrm p = 1) (y : Phase) : LuFun p (LuAdj p y) = y := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i
  · simp [LuAdj, LuFun]; linear_combination (y 0) * h
  · simp [LuAdj, LuFun]; linear_combination (y 1) * h
  · simp [LuAdj, LuFun]; linear_combination (y 2) * h
  · simp [LuAdj, LuFun]; linear_combination (y 3) * h
lemma Lu_apply (p y : Phase) : Lu p y = LuFun p y := rfl
lemma LuA_apply (p y : Phase) : LuA p y = LuAdj p y := rfl
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
def adjv (M : Plane →L[ℝ] Plane) (w : Plane) : Plane :=
  ![mat M 1 1 * w 0 - mat M 0 1 * w 1, -mat M 1 0 * w 0 + mat M 0 0 * w 1]
lemma plane_expand (w : Plane) : w = w 0 • e0 + w 1 • e1 := by
  ext i; fin_cases i <;> simp [planeCoordinateVector]
lemma map_plane {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (M : Plane →L[ℝ] E) (w : Plane) : M w = w 0 • M e0 + w 1 • M e1 := by
  conv_lhs => rw [plane_expand w]
  simp [map_add, map_smul]
lemma adjv_map (M : Plane →L[ℝ] Plane) (w : Plane) : adjv M (M w) = detP M • w := by
  rw [map_plane M w]
  ext i; fin_cases i <;> simp [adjv, detP, mat] <;> ring
variable {f : Plane → Phase} {ψ : Plane → Plane}
theorem diskChar_comp {v : Plane} (hf : DifferentiableAt ℝ f (ψ v))
    (hψ : DifferentiableAt ℝ ψ v) :
    diskCharacteristic (f ∘ ψ) v = adjv (fderiv ℝ ψ v) (diskCharacteristic f (ψ v)) := by
  have hc : fderiv ℝ (f ∘ ψ) v = (fderiv ℝ f (ψ v)).comp (fderiv ℝ ψ v) := fderiv_comp v hf hψ
  set M := fderiv ℝ ψ v
  set F := fderiv ℝ f (ψ v)
  set z := f (ψ v)
  have hl : ∀ w : Plane, phaseRadialContact z (F w) =
      w 0 * phaseRadialContact z (F e0) + w 1 * phaseRadialContact z (F e1) := by
    intro w
    rw [map_plane F w, ← lamL_apply, map_add, map_smul, map_smul]
    simp [lamL_apply]
  have hz : (f ∘ ψ) v = z := rfl
  ext i; fin_cases i
  · show phaseRadialContact ((f ∘ ψ) v) (fderiv ℝ (f ∘ ψ) v e1) = _
    rw [hc, ContinuousLinearMap.comp_apply, hz, hl]
    simp [adjv, mat, diskCharacteristic]
    ring
  · show -phaseRadialContact ((f ∘ ψ) v) (fderiv ℝ (f ∘ ψ) v e0) = _
    rw [hc, ContinuousLinearMap.comp_apply, hz, hl]
    simp [adjv, mat, diskCharacteristic]
    ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma diskChar_Lu {p : Phase} (hp : nrm p = 1) {f : Plane → Phase} {u : Plane}
    (hf : DifferentiableAt ℝ f u) :
    diskCharacteristic (fun v => Lu p (f v)) u = diskCharacteristic f u := by
  have hd : fderiv ℝ (fun v => Lu p (f v)) u = (Lu p).comp (fderiv ℝ f u) :=
    ((Lu p).hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  ext i; fin_cases i <;>
    simp only [diskCharacteristic, hd, ContinuousLinearMap.comp_apply] <;>
    simp only [Lu_apply, LuFun_lam, hp, one_mul]
def adjL : (Plane →L[ℝ] Plane) →L[ℝ] Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Plane →ₗ[ℝ] Plane) ≃ₗ[ℝ] (Plane →L[ℝ] Plane)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun M w => adjv M w)
        (fun M M' w => by ext i; fin_cases i <;> simp [adjv, mat] <;> ring)
        (fun c M w => by ext i; fin_cases i <;> simp [adjv, mat] <;> ring)
        (fun M w w' => by ext i; fin_cases i <;> simp [adjv, mat] <;> ring)
        (fun c M w => by ext i; fin_cases i <;> simp [adjv, mat] <;> ring))
lemma adjL_apply (M : Plane →L[ℝ] Plane) (w : Plane) : adjL M w = adjv M w := rfl
variable {f : Plane → Phase} {ψ : Plane → Plane}
theorem diskChar_comp_lin {v₀ : Plane} {κ : ℝ} {U : Set Plane} (hU : U ∈ 𝓝 v₀)
    (hf : ∀ v ∈ U, DifferentiableAt ℝ f (ψ v)) (hψ2 : ContDiffAt ℝ 2 ψ v₀)
    (hψ : ∀ v ∈ U, DifferentiableAt ℝ ψ v)
    (hY : DifferentiableAt ℝ (diskCharacteristic f) (ψ v₀))
    (h0 : diskCharacteristic f (ψ v₀) = 0)
    (hκ : fderiv ℝ (diskCharacteristic f) (ψ v₀) = κ • ContinuousLinearMap.id ℝ Plane) :
    fderiv ℝ (diskCharacteristic (f ∘ ψ)) v₀ =
      (κ * detP (fderiv ℝ ψ v₀)) • ContinuousLinearMap.id ℝ Plane := by
  have hev : diskCharacteristic (f ∘ ψ) =ᶠ[𝓝 v₀]
      fun v => adjL (fderiv ℝ ψ v) (diskCharacteristic f (ψ v)) := by
    filter_upwards [hU] with v hv
    rw [adjL_apply, diskChar_comp (hf v hv) (hψ v hv)]
  rw [hev.fderiv_eq]
  have hDψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) v₀) v₀ :=
    ((hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hψv : HasFDerivAt ψ (fderiv ℝ ψ v₀) v₀ := (hψ v₀ (mem_of_mem_nhds hU)).hasFDerivAt
  have hYψ : HasFDerivAt (fun v => diskCharacteristic f (ψ v))
      ((fderiv ℝ (diskCharacteristic f) (ψ v₀)).comp (fderiv ℝ ψ v₀)) v₀ :=
    hY.hasFDerivAt.comp v₀ hψv
  have hA : HasFDerivAt (fun v => adjL (fderiv ℝ ψ v)) (adjL.comp (fderiv ℝ (fderiv ℝ ψ) v₀)) v₀ :=
    adjL.hasFDerivAt.comp v₀ hDψ
  have h := hA.clm_apply hYψ
  rw [h.fderiv]
  ext w i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, h0, map_zero, hκ, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, add_zero, adjL_apply]
  rw [show adjv (fderiv ℝ ψ v₀) (κ • (fderiv ℝ ψ v₀) w) = κ • adjv (fderiv ℝ ψ v₀) ((fderiv ℝ ψ v₀) w)
    by rw [← adjL_apply, map_smul]; rfl, adjv_map]
  simp [smul_smul]
  ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma LuAdj_lam (p y v : Phase) :
    phaseRadialContact (LuAdj p y) (LuAdj p v) = nrm p * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, nrm, phaseDot, LuAdj]; simp; ring
lemma LuAdj_dot (p y v : Phase) : phaseDot (LuAdj p y) (LuAdj p v) = nrm p * phaseDot y v := by
  simp only [phaseDot, nrm, LuAdj]; simp; ring
lemma LuAdj_p {p : Phase} (hp : nrm p = 1) : LuAdj p p = p0pt := by
  have := LuAdj_LuFun hp p0pt
  rwa [LuFun_p0] at this
lemma diskChar_LuA {p : Phase} (hp : nrm p = 1) {f : Plane → Phase} {u : Plane}
    (hf : DifferentiableAt ℝ f u) :
    diskCharacteristic (fun v => LuA p (f v)) u = diskCharacteristic f u := by
  have hd : fderiv ℝ (fun v => LuA p (f v)) u = (LuA p).comp (fderiv ℝ f u) :=
    ((LuA p).hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  ext i; fin_cases i <;>
    simp only [diskCharacteristic, hd, ContinuousLinearMap.comp_apply] <;>
    simp only [LuA_apply, LuAdj_lam, hp, one_mul]
lemma πL_apply (y : Phase) : πL y = ![y 0, y 2] := rfl
variable {D : Plane → Phase} {r : ℝ}
lemma ECentre.p_nrm (h : ECentre D r) : nrm (D 0) = 1 :=
  (mem_sphere_iff _).1 (h.sphere 0 (Metric.mem_ball_self h.rpos))
lemma ECentre.tangent (h : ECentre D r) (w : Plane) :
    phaseRadialContact (D 0) (fderiv ℝ D 0 w) = 0 ∧ phaseDot (D 0) (fderiv ℝ D 0 w) = 0 := by
  have hz := h.zero
  have h0 : phaseRadialContact (D 0) (fderiv ℝ D 0 e1) = 0 := by
    have := congrFun hz 0; simpa [diskCharacteristic] using this
  have h1 : phaseRadialContact (D 0) (fderiv ℝ D 0 e0) = 0 := by
    have := congrFun hz 1; simpa [diskCharacteristic] using this
  constructor
  · rw [map_plane (fderiv ℝ D 0) w, ← lamL_apply, map_add, map_smul, map_smul]
    simp [lamL_apply, h0, h1]
  · -- `nrm ∘ D = 1` near `0`
    have hd : DifferentiableAt ℝ D 0 :=
      (h.smooth 0 (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have h1' := nrm_hasDerivAt_comp (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp))
    have hconst : (fun s : ℝ => nrm ((D ∘ fun s => s • w) s)) =ᶠ[𝓝 0] fun _ => 1 := by
      have : ∀ᶠ s in 𝓝 (0:ℝ), s • w ∈ Metric.ball (0 : Plane) r := by
        have hc : Continuous fun s : ℝ => s • w := continuous_id.smul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 h.rpos)
      filter_upwards [this] with s hs
      exact (mem_sphere_iff _).1 (h.sphere _ hs)
    have := (h1'.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    simp only [Function.comp_apply, zero_smul] at this
    linarith
lemma Dt_zero (h : ECentre D r) : Dt D 0 = p0pt := LuAdj_p h.p_nrm
lemma Dt_d (h : ECentre D r) :
    fderiv ℝ (Dt D) 0 = (LuA (D 0)).comp (fderiv ℝ D 0) := by
  have hd : DifferentiableAt ℝ D 0 :=
    (h.smooth 0 (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
  exact ((LuA (D 0)).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
lemma πDt_injective (h : ECentre D r) : Function.Injective (πL.comp (fderiv ℝ (Dt D) 0)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [Dt_d h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hw
  set v := LuA (D 0) (fderiv ℝ D 0 w)
  have hv0 : v 0 = 0 := by have := congrFun hw 0; simpa [πL_apply] using this
  have hv2 : v 2 = 0 := by have := congrFun hw 1; simpa [πL_apply] using this
  obtain ⟨hl, hd⟩ := h.tangent w
  have hp := h.p_nrm
  have hv3 : v 3 = 0 := by
    have := LuAdj_lam (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hl, mul_zero, LuAdj_p hp] at this
    simp [phaseRadialContact, phaseSymplecticForm, p0pt] at this
    simpa [v, LuA_apply] using this
  have hv1 : v 1 = 0 := by
    have := LuAdj_dot (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hd, mul_zero, LuAdj_p hp] at this
    simpa [phaseDot, p0pt, v, LuA_apply] using this
  have hv : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  have hw' : fderiv ℝ D 0 w = 0 := by
    have := LuFun_LuAdj hp (fderiv ℝ D 0 w)
    rw [show LuAdj (D 0) (fderiv ℝ D 0 w) = v from rfl, hv] at this
    rw [← this]; ext i; fin_cases i <;> simp [LuFun]
  exact h.imm (by rw [hw', map_zero])
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "sT" => Real.smoothTransition
variable {D : Plane → Phase} {r : ℝ}
lemma Dt_contDiffAt (h : ECentre D r) {u : Plane} (hu : u ∈ Metric.ball (0 : Plane) r) :
    ContDiffAt ℝ ∞ (Dt D) u :=
  (LuA (D 0)).contDiff.contDiffAt.comp u (h.smooth u hu)
lemma Fp_contDiffAt (h : ECentre D r) {u : Plane} (hu : u ∈ Metric.ball (0 : Plane) r) :
    ContDiffAt ℝ ∞ (Fp D) u :=
  πL.contDiff.contDiffAt.comp u (Dt_contDiffAt h hu)
def cutP (s : ℝ) (u : Plane) : ℝ := 1 - sT (4 * planeNormSq u / s - 1)
lemma cutP_contDiff (s : ℝ) : ContDiff ℝ ∞ (cutP s) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul planeNormSq_contDiff).div_const s).sub contDiff_const))
lemma cutP_one {s : ℝ} (hs : 0 < s) {u : Plane} (hu : planeNormSq u ≤ s / 4) : cutP s u = 1 := by
  simp only [cutP]
  rw [Real.smoothTransition.zero_of_nonpos]; · ring
  rw [sub_nonpos, div_le_one hs]; linarith
lemma norm_sq_le_planeNormSq (u : Plane) : ‖u‖ ^ 2 ≤ planeNormSq u := by
  have h : ‖u‖ ≤ Real.sqrt (planeNormSq u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [planeNormSq] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  calc ‖u‖ ^ 2 ≤ Real.sqrt (planeNormSq u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = planeNormSq u := Real.sq_sqrt (planeNormSq_nonneg u)
lemma cutP_supp {s : ℝ} (hs : 0 < s) {u : Plane} (hu : cutP s u ≠ 0) : planeNormSq u < s / 2 := by
  by_contra hc
  push Not at hc
  apply hu
  simp only [cutP]
  rw [Real.smoothTransition.one_of_one_le]; · ring
  rw [le_sub_iff_add_le, le_div_iff₀ hs]; linarith
def Fc (D : Plane → Phase) (r : ℝ) (u : Plane) : Plane := cutP (r ^ 2) u • Fp D u
lemma Fc_contDiff (h : ECentre D r) : ContDiff ℝ ∞ (Fc D r) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  by_cases hu : u ∈ Metric.ball (0 : Plane) r
  · exact (cutP_contDiff _).contDiffAt.smul (Fp_contDiffAt h hu)
  · have hc : planeNormSq u ≥ r ^ 2 := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hu
      have := norm_sq_le_planeNormSq u
      nlinarith [h.rpos]
    have hopen : IsOpen {v : Plane | r ^ 2 / 2 < planeNormSq v} :=
      isOpen_lt continuous_const planeNormSq_contDiff.continuous
    have hev : Fc D r =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (show r ^ 2 / 2 < planeNormSq u by linarith)] with v hv
      have : cutP (r ^ 2) v = 0 := by
        by_contra hne; have := cutP_supp hs hne; linarith [show r ^ 2 / 2 < planeNormSq v from hv]
      simp [Fc, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev
lemma Fc_eq_near (h : ECentre D r) : Fc D r =ᶠ[𝓝 0] Fp D := by
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  have hopen : IsOpen {v : Plane | planeNormSq v < r ^ 2 / 4} :=
    isOpen_lt planeNormSq_contDiff.continuous continuous_const
  filter_upwards [hopen.mem_nhds (show planeNormSq (0 : Plane) < r ^ 2 / 4 by
    simp [planeNormSq]; positivity)] with v hv
  simp [Fc, cutP_one hs (le_of_lt hv)]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {D : Plane → Phase} {r : ℝ}
lemma Fp_fderiv (h : ECentre D r) : fderiv ℝ (Fp D) 0 = πL.comp (fderiv ℝ (Dt D) 0) := by
  have hd : DifferentiableAt ℝ (Dt D) 0 :=
    (Dt_contDiffAt h (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
  exact (πL.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
theorem GChart.exists' (h : ECentre D r) : Nonempty (GChart D r) := by
  have hFc := Fc_contDiff h
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  obtain ⟨U₀, hU₀, hCU₀, -, hU₀img, σ, hσ, hσs⟩ :=
    Embed.embedding_near_compact hFc isCompact_singleton (injOn_singleton _ _)
      (fun c hc => by
        rw [mem_singleton_iff] at hc; subst hc
        rw [(Fc_eq_near h).fderiv_eq, Fp_fderiv h]
        exact ⟨(LinearEquiv.ofInjectiveEndo _ (πDt_injective h)).toContinuousLinearEquiv,
          by ext v; rfl⟩)
  have hU₀i : InjOn (Fc D r) U₀ := by
    obtain ⟨-, -, -, hi, -⟩ := Embed.embedding_near_compact hFc isCompact_singleton
      (injOn_singleton _ _) (fun c hc => by
        rw [mem_singleton_iff] at hc; subst hc
        rw [(Fc_eq_near h).fderiv_eq, Fp_fderiv h]
        exact ⟨(LinearEquiv.ofInjectiveEndo _ (πDt_injective h)).toContinuousLinearEquiv,
          by ext v; rfl⟩)
    intro a ha b hb hab
    rw [← hσ a ha, ← hσ b hb, hab]
  set Sm := {v : Plane | planeNormSq v < r ^ 2 / 4}
  have hSm : IsOpen Sm := isOpen_lt planeNormSq_contDiff.continuous continuous_const
  set U := (U₀ ∩ Sm) ∩ Metric.ball 0 1
  have hUo : IsOpen U := (hU₀.inter hSm).inter Metric.isOpen_ball
  have hUsub : U ⊆ U₀ := fun q hq => hq.1.1
  have hFcFp : ∀ u ∈ U, Fc D r u = Fp D u := fun u hu => by
    simp [Fc, cutP_one hs (le_of_lt hu.1.2)]
  have h0U : (0 : Plane) ∈ U :=
    ⟨⟨hCU₀ rfl, by show planeNormSq (0 : Plane) < r ^ 2 / 4; simp [planeNormSq]; positivity⟩,
      Metric.mem_ball_self one_pos⟩
  have hsubr : U ⊆ Metric.ball 0 r := fun u hu => by
    have h1 := norm_sq_le_planeNormSq u
    have h2 : planeNormSq u < r ^ 2 / 4 := hu.1.2
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg u, h.rpos]
  refine ⟨⟨U, σ, hUo, h0U, fun u hu => hu.2, hsubr, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    rw [← hFcFp a ha, ← hFcFp b hb] at hab
    exact hU₀i (hUsub ha) (hUsub hb) hab
  · have : Fp D '' U = Fc D r '' U := image_congr fun q hq => (hFcFp q hq).symm
    rw [this, isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : Fc D r '' U₀ ∈ 𝓝 (Fc D r q) := hU₀img.mem_nhds ⟨q, hUsub hq, rfl⟩
    have hgc : ContinuousAt σ (Fc D r q) := (hσs _ ⟨q, hUsub hq, rfl⟩).continuousAt
    have h2 : σ ⁻¹' U ∈ 𝓝 (Fc D r q) :=
      hgc.preimage_mem_nhds (by rw [hσ q (hUsub hq)]; exact hUo.mem_nhds hq)
    filter_upwards [h1, h2] with y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := hy1
    rw [mem_preimage, hσ x hx] at hy2
    exact ⟨x, hy2, rfl⟩
  · intro u hu; rw [← hFcFp u hu]; exact hσ u (hUsub hu)
  · rintro _ ⟨q, hq, rfl⟩; rw [← hFcFp q hq]; exact hσs _ ⟨q, hUsub hq, rfl⟩
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)
def GChart.V (C : GChart D r) : Set Plane := Fp D '' C.U
def grf (C : GChart D r) (a : Plane) : Phase := Dt D (C.σ a)
def Gf (C : GChart D r) (a : Plane) : ℝ := grf C a 3
def Y1f (C : GChart D r) (a : Plane) : ℝ := grf C a 1
include h in
lemma Fp_zero : Fp D 0 = 0 := by
  ext i; fin_cases i <;> simp [Fp, Dt_zero h, πL_apply, p0pt]
include h in
lemma GChart.V_zero : (0 : Plane) ∈ C.V := ⟨0, C.zero, Fp_zero h⟩
include h in
lemma GChart.σ_zero : C.σ 0 = 0 := by
  have := C.left 0 C.zero; rwa [Fp_zero h] at this
lemma GChart.σ_mem {a : Plane} (ha : a ∈ C.V) : C.σ a ∈ C.U := by
  obtain ⟨u, hu, rfl⟩ := ha; rw [C.left u hu]; exact hu
lemma GChart.F_σ {a : Plane} (ha : a ∈ C.V) : Fp D (C.σ a) = a := by
  obtain ⟨u, hu, rfl⟩ := ha; rw [C.left u hu]
include h in
lemma grf_zero : grf C 0 = p0pt := by rw [grf, C.σ_zero h, Dt_zero h]
lemma grf_eq {a : Plane} (ha : a ∈ C.V) : grf C a = ![a 0, Y1f C a, a 1, Gf C a] := by
  have hπ := C.F_σ ha
  have h0 : grf C a 0 = a 0 := by
    have := congrFun hπ 0; simp only [Fp, πL_apply] at this; exact this
  have h2 : grf C a 2 = a 1 := by
    have := congrFun hπ 1; simp only [Fp, πL_apply] at this; exact this
  ext i; fin_cases i <;> simp [h0, h2, Y1f, Gf]
include h in
lemma grf_contDiffAt {a : Plane} (ha : a ∈ C.V) : ContDiffAt ℝ ∞ (grf C) a :=
  (Dt_contDiffAt h (C.subr (C.σ_mem ha))).comp a (C.smooth a ha)
include h in
lemma Gf_contDiffAt {a : Plane} (ha : a ∈ C.V) : ContDiffAt ℝ ∞ (Gf C) a :=
  (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.comp a (grf_contDiffAt h C ha)
include h in
lemma Y1f_contDiffAt {a : Plane} (ha : a ∈ C.V) : ContDiffAt ℝ ∞ (Y1f C) a :=
  (contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffAt.comp a (grf_contDiffAt h C ha)
lemma fderiv_comp_apply_pi {f : Plane → Phase} {a : Plane} (hf : DifferentiableAt ℝ f a)
    (i : Fin 4) (w : Plane) : fderiv ℝ f a w i = fderiv ℝ (fun a => f a i) a w := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp a
    hf.hasFDerivAt).fderiv
  rw [show (fun a => f a i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) ∘ f
    from rfl, this]
  rfl
include h in
lemma fderiv_grf_apply {a : Plane} (ha : a ∈ C.V) (w : Plane) :
    fderiv ℝ (grf C) a w = ![w 0, fderiv ℝ (Y1f C) a w, w 1, fderiv ℝ (Gf C) a w] := by
  have hd := (grf_contDiffAt h C ha).differentiableAt (by simp)
  have hV : C.V ∈ 𝓝 a := C.openImg.mem_nhds ha
  have e0' : (fun a => grf C a 0) =ᶠ[𝓝 a] fun a : Plane => a 0 := by
    filter_upwards [hV] with b hb; rw [grf_eq C hb]; rfl
  have e2' : (fun a => grf C a 2) =ᶠ[𝓝 a] fun a : Plane => a 1 := by
    filter_upwards [hV] with b hb; rw [grf_eq C hb]; rfl
  ext i; fin_cases i
  · show fderiv ℝ (grf C) a w 0 = w 0
    rw [fderiv_comp_apply_pi hd, e0'.fderiv_eq]
    rw [show (fun a : Plane => a 0) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
      from rfl, ContinuousLinearMap.fderiv]; rfl
  · show fderiv ℝ (grf C) a w 1 = fderiv ℝ (Y1f C) a w
    rw [fderiv_comp_apply_pi hd]; rfl
  · show fderiv ℝ (grf C) a w 2 = w 1
    rw [fderiv_comp_apply_pi hd, e2'.fderiv_eq]
    rw [show (fun a : Plane => a 1) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
      from rfl, ContinuousLinearMap.fderiv]; rfl
  · show fderiv ℝ (grf C) a w 3 = fderiv ℝ (Gf C) a w
    rw [fderiv_comp_apply_pi hd]; rfl
include h in
lemma diskChar_grf {a : Plane} (ha : a ∈ C.V) :
    diskCharacteristic (grf C) a =
      ![-(a 0 + Y1f C a * fderiv ℝ (Gf C) a e1 - Gf C a * fderiv ℝ (Y1f C) a e1) / 2,
        (-a 1 + Y1f C a * fderiv ℝ (Gf C) a e0 - Gf C a * fderiv ℝ (Y1f C) a e0) / 2] := by
  ext i; fin_cases i
  · show phaseRadialContact (grf C a) (fderiv ℝ (grf C) a e1) = _
    rw [fderiv_grf_apply h C ha, grf_eq C ha]
    simp [phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]
  · show -phaseRadialContact (grf C a) (fderiv ℝ (grf C) a e0) = _
    rw [fderiv_grf_apply h C ha, grf_eq C ha]
    simp [phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]; ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)
include h in
lemma Dt_tangent (w : Plane) : fderiv ℝ (Dt D) 0 w 1 = 0 ∧ fderiv ℝ (Dt D) 0 w 3 = 0 := by
  rw [Dt_d h, ContinuousLinearMap.comp_apply]
  set v := LuA (D 0) (fderiv ℝ D 0 w)
  obtain ⟨hl, hd⟩ := h.tangent w
  have hp := h.p_nrm
  constructor
  · have := LuAdj_dot (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hd, mul_zero, LuAdj_p hp] at this
    simpa [phaseDot, p0pt, v, LuA_apply] using this
  · have := LuAdj_lam (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hl, mul_zero, LuAdj_p hp] at this
    simp [phaseRadialContact, phaseSymplecticForm, p0pt] at this
    simpa [v, LuA_apply] using this
include h in
lemma grf_fderiv_zero : fderiv ℝ (grf C) 0 = (fderiv ℝ (Dt D) 0).comp (fderiv ℝ C.σ 0) := by
  have hσ := (C.smooth 0 (C.V_zero h)).differentiableAt (by simp)
  have hDt : DifferentiableAt ℝ (Dt D) (C.σ 0) := by
    rw [C.σ_zero h]; exact (Dt_contDiffAt h (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
  rw [show grf C = Dt D ∘ C.σ from rfl, fderiv_comp 0 hDt hσ, C.σ_zero h]
include h in
lemma Gf_zero : Gf C 0 = 0 := by simp [Gf, grf_zero h C, p0pt]
include h in
lemma Y1f_zero : Y1f C 0 = 1 := by simp [Y1f, grf_zero h C, p0pt]
include h in
lemma Gf_fderiv_zero : fderiv ℝ (Gf C) 0 = 0 := by
  have hd := (grf_contDiffAt h C (C.V_zero h)).differentiableAt (by simp)
  ext w
  rw [show Gf C = fun a => grf C a 3 from rfl, ← fderiv_comp_apply_pi hd, grf_fderiv_zero h C,
    ContinuousLinearMap.comp_apply]
  exact (Dt_tangent h _).2
include h in
lemma Y1f_fderiv_zero : fderiv ℝ (Y1f C) 0 = 0 := by
  have hd := (grf_contDiffAt h C (C.V_zero h)).differentiableAt (by simp)
  ext w
  rw [show Y1f C = fun a => grf C a 1 from rfl, ← fderiv_comp_apply_pi hd, grf_fderiv_zero h C,
    ContinuousLinearMap.comp_apply]
  exact (Dt_tangent h _).1
lemma fderiv_plane_apply {f : Plane → Plane} {a : Plane} (hf : DifferentiableAt ℝ f a)
    (i : Fin 2) (w : Plane) : fderiv ℝ f a w i = fderiv ℝ (fun a => f a i) a w := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp a
    hf.hasFDerivAt).fderiv
  rw [show (fun a => f a i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) ∘ f
    from rfl, this]
  rfl
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r) {κ : ℝ}
include h in
lemma charGrf_lin (hκ : fderiv ℝ (diskCharacteristic D) 0 = κ • ContinuousLinearMap.id ℝ Plane) :
    fderiv ℝ (diskCharacteristic (grf C)) 0 =
      (κ * detP (fderiv ℝ C.σ 0)) • ContinuousLinearMap.id ℝ Plane := by
  have hV0 := C.V_zero h
  have hball : Metric.ball (0 : Plane) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 h.rpos
  have hev : diskCharacteristic (Dt D) =ᶠ[𝓝 0] diskCharacteristic D := by
    filter_upwards [hball] with u hu
    exact diskChar_LuA h.p_nrm ((h.smooth u hu).differentiableAt (by simp))
  have hσ0 := C.σ_zero h
  refine diskChar_comp_lin (f := Dt D) (ψ := C.σ) (U := C.V) (C.openImg.mem_nhds hV0)
    (fun v hv => (Dt_contDiffAt h (C.subr (C.σ_mem hv))).differentiableAt (by simp))
    ((C.smooth 0 hV0).of_le (SmoothFlow.natle' 2))
    (fun v hv => (C.smooth v hv).differentiableAt (by simp)) ?_ ?_ ?_
  · rw [hσ0]
    exact (diskChar_contDiffAt (Dt_contDiffAt h (Metric.mem_ball_self h.rpos))).differentiableAt
      (by simp)
  · rw [hσ0, hev.eq_of_nhds]; exact h.zero
  · rw [hσ0, hev.fderiv_eq]; exact hκ
def Hs0 (C : GChart D r) : Plane →L[ℝ] Plane →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (Gf C)) 0
include h in
lemma charGrf_comp0 (w : Plane) :
    fderiv ℝ (fun a => diskCharacteristic (grf C) a 0) 0 w = -(w 0 + Hs0 C w e1) / 2 := by
  have hV := C.openImg.mem_nhds (C.V_zero h)
  have hev : (fun a => diskCharacteristic (grf C) a 0) =ᶠ[𝓝 0]
      fun a => -(1/2 : ℝ) * (a 0 + Y1f C a * fderiv ℝ (Gf C) a e1 - Gf C a * fderiv ℝ (Y1f C) a e1) := by
    filter_upwards [hV] with a ha
    rw [diskChar_grf h C ha]; simp; ring
  rw [hev.fderiv_eq]
  have hG := Gf_contDiffAt h C (C.V_zero h)
  have hY := Y1f_contDiffAt h C (C.V_zero h)
  have hGd : HasFDerivAt (Gf C) (fderiv ℝ (Gf C) 0) 0 := (hG.differentiableAt (by simp)).hasFDerivAt
  have hYd : HasFDerivAt (Y1f C) (fderiv ℝ (Y1f C) 0) 0 :=
    (hY.differentiableAt (by simp)).hasFDerivAt
  have hGb : HasFDerivAt (fun a => fderiv ℝ (Gf C) a e1)
      ((fderiv ℝ (Gf C) 0).comp 0 + (Hs0 C).flip e1) 0 :=
    ((hG.fderiv_right infty_add_one).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const e1 0)
  have hYb : HasFDerivAt (fun a => fderiv ℝ (Y1f C) a e1)
      ((fderiv ℝ (Y1f C) 0).comp 0 + (fderiv ℝ (fderiv ℝ (Y1f C)) 0).flip e1) 0 :=
    ((hY.fderiv_right infty_add_one).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const e1 0)
  have hp : HasFDerivAt (fun a : Plane => a 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hall := (((hp.add (hYd.mul hGb)).sub (hGd.mul hYb)).const_mul (-(1/2 : ℝ)))
  rw [(show HasFDerivAt (fun a : Plane => -(1/2 : ℝ) * (a 0 + Y1f C a * fderiv ℝ (Gf C) a e1 -
    Gf C a * fderiv ℝ (Y1f C) a e1)) _ 0 from hall).fderiv]
  simp [Gf_zero h C, Y1f_zero h C, Gf_fderiv_zero h C, Y1f_fderiv_zero h C, Hs0]
  ring
include h in
lemma charGrf_comp1 (w : Plane) :
    fderiv ℝ (fun a => diskCharacteristic (grf C) a 1) 0 w = (-w 1 + Hs0 C w e0) / 2 := by
  have hV := C.openImg.mem_nhds (C.V_zero h)
  have hev : (fun a => diskCharacteristic (grf C) a 1) =ᶠ[𝓝 0]
      fun a => (1/2 : ℝ) * (-a 1 + Y1f C a * fderiv ℝ (Gf C) a e0 - Gf C a * fderiv ℝ (Y1f C) a e0) := by
    filter_upwards [hV] with a ha
    rw [diskChar_grf h C ha]; simp; ring
  rw [hev.fderiv_eq]
  have hG := Gf_contDiffAt h C (C.V_zero h)
  have hY := Y1f_contDiffAt h C (C.V_zero h)
  have hGd : HasFDerivAt (Gf C) (fderiv ℝ (Gf C) 0) 0 := (hG.differentiableAt (by simp)).hasFDerivAt
  have hYd : HasFDerivAt (Y1f C) (fderiv ℝ (Y1f C) 0) 0 :=
    (hY.differentiableAt (by simp)).hasFDerivAt
  have hGb : HasFDerivAt (fun a => fderiv ℝ (Gf C) a e0)
      ((fderiv ℝ (Gf C) 0).comp 0 + (Hs0 C).flip e0) 0 :=
    ((hG.fderiv_right infty_add_one).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const e0 0)
  have hYb : HasFDerivAt (fun a => fderiv ℝ (Y1f C) a e0)
      ((fderiv ℝ (Y1f C) 0).comp 0 + (fderiv ℝ (fderiv ℝ (Y1f C)) 0).flip e0) 0 :=
    ((hY.fderiv_right infty_add_one).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const e0 0)
  have hp : HasFDerivAt (fun a : Plane => a 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hall := (((hp.neg.add (hYd.mul hGb)).sub (hGd.mul hYb)).const_mul (1/2 : ℝ))
  rw [(show HasFDerivAt (fun a : Plane => (1/2 : ℝ) * (-a 1 + Y1f C a * fderiv ℝ (Gf C) a e0 -
    Gf C a * fderiv ℝ (Y1f C) a e0)) _ 0 from hall).fderiv]
  simp [Gf_zero h C, Y1f_zero h C, Gf_fderiv_zero h C, Y1f_fderiv_zero h C, Hs0]
  ring
include h in
theorem hessian_zero (hκ : fderiv ℝ (diskCharacteristic D) 0 = κ • ContinuousLinearMap.id ℝ Plane) :
    Hs0 C = 0 ∧ κ * detP (fderiv ℝ C.σ 0) = -1/2 := by
  set c := κ * detP (fderiv ℝ C.σ 0)
  have hlin := charGrf_lin h C hκ
  have hd : DifferentiableAt ℝ (diskCharacteristic (grf C)) 0 :=
    (diskChar_contDiffAt (grf_contDiffAt h C (C.V_zero h))).differentiableAt (by simp)
  have k0 : ∀ w, -(w 0 + Hs0 C w e1) / 2 = c * w 0 := fun w => by
    rw [← charGrf_comp0 h C, ← fderiv_plane_apply hd, hlin]; simp [c]
  have k1 : ∀ w, (-w 1 + Hs0 C w e0) / 2 = c * w 1 := fun w => by
    rw [← charGrf_comp1 h C, ← fderiv_plane_apply hd, hlin]; simp [c]
  have hsym : Hs0 C e0 e1 = Hs0 C e1 e0 :=
    ((Gf_contDiffAt h C (C.V_zero h)).isSymmSndFDerivAt (by simpa using SmoothFlow.natle' 2)).eq e0 e1
  have a1 := k0 e0; have a2 := k1 e0; have a3 := k0 e1; have a4 := k1 e1
  simp [planeCoordinateVector] at a1 a2 a3 a4
  have h01 : Hs0 C e0 e1 = 0 := by linarith
  have h00 : Hs0 C e0 e0 = 0 := by linarith
  have h11 : Hs0 C e1 e1 = 0 := by linarith
  have h10 : Hs0 C e1 e0 = 0 := by linarith
  refine ⟨?_, by linarith⟩
  ext w v
  rw [map_plane (Hs0 C) w]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [map_plane (Hs0 C e0) v, map_plane (Hs0 C e1) v]
  simp [h00, h01, h10, h11]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
def graphS (Y G : Plane → ℝ) (a : Plane) : Phase := ![a 0, Y a, a 1, G a]
lemma graphS_fderiv {Y G : Plane → ℝ} {a : Plane} (hY : DifferentiableAt ℝ Y a)
    (hG : DifferentiableAt ℝ G a) (w : Plane) :
    fderiv ℝ (graphS Y G) a w = ![w 0, fderiv ℝ Y a w, w 1, fderiv ℝ G a w] := by
  have hp0 : HasFDerivAt (fun a : Plane => a 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun a : Plane => a 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hd : DifferentiableAt ℝ (graphS Y G) a := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · exact hp0.differentiableAt
    · exact hY
    · exact hp1.differentiableAt
    · exact hG
  ext i; fin_cases i
  · show fderiv ℝ (graphS Y G) a w 0 = w 0
    rw [fderiv_comp_apply_pi hd]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) hp0.fderiv
  · show fderiv ℝ (graphS Y G) a w 1 = fderiv ℝ Y a w
    rw [fderiv_comp_apply_pi hd]; rfl
  · show fderiv ℝ (graphS Y G) a w 2 = w 1
    rw [fderiv_comp_apply_pi hd]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) hp1.fderiv
  · show fderiv ℝ (graphS Y G) a w 3 = fderiv ℝ G a w
    rw [fderiv_comp_apply_pi hd]; rfl
lemma diskChar_graph {Y G : Plane → ℝ} {a : Plane} (hY : DifferentiableAt ℝ Y a)
    (hG : DifferentiableAt ℝ G a) :
    diskCharacteristic (graphS Y G) a =
      ![-(a 0 + Y a * fderiv ℝ G a e1 - G a * fderiv ℝ Y a e1) / 2,
        (-a 1 + Y a * fderiv ℝ G a e0 - G a * fderiv ℝ Y a e0) / 2] := by
  ext i; fin_cases i
  · show phaseRadialContact (graphS Y G a) (fderiv ℝ (graphS Y G) a e1) = _
    rw [graphS_fderiv hY hG]
    simp [graphS, phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]
  · show -phaseRadialContact (graphS Y G a) (fderiv ℝ (graphS Y G) a e0) = _
    rw [graphS_fderiv hY hG]
    simp [graphS, phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]; ring
lemma graph_radial {Y G : Plane → ℝ} {a : Plane} (hY : DifferentiableAt ℝ Y a)
    (hG : DifferentiableAt ℝ G a) :
    a 0 * diskCharacteristic (graphS Y G) a 0 + a 1 * diskCharacteristic (graphS Y G) a 1 =
      (-planeNormSq a - Y a * (a 0 * fderiv ℝ G a e1 - a 1 * fderiv ℝ G a e0) +
        G a * (a 0 * fderiv ℝ Y a e1 - a 1 * fderiv ℝ Y a e0)) / 2 := by
  rw [diskChar_graph hY hG]
  simp [planeNormSq]; ring
theorem taylor3 {G : Plane → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ a ∈ closedBall (0 : Plane) ρ, ContDiffAt ℝ ∞ G a)
    (h0 : G 0 = 0) (h1 : fderiv ℝ G 0 = 0) (h2 : fderiv ℝ (fderiv ℝ G) 0 = 0) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ closedBall (0 : Plane) ρ',
      ‖fderiv ℝ G a‖ ≤ M * ‖a‖ ^ 2 ∧ |G a| ≤ M * ‖a‖ ^ 3 := by
  set f1 := fderiv ℝ G
  set f2 := fderiv ℝ f1
  have hG1 : ∀ a ∈ closedBall (0 : Plane) ρ, ContDiffAt ℝ ∞ f1 a := fun a ha =>
    (hG a ha).fderiv_right infty_add_one
  have hG2 : ∀ a ∈ closedBall (0 : Plane) ρ, ContDiffAt ℝ ∞ f2 a := fun a ha =>
    (hG1 a ha).fderiv_right infty_add_one
  have h0b : (0 : Plane) ∈ closedBall (0 : Plane) ρ := mem_closedBall_self hρ.le
  have hbig := ((hG2 0 h0b).differentiableAt (by simp)).hasFDerivAt.isBigO_sub
  obtain ⟨c, hc⟩ := hbig.bound
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff.1 hc
  set ρ' := min (ρ₁ / 2) ρ
  have hρ' : 0 < ρ' := lt_min (by positivity) hρ
  set M := max c 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨ρ', hρ', min_le_right _ _, M, hM, fun a ha => ?_⟩
  have hsub : closedBall (0 : Plane) ‖a‖ ⊆ closedBall 0 ρ' :=
    closedBall_subset_closedBall (by simpa using ha)
  have hsubρ : closedBall (0 : Plane) ρ' ⊆ closedBall 0 ρ :=
    closedBall_subset_closedBall (min_le_right _ _)
  have ha0 : a ∈ closedBall (0 : Plane) ‖a‖ := by simp
  have h00 : (0 : Plane) ∈ closedBall (0 : Plane) ‖a‖ := by simp
  have b2 : ∀ x ∈ closedBall (0 : Plane) ‖a‖, ‖f2 x‖ ≤ M * ‖a‖ := by
    intro x hx
    have hx' : dist x 0 < ρ₁ := by
      have := hsub hx; simp only [mem_closedBall] at this
      have : ρ' ≤ ρ₁ / 2 := min_le_left _ _
      linarith [half_lt_self hρ₁]
    have hh := hb hx'
    have e : f2 x - f2 0 = f2 x := by rw [h2]; exact sub_zero (f2 x)
    rw [e, sub_zero] at hh
    calc ‖f2 x‖ ≤ c * ‖x‖ := hh
      _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ M * ‖a‖ := mul_le_mul_of_nonneg_left (by simpa using hx) hM
  have b1 : ∀ x ∈ closedBall (0 : Plane) ‖a‖, ‖f1 x‖ ≤ M * ‖a‖ * ‖a‖ := by
    intro x hx
    have := (convex_closedBall (0 : Plane) ‖a‖).norm_image_sub_le_of_norm_fderiv_le
      (f := f1) (C := M * ‖a‖)
      (fun y hy => (hG1 y (hsubρ (hsub hy))).differentiableAt (by simp)) b2 h00 hx
    simp only [h1, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa using hx) (by positivity))
  have b0 := (convex_closedBall (0 : Plane) ‖a‖).norm_image_sub_le_of_norm_fderiv_le
      (f := G) (C := M * ‖a‖ * ‖a‖)
      (fun y hy => (hG y (hsubρ (hsub hy))).differentiableAt (by simp)) b1 h00 ha0
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at b0
  refine ⟨?_, ?_⟩
  · have := b1 a ha0; nlinarith
  · nlinarith [norm_nonneg a]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
local notation "sT" => Real.smoothTransition
def dθ (f : Plane → ℝ) (a : Plane) : ℝ := fderiv ℝ f a (circleTangent a)
lemma planeNormSq_hasFDerivAt (a : Plane) :
    HasFDerivAt planeNormSq (fderiv ℝ planeNormSq a) a :=
  (planeNormSq_contDiff.differentiable (by simp) a).hasFDerivAt
lemma dθ_planeNormSq (a : Plane) : dθ planeNormSq a = 0 := by
  have hp0 : HasFDerivAt (fun a : Plane => a 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun a : Plane => a 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h : HasFDerivAt (fun a : Plane => a 0 ^ 2 + a 1 ^ 2) _ a := (hp0.pow 2).add (hp1.pow 2)
  rw [show planeNormSq = fun a : Plane => a 0 ^ 2 + a 1 ^ 2 from rfl, dθ, h.fderiv]
  simp [circleTangent]; ring
lemma dθ_radial {ψ : ℝ → ℝ} {a : Plane} (hψ : DifferentiableAt ℝ ψ (planeNormSq a)) :
    dθ (fun a => ψ (planeNormSq a)) a = 0 := by
  have h := hψ.hasFDerivAt.comp a (planeNormSq_hasFDerivAt a)
  rw [dθ, show (fun a => ψ (planeNormSq a)) = ψ ∘ planeNormSq from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply]
  have := dθ_planeNormSq a
  rw [dθ] at this
  rw [this, map_zero]
def stepε (ε : ℝ) (a : Plane) : ℝ := sT (planeNormSq a / ε ^ 2 - 1)
lemma stepε_contDiff (ε : ℝ) : ContDiff ℝ ∞ (stepε ε) :=
  Real.smoothTransition.contDiff.comp ((planeNormSq_contDiff.div_const _).sub contDiff_const)
lemma stepε_zero {ε : ℝ} (hε : 0 < ε) {a : Plane} (ha : planeNormSq a ≤ ε ^ 2) : stepε ε a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one (by positivity)]; exact ha)
lemma stepε_one {ε : ℝ} (hε : 0 < ε) {a : Plane} (ha : 2 * ε ^ 2 ≤ planeNormSq a) :
    stepε ε a = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith)
lemma dθ_stepε (ε : ℝ) (a : Plane) : dθ (stepε ε) a = 0 :=
  dθ_radial (ψ := fun s => sT (s / ε ^ 2 - 1))
    (((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.div_const _).sub contDiff_const)).differentiable one_ne_zero _)
def Gε (ε : ℝ) (G : Plane → ℝ) (a : Plane) : ℝ := stepε ε a * G a
def Yε (ε : ℝ) (G : Plane → ℝ) (a : Plane) : ℝ := Real.sqrt (1 - planeNormSq a - Gε ε G a ^ 2)
lemma dθ_Gε {ε : ℝ} {G : Plane → ℝ} {a : Plane} (hG : DifferentiableAt ℝ G a) :
    dθ (Gε ε G) a = stepε ε a * dθ G a := by
  have hs : HasFDerivAt (stepε ε) (fderiv ℝ (stepε ε) a) a :=
    ((stepε_contDiff ε).differentiable (by simp) a).hasFDerivAt
  have h : HasFDerivAt (fun a => stepε ε a * G a) _ a := hs.mul hG.hasFDerivAt
  rw [dθ, show Gε ε G = fun a => stepε ε a * G a from rfl, h.fderiv]
  have := dθ_stepε ε a
  rw [dθ] at this
  simp [this, dθ]
lemma Gε_differentiableAt {ε : ℝ} {G : Plane → ℝ} {a : Plane} (hG : DifferentiableAt ℝ G a) :
    DifferentiableAt ℝ (Gε ε G) a :=
  ((stepε_contDiff ε).differentiable (by simp) a).mul hG
lemma dθ_Yε {ε : ℝ} {G : Plane → ℝ} {a : Plane} (hG : DifferentiableAt ℝ G a)
    (hpos : 0 < 1 - planeNormSq a - Gε ε G a ^ 2) :
    dθ (Yε ε G) a = -(Gε ε G a * dθ (Gε ε G) a) / Yε ε G a := by
  have hGe := (Gε_differentiableAt (ε := ε) hG).hasFDerivAt
  have harg : HasFDerivAt (fun a => 1 - planeNormSq a - Gε ε G a ^ 2) _ a :=
    ((hasFDerivAt_const (1 : ℝ) a).sub (planeNormSq_hasFDerivAt a)).sub (hGe.pow 2)
  have h := harg.sqrt hpos.ne'
  rw [dθ, show Yε ε G = fun a => Real.sqrt (1 - planeNormSq a - Gε ε G a ^ 2) from rfl, h.fderiv]
  have h0 := dθ_planeNormSq a
  rw [dθ] at h0
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, h0, smul_eq_mul, dθ]
  have hY : Real.sqrt (1 - planeNormSq a - Gε ε G a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  ring
theorem radial_Gε {ε : ℝ} {G : Plane → ℝ} {a : Plane} (hG : DifferentiableAt ℝ G a)
    (hpos : 0 < 1 - planeNormSq a - Gε ε G a ^ 2) :
    a 0 * diskCharacteristic (graphS (Yε ε G) (Gε ε G)) a 0 +
        a 1 * diskCharacteristic (graphS (Yε ε G) (Gε ε G)) a 1 =
      (-planeNormSq a - stepε ε a * dθ G a * ((1 - planeNormSq a) / Yε ε G a)) / 2 := by
  have hGe := Gε_differentiableAt (ε := ε) hG
  have hYd : DifferentiableAt ℝ (Yε ε G) a := by
    have harg : DifferentiableAt ℝ (fun a => 1 - planeNormSq a - Gε ε G a ^ 2) a :=
      ((differentiableAt_const _).sub ((planeNormSq_contDiff.differentiable (by simp)) a)).sub
        (hGe.pow 2)
    exact harg.sqrt hpos.ne'
  rw [graph_radial hYd hGe]
  have hE1 : a 0 * fderiv ℝ (Gε ε G) a e1 - a 1 * fderiv ℝ (Gε ε G) a e0 = dθ (Gε ε G) a := by
    rw [dθ, map_plane (fderiv ℝ (Gε ε G) a) (circleTangent a)]
    simp [circleTangent]; ring
  have hE2 : a 0 * fderiv ℝ (Yε ε G) a e1 - a 1 * fderiv ℝ (Yε ε G) a e0 = dθ (Yε ε G) a := by
    rw [dθ, map_plane (fderiv ℝ (Yε ε G) a) (circleTangent a)]
    simp [circleTangent]; ring
  rw [hE1, hE2, dθ_Yε hG hpos, dθ_Gε hG]
  have hY : 0 < Yε ε G a := Real.sqrt_pos.2 hpos
  have hYsq : Yε ε G a ^ 2 = 1 - planeNormSq a - Gε ε G a ^ 2 := Real.sq_sqrt hpos.le
  rw [show 1 - planeNormSq a = Yε ε G a ^ 2 + Gε ε G a ^ 2 by linarith]
  have hYne := hY.ne'
  field_simp
  ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "sT" => Real.smoothTransition
lemma norm_circleTangent (a : Plane) : ‖circleTangent a‖ = ‖a‖ := by
  have h1 : ‖circleTangent a‖ ≤ ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
    fin_cases i
    · simpa [circleTangent] using norm_le_pi_norm a 1
    · simpa [circleTangent] using norm_le_pi_norm a 0
  have h2 : ‖a‖ ≤ ‖circleTangent a‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · have := norm_le_pi_norm (circleTangent a) 1; simpa [circleTangent] using this
    · have := norm_le_pi_norm (circleTangent a) 0; simpa [circleTangent] using this
  exact le_antisymm h1 h2
lemma planeNormSq_le (a : Plane) : planeNormSq a ≤ 2 * ‖a‖ ^ 2 := by
  have h0 : |a 0| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 0
  have h1 : |a 1| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 1
  have := abs_nonneg (a 0); have := abs_nonneg (a 1)
  simp only [planeNormSq]
  nlinarith [sq_abs (a 0), sq_abs (a 1)]
lemma stepε_mem (ε : ℝ) (a : Plane) : 0 ≤ stepε ε a ∧ stepε ε a ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem transversal_Gε {G : Plane → ℝ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hd : ∀ a ∈ closedBall (0 : Plane) ρ, DifferentiableAt ℝ G a)
    (hb : ∀ a ∈ closedBall (0 : Plane) ρ, ‖fderiv ℝ G a‖ ≤ M * ‖a‖ ^ 2 ∧ |G a| ≤ M * ‖a‖ ^ 3) :
    ∃ ρs : ℝ, 0 < ρs ∧ ρs ≤ ρ ∧ ∀ ε : ℝ, ∀ a : Plane, 0 < ‖a‖ → ‖a‖ ≤ ρs →
      0 < 1 - planeNormSq a - Gε ε G a ^ 2 ∧
      a 0 * diskCharacteristic (graphS (Yε ε G) (Gε ε G)) a 0 +
        a 1 * diskCharacteristic (graphS (Yε ε G) (Gε ε G)) a 1 < 0 := by
  set ρs := min ρ (min (1 / 4) (1 / (4 * M + 4)))
  have hρs : 0 < ρs := lt_min hρ (lt_min (by norm_num) (by positivity))
  refine ⟨ρs, hρs, min_le_left _ _, fun ε a ha0 ha => ?_⟩
  have haρ : a ∈ closedBall (0 : Plane) ρ := by simpa using ha.trans (min_le_left _ _)
  have ha4 : ‖a‖ ≤ 1 / 4 := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haM : ‖a‖ ≤ 1 / (4 * M + 4) := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
  have haM' : ‖a‖ * (4 * M + 4) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at haM
  obtain ⟨hDG, hG⟩ := hb a haρ
  obtain ⟨hs0, hs1⟩ := stepε_mem ε a
  have hp := planeNormSq_le a
  have hp0 : ‖a‖ ^ 2 ≤ planeNormSq a := norm_sq_le_planeNormSq a
  have hGe : |Gε ε G a| ≤ M * ‖a‖ ^ 3 := by
    rw [Gε, abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg (G a)]
  have hGe2 : Gε ε G a ^ 2 ≤ 1 / 16 := by
    have h3 : M * ‖a‖ ^ 3 ≤ 1 / 4 := by nlinarith [norm_nonneg a]
    have := sq_abs (Gε ε G a)
    nlinarith [abs_nonneg (Gε ε G a)]
  have hpos : 0 < 1 - planeNormSq a - Gε ε G a ^ 2 := by nlinarith
  refine ⟨hpos, ?_⟩
  rw [radial_Gε (hd a haρ) hpos]
  have hθ : |dθ G a| ≤ M * ‖a‖ ^ 3 := by
    have := (fderiv ℝ G a).le_opNorm (circleTangent a)
    rw [norm_circleTangent, Real.norm_eq_abs] at this
    calc |dθ G a| ≤ ‖fderiv ℝ G a‖ * ‖a‖ := this
      _ ≤ M * ‖a‖ ^ 2 * ‖a‖ := mul_le_mul_of_nonneg_right hDG (norm_nonneg a)
      _ = M * ‖a‖ ^ 3 := by ring
  have hY : 1 / 2 ≤ Yε ε G a := by
    rw [Yε, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hYp : 0 < Yε ε G a := by linarith
  have hq : 0 ≤ (1 - planeNormSq a) / Yε ε G a ∧ (1 - planeNormSq a) / Yε ε G a ≤ 2 := by
    constructor
    · apply div_nonneg _ hYp.le; nlinarith
    · rw [div_le_iff₀ hYp]; nlinarith [planeNormSq_nonneg a]
  have hterm : |stepε ε a * dθ G a * ((1 - planeNormSq a) / Yε ε G a)| ≤ 2 * M * ‖a‖ ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hq.1]
    have h1 : stepε ε a * |dθ G a| ≤ M * ‖a‖ ^ 3 := by nlinarith [abs_nonneg (dθ G a)]
    nlinarith [abs_nonneg (dθ G a), hq.2]
  have hlt : 2 * M * ‖a‖ ^ 3 < ‖a‖ ^ 2 := by
    have hn : 0 < ‖a‖ := ha0
    nlinarith [sq_pos_of_pos hn]
  have := neg_abs_le (stepε ε a * dθ G a * ((1 - planeNormSq a) / Yε ε G a))
  linarith
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
lemma ball_half_sub {u : Plane} (hu : u ∈ ball (0 : Plane) (1/2)) : planeNormSq u < 1 / 2 := by
  have h := planeNormSq_le u
  rw [mem_ball, dist_zero_right] at hu
  nlinarith [norm_nonneg u]
lemma PositiveEllipticRationalDisk.ecentre {K : Set Phase} (DK : PositiveEllipticRationalDisk K) :
    ECentre DK.disk (1/2) where
  rpos := by norm_num
  smooth u hu := DK.smooth u (show planeNormSq u ≤ 1 by linarith [ball_half_sub hu])
  sphere u hu := DK.sphere u (show planeNormSq u ≤ 1 by linarith [ball_half_sub hu])
  imm := DK.immersion 0 (show planeNormSq (0 : Plane) ≤ 1 by simp [planeNormSq])
  zero := (DK.characteristic_zero 0 (show planeNormSq (0 : Plane) < 1 by simp [planeNormSq])).2 rfl
lemma nrm_graphS (Y G : Plane → ℝ) (a : Plane) :
    nrm (graphS Y G a) = planeNormSq a + Y a ^ 2 + G a ^ 2 := by
  simp [nrm, phaseDot, graphS, planeNormSq]; ring
lemma graphS_sphere {G : Plane → ℝ} {ε : ℝ} {a : Plane} (hpos : 0 < 1 - planeNormSq a - Gε ε G a ^ 2) :
    graphS (Yε ε G) (Gε ε G) a ∈ unitThreeSphere := by
  rw [mem_sphere_iff, nrm_graphS, Yε, Real.sq_sqrt hpos.le]; ring
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)
include h in
lemma grf_sphere {a : Plane} (ha : a ∈ C.V) : grf C a ∈ unitThreeSphere := by
  have := C.σ_mem ha
  rw [grf, Dt, mem_sphere_iff, LuA_apply]
  have h1 := LuAdj_dot (D 0) (D (C.σ a)) (D (C.σ a))
  rw [h.p_nrm, one_mul] at h1
  show phaseDot _ _ = 1
  rw [h1]
  exact (mem_sphere_iff _).1 (h.sphere _ (C.subr this))
include h in
lemma Y1f_eq {a : Plane} (ha : a ∈ C.V) (hY : 0 < Y1f C a) :
    Y1f C a = Real.sqrt (1 - planeNormSq a - Gf C a ^ 2) := by
  have hs := (mem_sphere_iff _).1 (grf_sphere h C ha)
  rw [grf_eq C ha, show (![a 0, Y1f C a, a 1, Gf C a] : Phase) = graphS (Y1f C) (Gf C) a from rfl,
    nrm_graphS] at hs
  rw [show 1 - planeNormSq a - Gf C a ^ 2 = Y1f C a ^ 2 by linarith, Real.sqrt_sq hY.le]
include h in
lemma graphS_eq_grf {ε : ℝ} (hε : 0 < ε) {a : Plane} (ha : a ∈ C.V) (hY : 0 < Y1f C a)
    (hfar : 2 * ε ^ 2 ≤ planeNormSq a) :
    graphS (Yε ε (Gf C)) (Gε ε (Gf C)) a = grf C a := by
  have hs : stepε ε a = 1 := stepε_one hε hfar
  have hG : Gε ε (Gf C) a = Gf C a := by simp [Gε, hs]
  rw [grf_eq C ha]
  ext i; fin_cases i <;> simp [graphS, hG, Yε, Y1f_eq h C ha hY]
lemma graphS_eq_model {G : Plane → ℝ} {ε : ℝ} (hε : 0 < ε) {a : Plane}
    (hnear : planeNormSq a ≤ ε ^ 2) : graphS (Yε ε G) (Gε ε G) a = model a := by
  have hs : stepε ε a = 0 := stepε_zero hε hnear
  ext i; fin_cases i <;> simp [graphS, model, Gε, Yε, hs]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
lemma closedUnitDisk_isCompact : IsCompact closedUnitDisk := by
  have hc : IsClosed closedUnitDisk :=
    isClosed_le planeNormSq_contDiff.continuous continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
  have h1 : planeNormSq u ≤ 1 := hu
  have h2 := norm_sq_le_planeNormSq u
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg u]
variable {K : Set Phase} (DK : PositiveEllipticRationalDisk K)
lemma disk_continuousOn : ContinuousOn DK.disk closedUnitDisk := fun u hu =>
  (DK.smooth u hu).continuousAt.continuousWithinAt
lemma zero_mem_closedUnitDisk : (0 : Plane) ∈ closedUnitDisk := by
  show planeNormSq (0 : Plane) ≤ 1; simp [planeNormSq]
lemma zero_not_circle : (0 : Plane) ∉ unitCircle := by
  show ¬ planeNormSq (0 : Plane) = 1; simp [planeNormSq]
lemma nrm_continuous : Continuous nrm := nrm_contDiff.continuous
lemma sep_center {U : Set Phase} {Ud : Set Plane} (hUd : IsOpen Ud) (h0 : (0 : Plane) ∈ Ud) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closedUnitDisk, v ∉ Ud → m ≤ nrm (DK.disk v - DK.disk 0) := by
  have hs : IsCompact (closedUnitDisk ∩ Udᶜ) := closedUnitDisk_isCompact.inter_right hUd.isClosed_compl
  have hf : ContinuousOn (fun v => nrm (DK.disk v - DK.disk 0)) (closedUnitDisk ∩ Udᶜ) :=
    nrm_continuous.comp_continuousOn
      (((disk_continuousOn DK).sub continuousOn_const).mono inter_subset_left)
  obtain ⟨m, hm, hmb⟩ := hs.exists_forall_le' hf (a := 0) (fun v hv => by
    rcases (nrm_nonneg (DK.disk v - DK.disk 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := nrm_eq_zero h.symm
      have hv0 : v = 0 := DK.injective hv.1 zero_mem_closedUnitDisk (sub_eq_zero.1 this)
      exact hv.2 (hv0 ▸ h0))
  exact ⟨m, hm, fun v hv hvU => hmb v ⟨hv, hvU⟩⟩
lemma sep_antipode : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closedUnitDisk, m ≤ nrm (DK.disk v + DK.disk 0) := by
  have hf : ContinuousOn (fun v => nrm (DK.disk v + DK.disk 0)) closedUnitDisk :=
    nrm_continuous.comp_continuousOn ((disk_continuousOn DK).add continuousOn_const)
  obtain ⟨m, hm, hmb⟩ := closedUnitDisk_isCompact.exists_forall_le' hf (a := 0) (fun v hv => by
    rcases (nrm_nonneg (DK.disk v + DK.disk 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := nrm_eq_zero h.symm
      have heq : DK.disk v = -DK.disk 0 := eq_neg_of_add_eq_zero_left this
      exact zero_not_circle ((DK.antipodal_fibers v hv 0 zero_mem_closedUnitDisk).1 heq).2.1)
  exact ⟨m, hm, hmb⟩
lemma graphS_near {G : Plane → ℝ} {ε : ℝ} {a : Plane}
    (hpos : 0 < 1 - planeNormSq a - Gε ε G a ^ 2) :
    nrm (graphS (Yε ε G) (Gε ε G) a - p0pt) ≤ 2 * planeNormSq a + 2 * Gε ε G a ^ 2 := by
  have hY0 : 0 ≤ Yε ε G a := Real.sqrt_nonneg _
  have hY1 : Yε ε G a ≤ 1 := by
    rw [Yε, Real.sqrt_le_one]; nlinarith [planeNormSq_nonneg a, sq_nonneg (Gε ε G a)]
  have hYsq : Yε ε G a ^ 2 = 1 - planeNormSq a - Gε ε G a ^ 2 := Real.sq_sqrt hpos.le
  have : nrm (graphS (Yε ε G) (Gε ε G) a - p0pt) =
      planeNormSq a + (Yε ε G a - 1) ^ 2 + Gε ε G a ^ 2 := by
    simp [nrm, phaseDot, graphS, p0pt, planeNormSq]; ring
  rw [this]
  nlinarith [planeNormSq_nonneg a, sq_nonneg (Gε ε G a)]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {K : Set Phase} (DK : PositiveEllipticRationalDisk K)
structure ModData where
  C : GChart DK.disk (1/2)
  ρs : ℝ
  ε : ℝ
  ρpos : 0 < ρs
  εpos : 0 < ε
  ballV : closedBall (0 : Plane) ρs ⊆ C.V
  Ypos : ∀ a ∈ closedBall (0 : Plane) ρs, 0 < Y1f C a
  εsmall : 2 * ε ^ 2 < ρs ^ 2
  trans : ∀ e : ℝ, ∀ a : Plane, 0 < ‖a‖ → ‖a‖ ≤ ρs →
    0 < 1 - planeNormSq a - Gε e (Gf C) a ^ 2 ∧
    a 0 * diskCharacteristic (graphS (Yε e (Gf C)) (Gε e (Gf C))) a 0 +
      a 1 * diskCharacteristic (graphS (Yε e (Gf C)) (Gε e (Gf C))) a 1 < 0
  near : ∀ a : Plane, planeNormSq a ≤ 2 * ε ^ 2 →
    2 * planeNormSq a + 2 * Gf C a ^ 2 <
      min (min (Classical.choose (sep_center DK (U := ∅) C.isOpen C.zero))
        (Classical.choose (sep_antipode DK))) (1 / 16)
  κ : ℝ
  κpos : 0 < κ
  hκ : fderiv ℝ (diskCharacteristic DK.disk) 0 = κ • ContinuousLinearMap.id ℝ Plane
lemma elliptic_clm : ∃ κ : ℝ, 0 < κ ∧
    fderiv ℝ (diskCharacteristic DK.disk) 0 = κ • ContinuousLinearMap.id ℝ Plane := by
  obtain ⟨κ, hκ, hv⟩ := DK.elliptic
  exact ⟨κ, hκ, ContinuousLinearMap.ext fun v => by simp [hv v]⟩
theorem ModData.exists' : Nonempty (ModData DK) := by
  have h := SphereFlow.PositiveEllipticRationalDisk.ecentre DK
  obtain ⟨C⟩ := GChart.exists' h
  obtain ⟨κ, hκpos, hκ⟩ := elliptic_clm DK
  obtain ⟨hH, -⟩ := hessian_zero h C hκ
  have hV0 := C.V_zero h
  have hYc : ContinuousAt (Y1f C) 0 := (Y1f_contDiffAt h C hV0).continuousAt
  have hYev : ∀ᶠ a in 𝓝 (0 : Plane), 0 < Y1f C a :=
    hYc.eventually (lt_mem_nhds (by rw [Y1f_zero h C]; norm_num))
  have hVn : C.V ∈ 𝓝 (0 : Plane) := C.openImg.mem_nhds hV0
  obtain ⟨ρ0, hρ0, hρ0s⟩ := Metric.mem_nhds_iff.1 (inter_mem hVn hYev)
  set ρ1 := ρ0 / 2
  have hρ1 : 0 < ρ1 := by positivity
  have hcb : closedBall (0 : Plane) ρ1 ⊆ ball 0 ρ0 := closedBall_subset_ball (by simp only [ρ1]; linarith)
  have hG : ∀ a ∈ closedBall (0 : Plane) ρ1, ContDiffAt ℝ ∞ (Gf C) a := fun a ha =>
    Gf_contDiffAt h C (hρ0s (hcb ha)).1
  obtain ⟨ρ', hρ', hρ'1, M, hM, hb⟩ := taylor3 hρ1 hG (Gf_zero h C) (Gf_fderiv_zero h C) hH
  obtain ⟨ρs, hρs, hρs', htrans⟩ := transversal_Gε hρ' hM
    (fun a ha => (hG a (closedBall_subset_closedBall hρ'1 ha)).differentiableAt (by simp)) hb
  have hsub : closedBall (0 : Plane) ρs ⊆ ball 0 ρ0 :=
    (closedBall_subset_closedBall (hρs'.trans hρ'1)).trans hcb
  set c := min (min (Classical.choose (sep_center DK (U := ∅) C.isOpen C.zero))
    (Classical.choose (sep_antipode DK))) (1 / 16)
  have hc : 0 < c := lt_min (lt_min (Classical.choose_spec (sep_center DK (U := ∅) C.isOpen C.zero)).1
    (Classical.choose_spec (sep_antipode DK)).1) (by norm_num)
  have hcont : ContinuousAt (fun a : Plane => 2 * planeNormSq a + 2 * Gf C a ^ 2) 0 :=
    ((continuous_const.mul planeNormSq_contDiff.continuous).continuousAt).add
      (continuousAt_const.mul ((Gf_contDiffAt h C hV0).continuousAt.pow 2))
  have hev : ∀ᶠ a in 𝓝 (0 : Plane), 2 * planeNormSq a + 2 * Gf C a ^ 2 < c :=
    hcont.eventually (gt_mem_nhds (by simp [planeNormSq, Gf_zero h C, hc]))
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1 hev
  set ε := min (ρs / 2) (η / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨⟨C, ρs, ε, hρs, hε, fun a ha => (hρ0s (hsub ha)).1, fun a ha => (hρ0s (hsub ha)).2,
    ?_, fun e a h1 h2 => htrans e a h1 h2, fun a ha => ?_, κ, hκpos, hκ⟩⟩
  · have : ε ≤ ρs / 2 := min_le_left _ _
    nlinarith
  · apply hηs
    rw [mem_ball, dist_zero_right]
    have h1 := norm_sq_le_planeNormSq a
    have h2 : ε ≤ η / 2 := min_le_right _ _
    nlinarith [norm_nonneg a]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
def gε (a : Plane) : Phase := graphS (Yε md.ε (Gf md.C)) (Gε md.ε (Gf md.C)) a
def R : Set Plane := md.C.U ∩ Fp DK.disk ⁻¹' ball 0 md.ρs
def D' (u : Plane) : Phase :=
  open Classical in if u ∈ md.R then Lu (DK.disk 0) (md.gε (Fp DK.disk u)) else DK.disk u
def Mod : Set Plane := md.C.σ '' {a : Plane | planeNormSq a ≤ 2 * md.ε ^ 2}
lemma hE (_md : ModData DK) : ECentre DK.disk (1/2) := SphereFlow.PositiveEllipticRationalDisk.ecentre DK
lemma small_sub {a : Plane} (ha : planeNormSq a ≤ 2 * md.ε ^ 2) : a ∈ ball (0 : Plane) md.ρs := by
  rw [mem_ball, dist_zero_right]
  have h1 := norm_sq_le_planeNormSq a
  have h2 := md.εsmall
  nlinarith [norm_nonneg a, md.ρpos]
lemma small_V {a : Plane} (ha : planeNormSq a ≤ 2 * md.ε ^ 2) : a ∈ md.C.V :=
  md.ballV (ball_subset_closedBall (md.small_sub ha))
lemma Fp_continuousOn : ContinuousOn (Fp DK.disk) md.C.U := fun u hu =>
  (Fp_contDiffAt md.hE (md.C.subr hu)).continuousAt.continuousWithinAt
lemma R_open : IsOpen md.R :=
  md.Fp_continuousOn.isOpen_inter_preimage md.C.isOpen isOpen_ball
lemma Mod_compact : IsCompact md.Mod := by
  have hS : IsCompact {a : Plane | planeNormSq a ≤ 2 * md.ε ^ 2} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le planeNormSq_contDiff.continuous continuous_const) ?_
    exact (Metric.isBounded_closedBall (x := (0 : Plane)) (r := md.ρs)).subset
      fun a ha => ball_subset_closedBall (md.small_sub ha)
  exact hS.image_of_continuousOn fun a ha =>
    (md.C.smooth a (md.small_V ha)).continuousAt.continuousWithinAt
lemma Mod_sub_R {u : Plane} (hu : u ∈ md.Mod) : u ∈ md.R ∧ planeNormSq (Fp DK.disk u) ≤ 2 * md.ε ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := hu
  have hV := md.small_V ha
  rw [md.C.F_σ hV]
  exact ⟨⟨md.C.σ_mem hV, by rw [mem_preimage, md.C.F_σ hV]; exact md.small_sub ha⟩, ha⟩
lemma mem_Mod_of {u : Plane} (hu : u ∈ md.C.U) (ha : planeNormSq (Fp DK.disk u) ≤ 2 * md.ε ^ 2) :
    u ∈ md.Mod := ⟨Fp DK.disk u, ha, md.C.left u hu⟩
lemma zero_mem_Mod : (0 : Plane) ∈ md.Mod :=
  md.mem_Mod_of md.C.zero (by rw [Fp_zero md.hE]; simp [planeNormSq]; positivity)
lemma Fp_mem_V {u : Plane} (hu : u ∈ md.R) : Fp DK.disk u ∈ md.C.V := ⟨u, hu.1, rfl⟩
lemma hpos {u : Plane} (hu : u ∈ md.R) :
    0 < 1 - planeNormSq (Fp DK.disk u) - Gε md.ε (Gf md.C) (Fp DK.disk u) ^ 2 := by
  set a := Fp DK.disk u
  by_cases h0 : ‖a‖ = 0
  · have : a = 0 := norm_eq_zero.1 h0
    simp [this, planeNormSq, Gε, Gf_zero md.hE]
  · have hb : ‖a‖ ≤ md.ρs := by
      have := hu.2; rw [mem_preimage, mem_ball, dist_zero_right] at this; exact this.le
    exact (md.trans md.ε a (lt_of_le_of_ne (norm_nonneg a) (Ne.symm h0)) hb).1
lemma D'_eq_far {u : Plane} (hu : u ∈ md.R) (hfar : 2 * md.ε ^ 2 ≤ planeNormSq (Fp DK.disk u)) :
    Lu (DK.disk 0) (md.gε (Fp DK.disk u)) = DK.disk u := by
  have hV := md.Fp_mem_V hu
  have hY : 0 < Y1f md.C (Fp DK.disk u) := md.Ypos _ (ball_subset_closedBall hu.2)
  rw [gε, graphS_eq_grf md.hE md.C md.εpos hV hY hfar, grf, md.C.left u hu.1, Dt, Lu_apply,
    LuA_apply, LuFun_LuAdj md.hE.p_nrm]
lemma D'_eq_off {u : Plane} (hu : u ∉ md.Mod) : md.D' u = DK.disk u := by
  unfold D'
  split_ifs with hR
  · apply md.D'_eq_far hR
    by_contra hlt; push Not at hlt
    exact hu (md.mem_Mod_of hR.1 hlt.le)
  · rfl
lemma D'_eqOn_R {u : Plane} (hu : u ∈ md.R) :
    md.D' =ᶠ[𝓝 u] fun v => Lu (DK.disk 0) (md.gε (Fp DK.disk v)) := by
  filter_upwards [md.R_open.mem_nhds hu] with v hv
  simp [D', hv]
lemma D'_eqOn_off {u : Plane} (hu : u ∉ md.Mod) : md.D' =ᶠ[𝓝 u] DK.disk := by
  filter_upwards [md.Mod_compact.isClosed.isOpen_compl.mem_nhds hu] with v hv
  exact md.D'_eq_off hv
lemma gε_contDiffAt {u : Plane} (hu : u ∈ md.R) : ContDiffAt ℝ ∞ md.gε (Fp DK.disk u) := by
  set a := Fp DK.disk u
  have hV := md.Fp_mem_V hu
  have hG := Gf_contDiffAt md.hE md.C hV
  have hGe : ContDiffAt ℝ ∞ (Gε md.ε (Gf md.C)) a := (stepε_contDiff md.ε).contDiffAt.mul hG
  have hY : ContDiffAt ℝ ∞ (Yε md.ε (Gf md.C)) a :=
    ((contDiffAt_const.sub planeNormSq_contDiff.contDiffAt).sub (hGe.pow 2)).sqrt (md.hpos hu).ne'
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
  · exact hY
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
  · exact hGe
lemma D'_contDiffAt {u : Plane} (hu : u ∈ closedUnitDisk) : ContDiffAt ℝ ∞ md.D' u := by
  by_cases hM : u ∈ md.Mod
  · have hR := (md.Mod_sub_R hM).1
    refine ContDiffAt.congr_of_eventuallyEq ?_ (md.D'_eqOn_R hR)
    exact (Lu (DK.disk 0)).contDiff.contDiffAt.comp u
      ((md.gε_contDiffAt hR).comp u (Fp_contDiffAt md.hE (md.C.subr hR.1)))
  · exact (DK.smooth u hu).congr_of_eventuallyEq (md.D'_eqOn_off hM)
lemma D'_sphere (u : Plane) (hu : u ∈ closedUnitDisk) : md.D' u ∈ unitThreeSphere := by
  unfold D'
  split_ifs with hR
  · have hs := graphS_sphere (md.hpos hR)
    rw [mem_sphere_iff] at hs ⊢
    rw [Lu_apply, LuFun_nrm, md.hE.p_nrm, one_mul]
    exact hs
  · exact DK.sphere u hu
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
def m1 : ℝ := Classical.choose (sep_center DK (U := ∅) md.C.isOpen md.C.zero)
def m2 (_md : ModData DK) : ℝ := Classical.choose (sep_antipode DK)
lemma m1_spec : 0 < md.m1 ∧ ∀ v ∈ closedUnitDisk, v ∉ md.C.U →
    md.m1 ≤ nrm (DK.disk v - DK.disk 0) :=
  Classical.choose_spec (sep_center DK (U := ∅) md.C.isOpen md.C.zero)
lemma m2_spec (_md : ModData DK) : 0 < _md.m2 ∧ ∀ v ∈ closedUnitDisk, _md.m2 ≤ nrm (DK.disk v + DK.disk 0) :=
  Classical.choose_spec (sep_antipode DK)
lemma nrm_Lu_sub (p x y : Phase) (hp : nrm p = 1) : nrm (Lu p x - Lu p y) = nrm (x - y) := by
  rw [← map_sub, Lu_apply, LuFun_nrm, hp, one_mul]
lemma near_p {u : Plane} (hu : u ∈ md.Mod) :
    nrm (md.D' u - DK.disk 0) < min (min md.m1 md.m2) (1 / 16) := by
  obtain ⟨hR, ha⟩ := md.Mod_sub_R hu
  have hD : md.D' u = Lu (DK.disk 0) (md.gε (Fp DK.disk u)) := by simp [D', hR]
  have hp := md.hE.p_nrm
  have e : md.D' u - DK.disk 0 =
      Lu (DK.disk 0) (md.gε (Fp DK.disk u)) - Lu (DK.disk 0) p0pt := by
    rw [hD, Lu_apply (DK.disk 0) p0pt, LuFun_p0]
  rw [e, nrm_Lu_sub _ _ _ hp]
  set a := Fp DK.disk u
  have h1 := graphS_near (md.hpos hR)
  have h2 : Gε md.ε (Gf md.C) a ^ 2 ≤ Gf md.C a ^ 2 := by
    rw [Gε, mul_pow]
    have hm := stepε_mem md.ε a
    have hs2 : stepε md.ε a ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (Gf md.C a))
    linarith
  have h3 := md.near a ha
  exact lt_of_le_of_lt (h1.trans (by linarith)) h3
lemma not_Mod_of_circle {u : Plane} (hu : u ∈ unitCircle) : u ∉ md.Mod := by
  intro hM
  have hU := (md.Mod_sub_R hM).1.1
  have := ball_half_sub (md.C.subr hU)
  have h1 : planeNormSq u = 1 := hu
  linarith
lemma Lu_inj (p : Phase) (hp : nrm p = 1) {x y : Phase} (h : Lu p x = Lu p y) : x = y := by
  have := congrArg (LuAdj p) h
  rwa [Lu_apply, Lu_apply, LuAdj_LuFun hp, LuAdj_LuFun hp] at this
lemma D'_injOn : InjOn md.D' closedUnitDisk := by
  intro u hu v hv huv
  by_cases hMu : u ∈ md.Mod <;> by_cases hMv : v ∈ md.Mod
  · obtain ⟨hRu, -⟩ := md.Mod_sub_R hMu
    obtain ⟨hRv, -⟩ := md.Mod_sub_R hMv
    simp only [D', hRu, hRv, if_true] at huv
    have hg := Lu_inj _ md.hE.p_nrm huv
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp [gε, graphS] at h0 h2
    have hF : Fp DK.disk u = Fp DK.disk v := by ext i; fin_cases i <;> simp [h0, h2]
    exact md.C.inj hRu.1 hRv.1 hF
  · exfalso
    rw [md.D'_eq_off hMv] at huv
    by_cases hvU : v ∈ md.C.U
    · obtain ⟨hRu, -⟩ := md.Mod_sub_R hMu
      have hD : Lu (DK.disk 0) (md.gε (Fp DK.disk u)) = DK.disk v := by
        rw [← huv]; simp [D', hRu]
      have hF : Fp DK.disk v = Fp DK.disk u := by
        have : LuA (DK.disk 0) (DK.disk v) = md.gε (Fp DK.disk u) := by
          rw [← hD, LuA_apply, Lu_apply, LuAdj_LuFun md.hE.p_nrm]
        show πL (LuA (DK.disk 0) (DK.disk v)) = _
        rw [this]; ext i; fin_cases i <;> simp [gε, graphS, πL_apply]
      exact hMv (by rw [← md.C.left v hvU, hF, md.C.left u hRu.1]; exact hMu)
    · have h1 := (md.m1_spec).2 v hv hvU
      have h2 := md.near_p hMu
      rw [huv] at h2
      have : min (min md.m1 md.m2) (1 / 16) ≤ md.m1 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
  · exfalso
    rw [md.D'_eq_off hMu] at huv
    by_cases huU : u ∈ md.C.U
    · obtain ⟨hRv, -⟩ := md.Mod_sub_R hMv
      have hD : Lu (DK.disk 0) (md.gε (Fp DK.disk v)) = DK.disk u := by
        rw [huv]; simp [D', hRv]
      have hF : Fp DK.disk u = Fp DK.disk v := by
        have : LuA (DK.disk 0) (DK.disk u) = md.gε (Fp DK.disk v) := by
          rw [← hD, LuA_apply, Lu_apply, LuAdj_LuFun md.hE.p_nrm]
        show πL (LuA (DK.disk 0) (DK.disk u)) = _
        rw [this]; ext i; fin_cases i <;> simp [gε, graphS, πL_apply]
      exact hMu (by rw [← md.C.left u huU, hF, md.C.left v hRv.1]; exact hMv)
    · have h1 := (md.m1_spec).2 u hu huU
      have h2 := md.near_p hMv
      rw [← huv] at h2
      have : min (min md.m1 md.m2) (1 / 16) ≤ md.m1 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
  · rw [md.D'_eq_off hMu, md.D'_eq_off hMv] at huv
    exact DK.injective hu hv huv
lemma parallelogram (x p : Phase) : nrm (x - p) + nrm (x + p) = 2 * nrm x + 2 * nrm p := by
  simp [nrm, phaseDot]; ring
lemma D'_antipodal (u : Plane) (hu : u ∈ closedUnitDisk) (v : Plane) (hv : v ∈ closedUnitDisk) :
    md.D' u = -md.D' v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u := by
  constructor
  · intro h
    by_cases hMu : u ∈ md.Mod <;> by_cases hMv : v ∈ md.Mod
    · exfalso
      have h1 := md.near_p hMu
      have h2 := md.near_p hMv
      have hp := md.hE.p_nrm
      have hpar := parallelogram (md.D' u) (DK.disk 0)
      have e : nrm (md.D' u + DK.disk 0) = nrm (md.D' v - DK.disk 0) := by
        rw [h]; simp only [nrm, phaseDot, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      have hsm : min (min md.m1 md.m2) (1 / 16) ≤ 1 / 16 := min_le_right _ _
      have hn := nrm_nonneg (md.D' u)
      linarith
    · exfalso
      rw [md.D'_eq_off hMv] at h
      have h1 := (md.m2_spec).2 v hv
      have h2 := md.near_p hMu
      have e : nrm (DK.disk v + DK.disk 0) = nrm (md.D' u - DK.disk 0) := by
        rw [h]; simp only [nrm, phaseDot, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      have : min (min md.m1 md.m2) (1 / 16) ≤ md.m2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · exfalso
      rw [md.D'_eq_off hMu] at h
      have h1 := (md.m2_spec).2 u hu
      have h2 := md.near_p hMv
      have e : nrm (DK.disk u + DK.disk 0) = nrm (md.D' v - DK.disk 0) := by
        rw [h]; simp only [nrm, phaseDot, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      have : min (min md.m1 md.m2) (1 / 16) ≤ md.m2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · rw [md.D'_eq_off hMu, md.D'_eq_off hMv] at h
      exact (DK.antipodal_fibers u hu v hv).1 h
  · rintro ⟨hu', hv', rfl⟩
    rw [md.D'_eq_off (md.not_Mod_of_circle hu'), md.D'_eq_off (md.not_Mod_of_circle hv')]
    exact (DK.antipodal_fibers u hu (-u) hv).2 ⟨hu', hv', rfl⟩
lemma D'_boundary : md.D' '' unitCircle = K :=
  (image_congr fun u hu => md.D'_eq_off (md.not_Mod_of_circle hu)).trans DK.boundary
lemma D'_fderiv_circle {u : Plane} (hu : u ∈ unitCircle) :
    fderiv ℝ md.D' u = fderiv ℝ DK.disk u :=
  (md.D'_eqOn_off (md.not_Mod_of_circle hu)).fderiv_eq
lemma D'_positive (u : Plane) (hu : u ∈ unitCircle) :
    0 < phaseRadialContact (md.D' u) (fderiv ℝ md.D' u (circleTangent u)) := by
  rw [md.D'_fderiv_circle hu, md.D'_eq_off (md.not_Mod_of_circle hu)]
  exact DK.positive_boundary u hu
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma mat_comp (A B : Plane →L[ℝ] Plane) (i j : Fin 2) :
    mat (A.comp B) i j = mat A i 0 * mat B 0 j + mat A i 1 * mat B 1 j := by
  simp only [mat, ContinuousLinearMap.comp_apply]
  rw [map_plane A (B (planeCoordinateVector j))]
  simp; ring
lemma detP_comp (A B : Plane →L[ℝ] Plane) : detP (A.comp B) = detP A * detP B := by
  simp only [detP, mat_comp]; ring
lemma detP_id : detP (ContinuousLinearMap.id ℝ Plane) = 1 := by
  simp [detP, mat, planeCoordinateVector]
lemma map_adjv (M : Plane →L[ℝ] Plane) (x : Plane) : M (adjv M x) = detP M • x := by
  rw [map_plane M (adjv M x)]
  ext i; fin_cases i <;> simp [adjv, detP, mat] <;> ring
lemma adjv_injective {M : Plane →L[ℝ] Plane} (h : detP M ≠ 0) {x : Plane} (hx : adjv M x = 0) :
    x = 0 := by
  have := map_adjv M x
  rw [hx, map_zero] at this
  have h2 : detP M • x = 0 := this.symm
  exact (smul_eq_zero.1 h2).resolve_left h
lemma diskChar_congr {f g : Plane → Phase} {u : Plane} (h : f =ᶠ[𝓝 u] g) :
    diskCharacteristic f u = diskCharacteristic g u := by
  simp [diskCharacteristic, h.eq_of_nhds, h.fderiv_eq]
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
lemma Fp_det {u : Plane} (hu : u ∈ md.C.U) :
    detP (fderiv ℝ md.C.σ (Fp DK.disk u)) * detP (fderiv ℝ (Fp DK.disk) u) = 1 := by
  have hev : (md.C.σ ∘ Fp DK.disk) =ᶠ[𝓝 u] id := by
    filter_upwards [md.C.isOpen.mem_nhds hu] with v hv
    exact md.C.left v hv
  have hσd : DifferentiableAt ℝ md.C.σ (Fp DK.disk u) :=
    (md.C.smooth _ ⟨u, hu, rfl⟩).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (Fp DK.disk) u :=
    (Fp_contDiffAt md.hE (md.C.subr hu)).differentiableAt (by simp)
  have h := fderiv_comp u hσd hFd
  rw [hev.fderiv_eq, fderiv_id] at h
  rw [← detP_comp, ← h, detP_id]
lemma Fp_det_ne {u : Plane} (hu : u ∈ md.C.U) : detP (fderiv ℝ (Fp DK.disk) u) ≠ 0 := by
  intro h0; have := md.Fp_det hu; rw [h0, mul_zero] at this; norm_num at this
lemma Fp_injective_d {u : Plane} (hu : u ∈ md.C.U) : Function.Injective (fderiv ℝ (Fp DK.disk) u) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have := adjv_map (fderiv ℝ (Fp DK.disk) u) w
  rw [hw, show adjv (fderiv ℝ (Fp DK.disk) u) 0 = 0 by ext i; fin_cases i <;> simp [adjv]] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (md.Fp_det_ne hu)
lemma Fp_eq_zero {u : Plane} (hu : u ∈ md.C.U) (h : Fp DK.disk u = 0) : u = 0 := by
  rw [← md.C.left u hu, h]; exact md.C.σ_zero md.hE
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma model_eq_graph : model = graphS (fun a => Real.sqrt (1 - planeNormSq a)) (fun _ => 0) := rfl
lemma model_differentiableAt {a : Plane} (ha : planeNormSq a < 1) :
    DifferentiableAt ℝ (fun a => Real.sqrt (1 - planeNormSq a)) a :=
  ((differentiableAt_const _).sub ((planeNormSq_contDiff.differentiable (by simp)) a)).sqrt
    (by show (1 : ℝ) - planeNormSq a ≠ 0; linarith)
lemma diskChar_model {a : Plane} (ha : planeNormSq a < 1) :
    diskCharacteristic model a = (-(1/2 : ℝ)) • a := by
  rw [model_eq_graph, diskChar_graph (model_differentiableAt ha) (differentiableAt_const _)]
  ext i; fin_cases i <;> simp <;> ring
lemma model_contDiffAt {a : Plane} (ha : planeNormSq a < 1) : ContDiffAt ℝ ∞ model a := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
  · exact (contDiffAt_const.sub planeNormSq_contDiff.contDiffAt).sqrt (by simp; linarith)
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
  · exact contDiffAt_const
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
def Std : Set Plane := md.R ∩ Fp DK.disk ⁻¹' {a | planeNormSq a < md.ε ^ 2}
lemma Std_open : IsOpen md.Std :=
  (md.Fp_continuousOn.mono inter_subset_left).isOpen_inter_preimage md.R_open
    (isOpen_lt planeNormSq_contDiff.continuous continuous_const)
lemma zero_mem_Std : (0 : Plane) ∈ md.Std := by
  have h0 := md.zero_mem_Mod
  refine ⟨(md.Mod_sub_R h0).1, ?_⟩
  show planeNormSq (Fp DK.disk 0) < md.ε ^ 2
  rw [Fp_zero md.hE]; simp [planeNormSq]; exact pow_pos md.εpos 2
lemma D'_std {u : Plane} (hu : u ∈ md.Std) :
    md.D' u = Lu (DK.disk 0) (model (Fp DK.disk u)) := by
  simp only [D', hu.1, if_true]
  rw [gε, graphS_eq_model md.εpos (le_of_lt hu.2)]
lemma ρs_sq_lt : md.ρs ^ 2 < 1 := by
  set a : Plane := ![md.ρs, 0]
  have hn : ‖a‖ = md.ρs := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg md.ρpos.le).2 fun i => ?_
      fin_cases i <;> simp [a, abs_of_pos md.ρpos, md.ρpos.le]
    · have := norm_le_pi_norm a 0
      simpa [a, abs_of_pos md.ρpos] using this
  have h := (md.trans md.ε a (by rw [hn]; exact md.ρpos) hn.le).1
  have hp : planeNormSq a = md.ρs ^ 2 := by simp [planeNormSq, a]
  nlinarith [sq_nonneg (Gε md.ε (Gf md.C) a)]
lemma εlt1 : md.ε ^ 2 < 1 := by
  have := md.ρs_sq_lt; have := md.εsmall; nlinarith [sq_nonneg md.ε]
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
lemma Yε_diff {u : Plane} (hu : u ∈ md.R) :
    DifferentiableAt ℝ (Yε md.ε (Gf md.C)) (Fp DK.disk u) ∧
      DifferentiableAt ℝ (Gε md.ε (Gf md.C)) (Fp DK.disk u) := by
  have hV := md.Fp_mem_V hu
  have hG := (Gf_contDiffAt md.hE md.C hV).differentiableAt (by simp)
  have hGe := Gε_differentiableAt (ε := md.ε) hG
  refine ⟨?_, hGe⟩
  exact (((differentiableAt_const _).sub ((planeNormSq_contDiff.differentiable (by simp)) _)).sub
    (hGe.pow 2)).sqrt (md.hpos hu).ne'
lemma comp_eq {u : Plane} (hu : u ∈ md.R) :
    md.D' =ᶠ[𝓝 u] fun v => Lu (DK.disk 0) ((md.gε ∘ Fp DK.disk) v) := md.D'_eqOn_R hu
lemma D'_immersion (u : Plane) (hu : u ∈ closedUnitDisk) : Function.Injective (fderiv ℝ md.D' u) := by
  by_cases hM : u ∈ md.Mod
  · have hR := (md.Mod_sub_R hM).1
    obtain ⟨hY, hG⟩ := md.Yε_diff hR
    have hgd : DifferentiableAt ℝ md.gε (Fp DK.disk u) :=
      (md.gε_contDiffAt hR).differentiableAt (by simp)
    have hFd : DifferentiableAt ℝ (Fp DK.disk) u :=
      (Fp_contDiffAt md.hE (md.C.subr hR.1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ md.D' u =
        (Lu (DK.disk 0)).comp ((fderiv ℝ md.gε (Fp DK.disk u)).comp (fderiv ℝ (Fp DK.disk) u)) := by
      rw [(md.comp_eq hR).fderiv_eq]
      have hh := (Lu (DK.disk 0)).hasFDerivAt.comp u (hgd.hasFDerivAt.comp u hFd.hasFDerivAt)
      exact (show HasFDerivAt (fun v => Lu (DK.disk 0) ((md.gε ∘ Fp DK.disk) v)) _ u from hh).fderiv
    rw [hcomp]
    intro w w' hw
    simp only [ContinuousLinearMap.comp_apply] at hw
    have h1 := Lu_inj _ md.hE.p_nrm hw
    rw [show md.gε = graphS (Yε md.ε (Gf md.C)) (Gε md.ε (Gf md.C)) from rfl,
      graphS_fderiv hY hG, graphS_fderiv hY hG] at h1
    have h0 := congrFun h1 0
    have h2 := congrFun h1 2
    simp at h0 h2
    have : fderiv ℝ (Fp DK.disk) u w = fderiv ℝ (Fp DK.disk) u w' := by
      ext i; fin_cases i <;> simp [h0, h2]
    exact md.Fp_injective_d hR.1 this
  · rw [(md.D'_eqOn_off hM).fderiv_eq]; exact DK.immersion u hu
lemma char_Mod {u : Plane} (hR : u ∈ md.R) :
    diskCharacteristic md.D' u =
      adjv (fderiv ℝ (Fp DK.disk) u) (diskCharacteristic md.gε (Fp DK.disk u)) := by
  have hgd : DifferentiableAt ℝ md.gε (Fp DK.disk u) :=
    (md.gε_contDiffAt hR).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (Fp DK.disk) u :=
    (Fp_contDiffAt md.hE (md.C.subr hR.1)).differentiableAt (by simp)
  rw [diskChar_congr (md.comp_eq hR), diskChar_Lu md.hE.p_nrm (hgd.comp u hFd),
    diskChar_comp hgd hFd]
lemma D'_char_zero (u : Plane) (hu : u ∈ openUnitDisk) :
    diskCharacteristic md.D' u = 0 ↔ u = 0 := by
  by_cases hM : u ∈ md.Mod
  · have hR := (md.Mod_sub_R hM).1
    rw [md.char_Mod hR]
    constructor
    · intro h0
      have hc := adjv_injective (md.Fp_det_ne hR.1) h0
      by_contra hne
      have hF : Fp DK.disk u ≠ 0 := fun h => hne (md.Fp_eq_zero hR.1 h)
      have hb : ‖Fp DK.disk u‖ ≤ md.ρs := by
        have := hR.2; rw [mem_preimage, mem_ball, dist_zero_right] at this; exact this.le
      have ht := (md.trans md.ε (Fp DK.disk u) (norm_pos_iff.2 hF) hb).2
      rw [show md.gε = graphS (Yε md.ε (Gf md.C)) (Gε md.ε (Gf md.C)) from rfl] at hc
      rw [hc] at ht
      simp at ht
    · rintro rfl
      rw [Fp_zero md.hE]
      have hstd : md.gε =ᶠ[𝓝 0] model := by
        filter_upwards [(isOpen_lt planeNormSq_contDiff.continuous continuous_const).mem_nhds
          (show planeNormSq (0 : Plane) < md.ε ^ 2 by simp [planeNormSq]; exact pow_pos md.εpos 2)]
          with a ha
        exact graphS_eq_model md.εpos (le_of_lt ha)
      rw [diskChar_congr hstd, diskChar_model (by simp [planeNormSq])]
      ext i; fin_cases i <;> simp [adjv]
  · rw [diskChar_congr (md.D'_eqOn_off hM)]
    have h0 : u ≠ 0 := fun h => hM (h ▸ md.zero_mem_Mod)
    rw [DK.characteristic_zero u hu]
lemma D'_elliptic : fderiv ℝ (diskCharacteristic md.D') 0 = md.κ • ContinuousLinearMap.id ℝ Plane := by
  have hS := md.zero_mem_Std
  have hev : diskCharacteristic md.D' =ᶠ[𝓝 0] diskCharacteristic (model ∘ Fp DK.disk) := by
    filter_upwards [md.Std_open.mem_nhds hS] with v hv
    have hstd : md.D' =ᶠ[𝓝 v] fun w => Lu (DK.disk 0) ((model ∘ Fp DK.disk) w) := by
      filter_upwards [md.Std_open.mem_nhds hv] with w hw; exact md.D'_std hw
    have hlt : planeNormSq (Fp DK.disk v) < 1 := lt_trans hv.2 md.εlt1
    have hd : DifferentiableAt ℝ (model ∘ Fp DK.disk) v :=
      ((model_contDiffAt hlt).differentiableAt (by simp)).comp v
        ((Fp_contDiffAt md.hE (md.C.subr hv.1.1)).differentiableAt (by simp))
    rw [diskChar_congr hstd, diskChar_Lu md.hE.p_nrm hd]
  rw [hev.fderiv_eq]
  have hm : diskCharacteristic model =ᶠ[𝓝 0] fun a => (-(1/2 : ℝ)) • a := by
    filter_upwards [(isOpen_lt planeNormSq_contDiff.continuous continuous_const).mem_nhds
      (show planeNormSq (0 : Plane) < 1 by simp [planeNormSq])] with a ha
    exact diskChar_model ha
  have hmd : fderiv ℝ (diskCharacteristic model) 0 = (-(1/2 : ℝ)) • ContinuousLinearMap.id ℝ Plane := by
    rw [hm.fderiv_eq]
    exact ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul (-(1/2 : ℝ))).fderiv
  have hF0 := Fp_zero md.hE
  have hUn : md.Std ∈ 𝓝 (0 : Plane) := md.Std_open.mem_nhds hS
  have hYd : DifferentiableAt ℝ (diskCharacteristic model) 0 := by
    have : DifferentiableAt ℝ (fun a : Plane => (-(1/2 : ℝ)) • a) 0 :=
      (show HasFDerivAt (fun a : Plane => (-(1/2 : ℝ)) • a) _ 0 from
        (ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul (-(1/2 : ℝ))).differentiableAt
    exact this.congr_of_eventuallyEq hm
  have key := diskChar_comp_lin (f := model) (ψ := Fp DK.disk) (v₀ := 0) (κ := -(1/2 : ℝ)) hUn
    (fun v hv => ((model_contDiffAt (lt_trans hv.2 md.εlt1)).differentiableAt (by simp)))
    ((Fp_contDiffAt md.hE (md.C.subr md.C.zero)).of_le (SmoothFlow.natle' 2))
    (fun v hv => (Fp_contDiffAt md.hE (md.C.subr hv.1.1)).differentiableAt (by simp))
    (by rw [hF0]; exact hYd)
    (by rw [hF0, hm.eq_of_nhds]; simp) (by rw [hF0]; exact hmd)
  rw [key]
  obtain ⟨-, hκσ⟩ := hessian_zero md.hE md.C md.hκ
  have hdet := md.Fp_det md.C.zero
  rw [hF0] at hdet
  congr 1
  linear_combination (-detP (fderiv ℝ (Fp DK.disk) 0)) * hκσ + md.κ * hdet
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
theorem standardize_plus {K : Set Phase} (DK : PositiveEllipticRationalDisk K) :
    ∃ DK' : PositiveEllipticRationalDisk K, DK'.disk 0 = DK.disk 0 ∧
      ∃ W : Set Plane, IsOpen W ∧ (0 : Plane) ∈ W ∧ ∃ φ : Plane → Plane, φ 0 = 0 ∧
        (∀ u ∈ W, ContDiffAt ℝ ∞ φ u) ∧ InjOn φ W ∧
        (∀ u ∈ W, DK'.disk u = Lu (DK.disk 0) (model (φ u))) ∧
        (∀ u ∈ W, planeNormSq (φ u) < 1) ∧ detP (fderiv ℝ φ 0) < 0 := by
  obtain ⟨md⟩ := ModData.exists' DK
  have hStd := md.zero_mem_Std
  have h0 : md.D' 0 = DK.disk 0 := by
    rw [md.D'_std hStd, Fp_zero md.hE]
    have : model 0 = p0pt := by
      ext i; fin_cases i <;> simp [model, p0pt, planeNormSq]
    rw [this, Lu_apply, LuFun_p0]
  have hdet : detP (fderiv ℝ (Fp DK.disk) 0) < 0 := by
    obtain ⟨-, hκσ⟩ := hessian_zero md.hE md.C md.hκ
    have hd := md.Fp_det md.C.zero
    rw [Fp_zero md.hE] at hd
    have hσ : detP (fderiv ℝ md.C.σ 0) < 0 := by
      by_contra hc; push Not at hc
      have := md.κpos
      nlinarith
    by_contra hc; push Not at hc
    nlinarith
  refine ⟨{ disk := md.D'
            sphere := md.D'_sphere
            smooth := fun u hu => md.D'_contDiffAt hu
            injective := md.D'_injOn
            immersion := md.D'_immersion
            boundary := md.D'_boundary
            antipodal_fibers := md.D'_antipodal
            positive_boundary := md.D'_positive
            characteristic_zero := md.D'_char_zero
            elliptic := ⟨md.κ, md.κpos, fun v => by rw [md.D'_elliptic]; simp⟩ },
    h0, md.Std, md.Std_open, hStd, Fp DK.disk, Fp_zero md.hE,
    fun u hu => Fp_contDiffAt md.hE (md.C.subr hu.1.1),
    md.C.inj.mono fun u hu => hu.1.1, fun u hu => md.D'_std hu,
    fun u hu => lt_trans hu.2 md.εlt1, hdet⟩
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase}
theorem exists_centerChart (DK : PositiveEllipticRationalDisk K) :
    ∃ DK' : PositiveEllipticRationalDisk K, Nonempty (CenterChart DK') := by
  obtain ⟨DK', h0, W, hW, hW0, φ, hφ0, hφ, hinj, heq, hlt, hdet⟩ := standardize_plus DK
  exact ⟨DK', ⟨⟨W, hW, hW0, φ, hφ0, hφ, hinj, fun u hu => by rw [h0]; exact heq u hu, hlt, hdet⟩⟩⟩
namespace CenterChart
variable {D : PositiveEllipticRationalDisk K} (cc : CenterChart D)
end CenterChart
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma radial_tangent {e : Plane} (he : e ∈ unitCircle) :
    phaseDot (D.disk e) (fderiv ℝ D.disk e e) = 0 := by
  have hd : DifferentiableAt ℝ D.disk e := (D.smooth e (unitCircle_sub he)).differentiableAt (by simp)
  set f : ℝ → ℝ := fun r => nrm (D.disk (r • e))
  have hline : HasDerivAt (fun r : ℝ => r • e) e 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const e
  have hd' : HasFDerivAt D.disk (fderiv ℝ D.disk e) ((1:ℝ) • e) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have hD : HasDerivAt (fun r : ℝ => D.disk (r • e)) (fderiv ℝ D.disk e e) 1 :=
    hd'.comp_hasDerivAt (1 : ℝ) hline
  have hnrm : HasDerivAt f (2 * phaseDot (D.disk e) (fderiv ℝ D.disk e e)) 1 := by
    have := (nrm_hasDerivAt_comp hD)
    simpa [f] using this
  have hconst : ∀ r ∈ Icc (0:ℝ) 1, f r = 1 := fun r hr => by
    have hmem : r • e ∈ closedUnitDisk := by
      have h1 : planeNormSq e = 1 := he
      simp only [closedUnitDisk, mem_setOf_eq, planeNormSq, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have : (r * e 0) ^ 2 + (r * e 1) ^ 2 = r ^ 2 * (e 0 ^ 2 + e 1 ^ 2) := by ring
      rw [this, h1]; nlinarith [hr.1, hr.2]
    exact (mem_sphere_iff _).1 (D.sphere _ hmem)
  have h0 : HasDerivWithinAt f 0 (Icc 0 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Icc 0 1) (1 : ℝ)).congr (fun r hr => hconst r hr)
      (hconst 1 ⟨zero_le_one, le_rfl⟩)
  have huniq := (uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩
  have := huniq.eq_deriv _ hnrm.hasDerivWithinAt h0
  linarith
lemma tube_core {e : Plane} (he : e ∈ unitCircle) : qOf e ∈ (tube D).U :=
  (tube D).core ⟨e, he, rfl⟩
lemma dg_dTm {e : Plane} (he : e ∈ unitCircle) (q : Phase) :
    fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ (Tm D.disk) (qOf e) q) = q := by
  have hTm : DifferentiableAt ℝ (Tm D.disk) (qOf e) := Tm_differentiableAt (tknot D) he
  have hg : DifferentiableAt ℝ (tube D).g (Tm D.disk (qOf e)) :=
    ((tube D).smooth _ ⟨_, tube_core D he, rfl⟩).differentiableAt (by simp)
  have hev : (tube D).g ∘ Tm D.disk =ᶠ[𝓝 (qOf e)] id := by
    filter_upwards [(tube D).isOpen.mem_nhds (tube_core D he)] with q' hq'
    exact (tube D).left q' hq'
  have hc := (hg.hasFDerivAt.comp (qOf e) hTm.hasFDerivAt)
  have hid := hc.congr_of_eventuallyEq hev.symm
  have := hid.unique (hasFDerivAt_id (qOf e))
  have h2 := congrArg (fun L => L q) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rw [Tm_qOf (tknot D) he] at h2
  exact h2
lemma dTm_surj {e : Plane} (he : e ∈ unitCircle) (X : Phase) :
    ∃ q, fderiv ℝ (Tm D.disk) (qOf e) q = X := by
  have hinj := Tm_d_injective (tknot D) he
  have hsurj := LinearMap.surjective_of_injective (f := (fderiv ℝ (Tm D.disk) (qOf e) :
    Phase →ₗ[ℝ] Phase)) hinj
  exact hsurj X
theorem wdir_ne {e : Plane} (he : e ∈ unitCircle) : wdir D e ≠ 0 := by
  intro h0
  set X := fderiv ℝ D.disk e e
  obtain ⟨Y, hY⟩ := dTm_surj D he X
  have hgY : fderiv ℝ (tube D).g (D.disk e) X = Y := by rw [← hY, dg_dTm D he]
  have h2 : Y 2 = 0 := by
    rw [← hgY]; have := congrFun h0 0; simpa [wdir] using this
  have h3 : Y 3 = 0 := by
    rw [← hgY]; have := congrFun h0 1; simpa [wdir] using this
  have hdec := param_decomp he Y
  rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hdec
  set a := Y 0 * e 0 + Y 1 * e 1
  set b := -Y 0 * e 1 + Y 1 * e 0
  have hX : X = a • D.disk e + b • γd D.disk e := by
    rw [← hY, hdec, map_add, map_smul, map_smul, Tm_d_radial (tknot D) he, Tm_d_T (tknot D) he]
  have hrad := radial_tangent D he
  have hperp := γd_perp (tknot D) he
  have hn1 : phaseDot (D.disk e) (D.disk e) = 1 := (mem_sphere_iff _).1 (D.sphere e (unitCircle_sub he))
  have ha : a = 0 := by
    have : phaseDot (D.disk e) X = a * phaseDot (D.disk e) (D.disk e) +
        b * phaseDot (D.disk e) (γd D.disk e) := by
      rw [hX]; simp only [phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrad, hn1, hperp] at this; linarith
  rw [ha, zero_smul, zero_add] at hX
  have himm := D.immersion e (unitCircle_sub he)
  have : fderiv ℝ D.disk e (e - b • circleTangent e) = 0 := by
    rw [map_sub, map_smul]; show X - b • γd D.disk e = 0; rw [hX, sub_self]
  have h0' := himm (by rw [this, map_zero] : fderiv ℝ D.disk e (e - b • circleTangent e) =
    fderiv ℝ D.disk e 0)
  have hc0 : e 0 + b * e 1 = 0 := by
    have := congrFun h0' 0; simp [circleTangent] at this; linarith
  have hc1 : e 1 - b * e 0 = 0 := by
    have := congrFun h0' 1; simp [circleTangent] at this; linarith
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have : e 0 ^ 2 + e 1 ^ 2 = 0 := by linear_combination e 0 * hc0 + e 1 * hc1
  linarith
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Embed
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
theorem injOn_nhds_of_compact' {f : X → Y} {C : Set X} (hf : ∀ c ∈ C, ContinuousAt f c)
    (hC : IsCompact C) (hinj : InjOn f C) (hloc : ∀ c ∈ C, ∃ U ∈ 𝓝 c, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ InjOn f U := by
  set W : Set (X × X) := {p | p.1 = p.2 ∨ f p.1 ≠ f p.2}
  have hW : W ∈ 𝓝ˢ (C ×ˢ C) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hab : a = b
    · subst hab
      obtain ⟨U, hU, hUi⟩ := hloc a ha
      filter_upwards [prod_mem_nhds hU hU] with p hp
      by_cases h : f p.1 = f p.2
      · exact Or.inl (hUi hp.1 hp.2 h)
      · exact Or.inr h
    · have hne : f a ≠ f b := fun h => hab (hinj ha hb h)
      obtain ⟨Va, Vb, hVa, hVb, hfa, hfb, hdisj⟩ := t2_separation hne
      have h1 : f ⁻¹' Va ∈ 𝓝 a := (hf a ha).preimage_mem_nhds (hVa.mem_nhds hfa)
      have h2 : f ⁻¹' Vb ∈ 𝓝 b := (hf b hb).preimage_mem_nhds (hVb.mem_nhds hfb)
      filter_upwards [prod_mem_nhds h1 h2] with p hp
      refine Or.inr fun he => ?_
      have : f p.1 ∈ Va ∩ Vb := ⟨hp.1, he ▸ hp.2⟩
      exact hdisj.le_bot this
  rw [hC.nhdsSet_prod_eq hC] at hW
  obtain ⟨U, hU, hUW⟩ := Filter.mem_prod_self_iff.1 hW
  refine ⟨interior U, isOpen_interior, ?_, fun x hx y hy hxy => ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 hU
  · have hmem : (x, y) ∈ U ×ˢ U := ⟨interior_subset hx, interior_subset hy⟩
    rcases hUW hmem with h | h
    · exact h
    · exact absurd hxy h
end Embed
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Q_differentiableAt {e : Plane} (he : e ∈ unitCircle) : DifferentiableAt ℝ (Q D) e := by
  have hg : DifferentiableAt ℝ (tube D).g (D.disk e) := by
    have := (tube D).smooth (D.disk e) (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact this.differentiableAt (by simp)
  exact hg.comp e ((D.smooth e (unitCircle_sub he)).differentiableAt (by simp))
lemma dQ_eq {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    fderiv ℝ (Q D) e v = fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ D.disk e v) := by
  have hg : DifferentiableAt ℝ (tube D).g (D.disk e) := by
    have := (tube D).smooth (D.disk e) (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact this.differentiableAt (by simp)
  have hD := (D.smooth e (unitCircle_sub he)).differentiableAt (by simp)
  rw [show Q D = (tube D).g ∘ D.disk from rfl, fderiv_comp e hg hD]; rfl
lemma radial_comp_zero {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (Q D) e e 0 * e 0 + fderiv ℝ (Q D) e e 1 * e 1 = 0 := by
  rw [dQ_eq D he]
  set X := fderiv ℝ D.disk e e
  obtain ⟨Y, hY⟩ := dTm_surj D he X
  have hgY : fderiv ℝ (tube D).g (D.disk e) X = Y := by rw [← hY, dg_dTm D he]
  rw [hgY]
  have hdec := param_decomp he Y
  set a := Y 0 * e 0 + Y 1 * e 1
  set b := -Y 0 * e 1 + Y 1 * e 0
  have hX : X = a • D.disk e + b • γd D.disk e + Y 2 • Km (D.disk e) + Y 3 • Lm (D.disk e) := by
    rw [← hY]
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      Tm_d_radial (tknot D) he, Tm_d_T (tknot D) he, Tm_d_A (tknot D) he, Tm_d_B (tknot D) he]
  have hrad := radial_tangent D he
  have hperp := γd_perp (tknot D) he
  have hn1 : phaseDot (D.disk e) (D.disk e) = 1 :=
    (mem_sphere_iff _).1 (D.sphere e (unitCircle_sub he))
  have hK := Km_perp (D.disk e)
  have hL := Lm_perp (D.disk e)
  have : phaseDot (D.disk e) X = a * phaseDot (D.disk e) (D.disk e) +
      b * phaseDot (D.disk e) (γd D.disk e) + Y 2 * phaseDot (D.disk e) (Km (D.disk e)) +
      Y 3 * phaseDot (D.disk e) (Lm (D.disk e)) := by
    rw [hX]; simp only [phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrad, hn1, hperp, hK, hL] at this
  show a = 0
  linarith
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma P_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (P D) e := by
  obtain ⟨L, hL⟩ := pP_linear
  have hQ : ContDiffAt ℝ ∞ (Q D) e := by
    have hg := (tube D).smooth (D.disk e)
      (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact hg.comp e (D.smooth e (unitCircle_sub he))
  have : P D = fun u => L (Q D u) := funext fun u => hL _
  rw [this]; exact L.contDiff.contDiffAt.comp e hQ
lemma Pn_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (Pn D) e := by
  have hP := P_contDiffAt D he
  have hn : ContDiffAt ℝ ∞ (fun u => planeNormSq (P D u)) e :=
    planeNormSq_contDiff.contDiffAt.comp e hP
  have hpos : planeNormSq (P D e) ≠ 0 := by rw [P_circle D he, show planeNormSq e = 1 from he]; norm_num
  have hs : ContDiffAt ℝ ∞ (fun u => Real.sqrt (planeNormSq (P D u))) e := hn.sqrt hpos
  have hsne : Real.sqrt (planeNormSq (P D e)) ≠ 0 := by
    rw [P_circle D he, show planeNormSq e = 1 from he, Real.sqrt_one]; norm_num
  exact (hs.inv hsne).smul hP
lemma Φ_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (Φ D) e :=
  planeNormSq_contDiff.contDiffAt.smul (Pn_contDiffAt D he)
lemma dP_tangent {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (P D) e (circleTangent e) = circleTangent e := by
  set c : ℝ → Plane := fun t => Real.cos t • e + Real.sin t • circleTangent e
  have hc0 : c 0 = e := by simp [c]
  have hcd : HasDerivAt c (circleTangent e) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const e
    have h2 := (Real.hasDerivAt_sin 0).smul_const (circleTangent e)
    exact (h1.add h2).congr_deriv (by simp)
  have hcirc : ∀ t, c t ∈ unitCircle := fun t => by
    have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
    show planeNormSq (c t) = 1
    simp only [planeNormSq, c, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have := Real.sin_sq_add_cos_sq t
    nlinarith [this, h1]
  have hPc : (fun t => P D (c t)) = c := funext fun t => P_circle D (hcirc t)
  have hd := ((P_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  rw [← hc0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hcd
  have h' : HasDerivAt (fun t => P D (c t)) (circleTangent e) 0 := by rw [hPc]; exact hcd
  have := h.unique h'
  rw [hc0] at this
  exact this
lemma dP_radial {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (P D) e e 0 * e 0 + fderiv ℝ (P D) e e 1 * e 1 = 0 := by
  obtain ⟨L, hL⟩ := pP_linear
  have hQ := Q_differentiableAt D he
  have hP : P D = fun u => L (Q D u) := funext fun u => hL _
  have hd : fderiv ℝ (P D) e e = L (fderiv ℝ (Q D) e e) := by
    rw [hP, show (fun u => L (Q D u)) = L ∘ Q D from rfl, fderiv_comp e L.differentiableAt hQ]
    simp
  rw [hd, ← hL]
  have := radial_comp_zero D he
  simpa [pP] using this
lemma dP_perp {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    e 0 * fderiv ℝ (P D) e v 0 + e 1 * fderiv ℝ (P D) e v 1 = 0 := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have hv : v = (v 0 * e 0 + v 1 * e 1) • e + (-v 0 * e 1 + v 1 * e 0) • circleTangent e := by
    ext i; fin_cases i
    · simp [circleTangent]; linear_combination (-v 0) * h1
    · simp [circleTangent]; linear_combination (-v 1) * h1
  rw [hv, map_add, map_smul, map_smul, dP_tangent D he]
  have hr := dP_radial D he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleTangent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (v 0 * e 0 + v 1 * e 1) * hr
lemma dPn_eq {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (Pn D) e = fderiv ℝ (P D) e := by
  have hP := ((P_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hn : HasFDerivAt (fun u => planeNormSq (P D u))
      ((fderiv ℝ planeNormSq (P D e)).comp (fderiv ℝ (P D) e)) e :=
    (((planeNormSq_contDiff.differentiable (by simp)) (P D e)).hasFDerivAt).comp e hP
  have hpos : planeNormSq (P D e) = 1 := by rw [P_circle D he]; exact he
  have hsq : HasFDerivAt (fun u => Real.sqrt (planeNormSq (P D u)))
      ((1 / (2 * Real.sqrt (planeNormSq (P D e)))) •
        (fderiv ℝ planeNormSq (P D e)).comp (fderiv ℝ (P D) e)) e :=
    hn.sqrt (by rw [hpos]; norm_num)
  have hne : Real.sqrt (planeNormSq (P D e)) ≠ 0 := by rw [hpos, Real.sqrt_one]; norm_num
  have hs := (hasFDerivAt_inv hne).comp e hsq
  have h' : HasFDerivAt (Pn D) _ e := hs.smul hP
  rw [h'.fderiv]
  ext1 v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hpos, Real.sqrt_one,
    inv_one, one_smul, fderiv_planeNormSq_apply, P_circle D he]
  have hperp := dP_perp D he v
  rw [show 2 * (e 0 * fderiv ℝ (P D) e v 0 + e 1 * fderiv ℝ (P D) e v 1) = 0 by rw [hperp]; ring]
  simp only [mul_zero, smul_zero, add_zero, neg_zero, zero_smul, ContinuousLinearMap.zero_apply,
    map_zero]
  have hsq1 : Real.sqrt (planeNormSq (P D e)) = 1 := by rw [hpos, Real.sqrt_one]
  simp only [Function.comp_apply, hsq1, inv_one, one_smul]
lemma circleTangent_decomp {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    v = (v 0 * e 0 + v 1 * e 1) • e + (-v 0 * e 1 + v 1 * e 0) • circleTangent e := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  ext i; fin_cases i
  · simp [circleTangent]; linear_combination (-v 0) * h1
  · simp [circleTangent]; linear_combination (-v 1) * h1
lemma dΦ_injective {e : Plane} (he : e ∈ unitCircle) : Function.Injective (fderiv ℝ (Φ D) e) := by
  have hs : HasFDerivAt planeNormSq (fderiv ℝ planeNormSq e) e :=
    ((planeNormSq_contDiff.differentiable (by simp)) e).hasFDerivAt
  have hPd := ((Pn_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hΦ' : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (Pn D) e +
      (fderiv ℝ planeNormSq e).smulRight (Pn D e) := (hs.smul hPd).fderiv
  have hΦ : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (P D) e +
      (fderiv ℝ planeNormSq e).smulRight (P D e) := by
    rw [hΦ', dPn_eq D he, Pn_circle D he, P_circle D he]
  rw [hΦ, injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, show planeNormSq e = 1 from he, one_smul,
    fderiv_planeNormSq_apply, P_circle D he] at hv
  set α := v 0 * e 0 + v 1 * e 1
  set β := -v 0 * e 1 + v 1 * e 0
  have hv' := circleTangent_decomp he v
  rw [hv', map_add, map_smul, map_smul, dP_tangent D he] at hv
  set w := fderiv ℝ (P D) e e
  have hw : w 0 * e 0 + w 1 * e 1 = 0 := dP_radial D he
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, circleTangent,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hv0 hv1
  have hα : α = 0 := by
    have key : α * (w 0 * e 0 + w 1 * e 1) + 2 * α * (e 0 ^ 2 + e 1 ^ 2) ^ 2 = 0 := by
      simp only [α]; linear_combination e 0 * hv0 + e 1 * hv1
    rw [hw, h1] at key; linarith
  have hβ : β = 0 := by
    have key : α * (-e 1 * w 0 + e 0 * w 1) + β * (e 0 ^ 2 + e 1 ^ 2) = 0 := by
      simp only [α, β]; linear_combination (-e 1) * hv0 + e 0 * hv1
    rw [hα, h1] at key; linarith
  rw [hv']
  have e1 : v 0 * e 0 + v 1 * e 1 = 0 := hα
  have e2 : -v 0 * e 1 + v 1 * e 0 = 0 := hβ
  rw [e1, e2, zero_smul, zero_smul, add_zero]
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma unitCircle_isCompact' : IsCompact unitCircle := unitCircle_isCompact
lemma Φ_locInj {e : Plane} (he : e ∈ unitCircle) : ∃ U ∈ 𝓝 e, InjOn (Φ D) U := by
  have hinj := dΦ_injective D he
  set L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) e : Plane →ₗ[ℝ] Plane) hinj).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) e := ContinuousLinearMap.ext fun v => rfl
  have hstrict : HasStrictFDerivAt (Φ D) (L : Plane →L[ℝ] Plane) e := by
    rw [hL]; exact (Φ_contDiffAt D he).hasStrictFDerivAt (by simp)
  set H := hstrict.toOpenPartialHomeomorph (Φ D)
  exact ⟨H.source, H.open_source.mem_nhds (hstrict.mem_toOpenPartialHomeomorph_source),
    H.injOn⟩
theorem Φ_injOn_nhds : ∃ U : Set Plane, IsOpen U ∧ unitCircle ⊆ U ∧ InjOn (Φ D) U := by
  refine Embed.injOn_nhds_of_compact' (fun c hc => (Φ_contDiffAt D hc).continuousAt)
    unitCircle_isCompact' ?_ (fun c hc => Φ_locInj D hc)
  intro a ha b hb h
  rwa [Φ_circle D ha, Φ_circle D hb] at h
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma good_of_circle {e : Plane} (he : e ∈ unitCircle) : e ∈ Good D :=
  ⟨(Φ_contDiffAt D he).of_le (SmoothFlow.natle' 1), dΦ_injective D he⟩
lemma isOpen_good : IsOpen (Good D) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨h1, h2⟩
  have hev := h1.eventually (by simp)
  have hcont : ContinuousAt (fderiv ℝ (Φ D)) u :=
    (h1.fderiv_right (m := 0) (by simp)).continuousAt
  set e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) u : Plane →ₗ[ℝ] Plane) h2).toContinuousLinearEquiv
  have he : (e : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) u := ContinuousLinearMap.ext fun v => rfl
  have hopen : IsOpen (range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane)) :=
    ContinuousLinearEquiv.isOpen
  have hmem : fderiv ℝ (Φ D) u ∈ range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane) :=
    ⟨e, he⟩
  have hev2 := hcont.preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [hev, hev2] with v hv1 hv2
  obtain ⟨e', he'⟩ := hv2
  refine ⟨hv1, ?_⟩
  rw [← he']; exact e'.injective
theorem collar_exists : ∃ U : Set Plane, IsOpen U ∧ unitCircle ⊆ U ∧ U ⊆ Good D ∧
    InjOn (Φ D) U ∧ IsOpen (Φ D '' U) := by
  obtain ⟨U₀, hU₀, hcU₀, hinj⟩ := Φ_injOn_nhds D
  set U := U₀ ∩ Good D
  have hU : IsOpen U := hU₀.inter (isOpen_good D)
  refine ⟨U, hU, fun e he => ⟨hcU₀ he, good_of_circle D he⟩, inter_subset_right,
    hinj.mono inter_subset_left, ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨h1, h2⟩ := hu.2
  set L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) u : Plane →ₗ[ℝ] Plane) h2).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) u := ContinuousLinearMap.ext fun v => rfl
  have hstrict : HasStrictFDerivAt (Φ D) (L : Plane →L[ℝ] Plane) u := by
    rw [hL]; exact h1.hasStrictFDerivAt (by simp)
  set H := hstrict.toOpenPartialHomeomorph (Φ D)
  have hus : u ∈ H.source := hstrict.mem_toOpenPartialHomeomorph_source
  have himg : IsOpen (H '' (U ∩ H.source)) :=
    H.isOpen_image_of_subset_source (hU.inter H.open_source) inter_subset_right
  have : H '' (U ∩ H.source) ⊆ Φ D '' U := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv.1, rfl⟩
  exact mem_of_superset (himg.mem_nhds ⟨u, ⟨hu, hus⟩, rfl⟩) this
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Collar.exists' : Nonempty (Collar D) := by
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := collar_exists D
  exact ⟨⟨U, h1, h2, h3, h4, h5⟩⟩
variable {D} (C : Collar D)
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma Collar.inv_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ C.inv e := by
  have hu : e ∈ C.U := C.circle he
  have h2 := dΦ_injective D he
  set L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) e : Plane →ₗ[ℝ] Plane) h2).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) e := ContinuousLinearMap.ext fun v => rfl
  have hd : HasFDerivAt (Φ D) (L : Plane →L[ℝ] Plane) e := by
    rw [hL]; exact ((Φ_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H := (Φ_contDiffAt D he).toOpenPartialHomeomorph (Φ D) hd hn
  have hes : e ∈ H.source := (Φ_contDiffAt D he).mem_toOpenPartialHomeomorph_source hd hn
  have hsm := (Φ_contDiffAt D he).to_localInverse hd hn
  have hHe : (H : Plane → Plane) = Φ D := (Φ_contDiffAt D he).toOpenPartialHomeomorph_coe hd hn
  have hev : C.inv =ᶠ[𝓝 (Φ D e)] H.symm := by
    have hnb : H '' (C.U ∩ H.source) ∈ 𝓝 (H e) :=
      (H.isOpen_image_of_subset_source (C.isOpen.inter H.open_source) inter_subset_right).mem_nhds
        ⟨e, ⟨hu, hes⟩, rfl⟩
    rw [hHe] at hnb
    filter_upwards [hnb] with z hz
    obtain ⟨v, hv, rfl⟩ := hz
    have : H.symm (H v) = v := H.left_inv hv.2
    rw [hHe] at this
    rw [this]
    exact C.inv_Φ hv.1
  rw [Φ_circle D he] at hev hsm
  exact hsm.congr_of_eventuallyEq hev
lemma N_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (N D) e := by
  have hQ : ContDiffAt ℝ ∞ (Q D) e := by
    have hg := (tube D).smooth (D.disk e)
      (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact hg.comp e (D.smooth e (unitCircle_sub he))
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt.comp e hQ
  · exact (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.comp e hQ
lemma Collar.F_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ C.F e := by
  have h := N_contDiffAt (D := D) he
  rw [← C.inv_circle he] at h
  exact h.comp e (C.inv_contDiffAt he)
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma dΦ_apply {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    fderiv ℝ (Φ D) e v = fderiv ℝ (P D) e v + (2 * (e 0 * v 0 + e 1 * v 1)) • e := by
  have hs : HasFDerivAt planeNormSq (fderiv ℝ planeNormSq e) e :=
    ((planeNormSq_contDiff.differentiable (by simp)) e).hasFDerivAt
  have hPd := ((Pn_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hΦ : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (Pn D) e +
      (fderiv ℝ planeNormSq e).smulRight (Pn D e) := (hs.smul hPd).fderiv
  rw [hΦ, dPn_eq D he, Pn_circle D he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, show planeNormSq e = 1 from he, one_smul,
    fderiv_planeNormSq_apply]
lemma dtangent_zero {f : Plane → Plane} {e : Plane} (he : e ∈ unitCircle)
    (hf : DifferentiableAt ℝ f e) (h0 : ∀ x ∈ unitCircle, f x = 0) :
    fderiv ℝ f e (circleTangent e) = 0 := by
  set c : ℝ → Plane := fun t => Real.cos t • e + Real.sin t • circleTangent e
  have hc0 : c 0 = e := by simp [c]
  have hcd : HasDerivAt c (circleTangent e) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const e
    have h2 := (Real.hasDerivAt_sin 0).smul_const (circleTangent e)
    exact (h1.add h2).congr_deriv (by simp)
  have hcirc : ∀ t, c t ∈ unitCircle := fun t => by
    have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
    show planeNormSq (c t) = 1
    simp only [planeNormSq, c, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Real.sin_sq_add_cos_sq t
    nlinarith [this, h1]
  have hfc : (fun t => f (c t)) = fun _ => 0 := funext fun t => h0 _ (hcirc t)
  have hd := hf.hasFDerivAt
  rw [← hc0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hcd
  have h' : HasDerivAt (fun t => f (c t)) 0 0 := by rw [hfc]; exact hasDerivAt_const _ _
  have := h.unique h'
  rw [hc0] at this
  exact this
lemma dN_tangent {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (N D) e (circleTangent e) = 0 :=
  dtangent_zero he ((N_contDiffAt he).differentiableAt (by simp)) fun x hx => N_circle D hx
lemma dN_radial {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (N D) e e = -wdir D e := by
  have hQ := Q_differentiableAt D he
  have hN : N D = fun u => ![Q D u 2, Q D u 3] := rfl
  have hd : HasFDerivAt (N D)
      ((ContinuousLinearMap.pi fun i : Fin 2 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i))).comp
        (fderiv ℝ (Q D) e)) e := by
    have hL : HasFDerivAt (fun q : Phase => ![q 2, q 3])
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i))) (Q D e) := by
      have : (fun q : Phase => ![q 2, q 3]) = ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i)) := by
        ext q i; fin_cases i <;> simp
      rw [this]; exact ContinuousLinearMap.hasFDerivAt _
    exact hL.comp e hQ.hasFDerivAt
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [wdir, dQ_eq D he]
lemma dinv_radial {e : Plane} (he : e ∈ unitCircle) :
    (fderiv ℝ C.inv e e) 0 * e 0 + (fderiv ℝ C.inv e e) 1 * e 1 = 1 / 2 := by
  have hinv := (C.inv_contDiffAt he).differentiableAt (n := ∞) (by simp)
  have hΦ := (Φ_contDiffAt D he).differentiableAt (n := ∞) (by simp)
  have hev : Φ D ∘ C.inv =ᶠ[𝓝 e] id := by
    have hnb : Φ D '' C.U ∈ 𝓝 e := C.openImg.mem_nhds ⟨e, C.circle he, Φ_circle D he⟩
    filter_upwards [hnb] with z hz using (C.inv_spec hz).2
  have hc : HasFDerivAt (Φ D ∘ C.inv) ((fderiv ℝ (Φ D) e).comp (fderiv ℝ C.inv e)) e := by
    have h0 : HasFDerivAt (Φ D) (fderiv ℝ (Φ D) e) (C.inv e) := by
      rw [C.inv_circle he]; exact hΦ.hasFDerivAt
    exact h0.comp e hinv.hasFDerivAt
  have hid := (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id e)
  have h2 := congrArg (fun L => L e) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  set v := fderiv ℝ C.inv e e
  rw [dΦ_apply he] at h2
  have hperp := dP_perp D he v
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have h20 := congrFun h2 0
  have h21 := congrFun h2 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h20 h21
  have : 2 * (e 0 * v 0 + e 1 * v 1) * (e 0 ^ 2 + e 1 ^ 2) = 1 := by
    linear_combination e 0 * h20 + e 1 * h21 - hperp + h1
  rw [h1] at this; linarith
theorem dF_radial {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ C.F e e = -(1 / 2 : ℝ) • wdir D e := by
  have hinv := (C.inv_contDiffAt he).differentiableAt (n := ∞) (by simp)
  have hN := (N_contDiffAt (D := D) he).differentiableAt (n := ∞) (by simp)
  have hc : fderiv ℝ C.F e = (fderiv ℝ (N D) e).comp (fderiv ℝ C.inv e) := by
    have h0 : HasFDerivAt (N D) (fderiv ℝ (N D) e) (C.inv e) := by
      rw [C.inv_circle he]; exact hN.hasFDerivAt
    exact (h0.comp e hinv.hasFDerivAt).fderiv
  rw [hc, ContinuousLinearMap.comp_apply]
  set v := fderiv ℝ C.inv e e
  have hdec := circleTangent_decomp he v
  rw [hdec, map_add, map_smul, map_smul, dN_tangent he, dN_radial he, smul_zero, add_zero,
    dinv_radial C he]
  ext i; simp; try ring
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
def radCollar (a : ℝ) : Set Plane := (fun p : Plane × ℝ => p.2 • p.1) '' (unitCircle ×ˢ Icc a 1)
lemma radCollar_isCompact (a : ℝ) : IsCompact (radCollar a) :=
  (unitCircle_isCompact.prod isCompact_Icc).image (by fun_prop)
lemma mem_radCollar {x : Plane} (hx : x ∈ unitCircle) {s a : ℝ} (hs : s ∈ Icc a 1) :
    s • x ∈ radCollar a := ⟨(x, s), ⟨hx, hs⟩, rfl⟩
lemma F_C1_collar : ∃ a < 1, ∀ z ∈ radCollar a, ContDiffAt ℝ 1 C.F z := by
  set O := {z : Plane | ContDiffAt ℝ 1 C.F z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 1 C.F z from hz).eventually (by simp)
  have hcO : unitCircle ⊆ O := fun e he => (C.F_contDiffAt he).of_le (SmoothFlow.natle' 1)
  have hsub : unitCircle ×ˢ ({1} : Set ℝ) ⊆ (fun p : Plane × ℝ => p.2 • p.1) ⁻¹' O := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hs1 : s = 1 := hs
    subst hs1
    show (1 : ℝ) • x ∈ O
    rw [one_smul]; exact hcO hx
  have hopen : IsOpen ((fun p : Plane × ℝ => p.2 • p.1) ⁻¹' O) := hO.preimage (by fun_prop)
  obtain ⟨U, V, hU, hV, hcU, h1V, hUV⟩ :=
    generalized_tube_lemma unitCircle_isCompact (isCompact_singleton (x := (1 : ℝ))) hopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 1 (h1V rfl)
  refine ⟨1 - ε / 2, by linarith, ?_⟩
  rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
  have hsV : s ∈ V := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
    linarith [hs.1, hs.2])
  exact hUV ⟨hcU hx, hsV⟩
theorem F_taylor {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ unitCircle,
    ∀ r ∈ Icc (1 - δ) 1, ‖C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • wdir D x)‖ ≤ η * (1 - r) ∧
      ‖fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • wdir D x‖ ≤ η := by
  obtain ⟨a, ha, hC1⟩ := F_C1_collar C
  have hcont : ContinuousOn (fderiv ℝ C.F) (radCollar a) := fun z hz =>
    ((hC1 z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have huc := (radCollar_isCompact a).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := huc η hη
  set δ := min (min (1 - a) (δ₁ / 2)) (1 / 2)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  refine ⟨δ, hδ, lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun x hx r hr => ?_⟩
  have hδa : 1 - δ ≥ a := by
    have h1 := min_le_left (min (1 - a) (δ₁ / 2)) (1 / 2)
    have h2 := min_le_left (1 - a) (δ₁ / 2)
    linarith
  have hδδ₁ : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hxn := norm_le_one_of_circle hx
  have hx1 : (1 : ℝ) • x = x := one_smul ℝ x
  have hclose : ∀ s ∈ Icc r 1, ‖fderiv ℝ C.F (s • x) - fderiv ℝ C.F x‖ < η := by
    intro s hs
    have hm1 : s • x ∈ radCollar a := mem_radCollar hx ⟨by linarith [hr.1, hs.1], hs.2⟩
    have hm2 : x ∈ radCollar a := by rw [← hx1]; exact mem_radCollar hx ⟨ha.le, le_rfl⟩
    have hd : dist (s • x) x < δ₁ := by
      rw [dist_eq_norm, show s • x - x = (s - 1) • x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])]
      calc -(s - 1) * ‖x‖ ≤ -(s - 1) * 1 := by gcongr; linarith [hs.2]
        _ < δ₁ := by linarith [hs.1, hr.1]
    have := hδ₁c _ hm1 _ hm2 hd
    rwa [dist_eq_norm] at this
  have hDx : fderiv ℝ C.F x x = -(1 / 2 : ℝ) • wdir D x := dF_radial C hx
  constructor
  · -- mean value inequality for `s ↦ F(s x) - (s - 1) DF(x)(x)`
    set φ : ℝ → Plane := fun s => C.F (s • x) - (s - 1) • fderiv ℝ C.F x x
    have hφd : ∀ s ∈ Icc r 1, HasDerivWithinAt φ (fderiv ℝ C.F (s • x) x - fderiv ℝ C.F x x)
        (Icc r 1) s := by
      intro s hs
      have hm1 : s • x ∈ radCollar a := mem_radCollar hx ⟨by linarith [hr.1, hs.1], hs.2⟩
      have hF := ((hC1 _ hm1).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => s • x) x s := by
        simpa using (hasDerivAt_id s).smul_const x
      have h1 := hF.comp_hasDerivAt s hline
      have h2 := ((hasDerivAt_id s).sub_const (1 : ℝ)).smul_const (fderiv ℝ C.F x x)
      exact (h1.sub (h2.congr_deriv (by simp))).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico r 1, ‖fderiv ℝ C.F (s • x) x - fderiv ℝ C.F x x‖ ≤ η := by
      intro s hs
      have := hclose s (Ico_subset_Icc_self hs)
      calc ‖fderiv ℝ C.F (s • x) x - fderiv ℝ C.F x x‖
          = ‖(fderiv ℝ C.F (s • x) - fderiv ℝ C.F x) x‖ := by rw [ContinuousLinearMap.sub_apply]
        _ ≤ ‖fderiv ℝ C.F (s • x) - fderiv ℝ C.F x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * 1 := by gcongr
        _ = η := mul_one η
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφd hbound 1 ⟨hr.2, le_rfl⟩
    have hφ1 : φ 1 = 0 := by
      simp only [φ, one_smul, sub_self, zero_smul, sub_zero]; exact C.F_circle hx
    rw [hφ1, zero_sub, norm_neg] at hmv
    have hφr : φ r = C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • wdir D x) := by
      simp only [φ, hDx, smul_smul]; congr 1; congr 1; ring
    rw [← hφr]; exact hmv
  · have := hclose r ⟨le_rfl, hr.2⟩
    calc ‖fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • wdir D x‖
        = ‖(fderiv ℝ C.F (r • x) - fderiv ℝ C.F x) x‖ := by
          rw [ContinuousLinearMap.sub_apply, hDx, neg_smul, sub_neg_eq_add]
      _ ≤ ‖fderiv ℝ C.F (r • x) - fderiv ℝ C.F x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * 1 := by gcongr
      _ = η := mul_one η
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma abs_pdot_le (a b : Plane) : |pdot a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have ha0 : |a 0| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a 1
  have hb0 : |b 0| ≤ ‖b‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b 0
  have hb1 : |b 1| ≤ ‖b‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b 1
  simp only [pdot]
  calc |a 0 * b 0 + a 1 * b 1| ≤ |a 0| * |b 0| + |a 1| * |b 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr
    _ = 2 * ‖a‖ * ‖b‖ := by ring
lemma wdir_eq {x : Plane} (hx : x ∈ unitCircle) : wdir D x = (-2 : ℝ) • fderiv ℝ C.F x x := by
  rw [dF_radial C hx, smul_smul]; norm_num
include C in
lemma wdir_continuousOn : ContinuousOn (wdir D) unitCircle := by
  have h : ContinuousOn (fun x => (-2 : ℝ) • fderiv ℝ C.F x x) unitCircle := fun x hx => by
    have hc : ContinuousAt (fderiv ℝ C.F) x :=
      ((C.F_contDiffAt hx).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun x => fderiv ℝ C.F x x) x := hc.clm_apply continuousAt_id
    exact (h2.const_smul (-2 : ℝ)).continuousWithinAt
  exact h.congr fun x hx => wdir_eq C hx
include C in
lemma wdir_lower : ∃ m > 0, ∀ x ∈ unitCircle, m ≤ ‖wdir D x‖ := by
  obtain ⟨x₀, hx₀, hmin⟩ := unitCircle_isCompact.exists_isMinOn
    ⟨![1, 0], by simp [unitCircle, planeNormSq]⟩ (continuous_norm.comp_continuousOn (wdir_continuousOn C))
  exact ⟨‖wdir D x₀‖, norm_pos_iff.2 (wdir_ne D hx₀), fun x hx => hmin hx⟩
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
theorem SliceData.exists' : Nonempty (SliceData C) := by
  obtain ⟨a, ha, hC1⟩ := F_C1_collar C
  obtain ⟨mw, hmw, hlow⟩ := wdir_lower C
  set η := mw / 16
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀1, htay⟩ := F_taylor C hη
  set δ := min δ₀ (1 - a)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  refine ⟨⟨δ, mw / 4, hδ, lt_of_le_of_lt (min_le_left _ _) hδ₀1, by positivity, ?_, ?_, ?_⟩⟩
  · intro x hx r hr
    exact hC1 _ (mem_radCollar hx ⟨by linarith [hr.1, min_le_right δ₀ (1 - a)], hr.2⟩)
  · intro x hx r hr
    have hr' : r ∈ Icc (1 - δ₀) 1 := ⟨by linarith [hr.1, min_le_left δ₀ (1 - a)], hr.2⟩
    obtain ⟨h1, -⟩ := htay x hx r hr'
    have hw := hlow x hx
    have h1r : 0 ≤ 1 - r := by linarith [hr.2]
    have : ‖(1 - r) • ((1 / 2 : ℝ) • wdir D x)‖ = (1 - r) * (1 / 2 * ‖wdir D x‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1r]; norm_num
    have htri := norm_sub_norm_le ((1 - r) • ((1 / 2 : ℝ) • wdir D x)) (C.F (r • x))
    rw [norm_sub_rev] at htri
    have k1 : (1 - r) * mw ≤ (1 - r) * ‖wdir D x‖ := mul_le_mul_of_nonneg_left hw h1r
    have k2 : η * (1 - r) = (1 - r) * mw / 16 := by simp only [η]; ring
    rw [this] at htri
    have k3 : (1 - r) * (1 / 2 * ‖wdir D x‖) = (1 / 2) * ((1 - r) * ‖wdir D x‖) := by ring
    have k4 : (1 - r) * (mw / 4) = (1 / 4) * ((1 - r) * mw) := by ring
    have k5 : (1 - r) * mw / 16 = (1 / 16) * ((1 - r) * mw) := by ring
    have k6 : 0 ≤ (1 - r) * mw := mul_nonneg h1r hmw.le
    rw [k4]
    linarith
  · intro x hx r hr
    have hr' : r ∈ Icc (1 - δ₀) 1 := ⟨by linarith [hr.1, min_le_left δ₀ (1 - a)], hr.2.le⟩
    obtain ⟨h1, h2⟩ := htay x hx r hr'
    set w := wdir D x
    set e₁ := C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • w)
    set e₂ := fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • w
    have hF : C.F (r • x) = (1 - r) • ((1 / 2 : ℝ) • w) + e₁ := by simp only [e₁]; abel
    have hD : fderiv ℝ C.F (r • x) x = -((1 / 2 : ℝ) • w) + e₂ := by simp only [e₂]; abel
    have hpos : 0 < 1 - r := by linarith [hr.2]
    have hw := hlow x hx
    have hexp : pdot (C.F (r • x)) (fderiv ℝ C.F (r • x) x) =
        (1 - r) * (-(1 / 4) * planeNormSq w) + (1 - r) * ((1 / 2) * pdot w e₂) +
          (-(1 / 2) * pdot e₁ w) + pdot e₁ e₂ := by
      rw [hF, hD]; simp only [pdot, planeNormSq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have hpw : ‖w‖ ^ 2 ≤ planeNormSq w := sq_norm_le_planeNormSq w
    have b1 := abs_pdot_le w e₂
    have b2 := abs_pdot_le e₁ w
    have b3 := abs_pdot_le e₁ e₂
    have hη' : η ≤ ‖w‖ / 16 := by simp only [η]; linarith
    have he₁ : ‖e₁‖ ≤ η * (1 - r) := h1
    have he₂ : ‖e₂‖ ≤ η := h2
    have hn1 := norm_nonneg e₁
    have hn2 := norm_nonneg e₂
    have hnw := norm_nonneg w
    rw [hexp]
    have c1 : (1 - r) * ((1 / 2) * pdot w e₂) ≤ (1 - r) * (‖w‖ * ‖w‖ / 16) := by
      have h := (abs_le.1 b1).2
      have k : ‖w‖ * ‖e₂‖ ≤ ‖w‖ * η := mul_le_mul_of_nonneg_left he₂ hnw
      have k' : ‖w‖ * η ≤ ‖w‖ * (‖w‖ / 16) := mul_le_mul_of_nonneg_left hη' hnw
      have : (1 / 2) * pdot w e₂ ≤ ‖w‖ * ‖w‖ / 16 := by linarith
      exact mul_le_mul_of_nonneg_left this hpos.le
    have c2 : -(1 / 2) * pdot e₁ w ≤ (1 - r) * (‖w‖ * ‖w‖ / 16) := by
      have h := (abs_le.1 b2).1
      have k : ‖e₁‖ * ‖w‖ ≤ η * (1 - r) * ‖w‖ := mul_le_mul_of_nonneg_right he₁ hnw
      have k' : η * (1 - r) * ‖w‖ ≤ ‖w‖ / 16 * (1 - r) * ‖w‖ := by
        have := mul_le_mul_of_nonneg_right hη' hpos.le
        exact mul_le_mul_of_nonneg_right this hnw
      have : 2 * ‖e₁‖ * ‖w‖ ≤ (1 - r) * (‖w‖ * ‖w‖ / 8) := by nlinarith
      linarith
    have c3 : pdot e₁ e₂ ≤ (1 - r) * (‖w‖ * ‖w‖ / 64) := by
      have h := (abs_le.1 b3).2
      have k : ‖e₁‖ * ‖e₂‖ ≤ η * (1 - r) * η := by
        have := mul_le_mul he₁ he₂ hn2 (by positivity)
        linarith
      have k' : η * (1 - r) * η ≤ (‖w‖ / 16) * (1 - r) * (‖w‖ / 16) := by
        have h1' : η * (1 - r) ≤ ‖w‖ / 16 * (1 - r) := mul_le_mul_of_nonneg_right hη' hpos.le
        exact mul_le_mul h1' hη' hη.le (by positivity)
      have : 2 * ‖e₁‖ * ‖e₂‖ ≤ (1 - r) * (‖w‖ * ‖w‖ / 64) := by nlinarith
      linarith
    have k4 : (1 - r) * (-(1 / 4) * planeNormSq w) ≤ (1 - r) * (-(1 / 4) * (‖w‖ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hpos.le
    have hm2 : 0 < (1 - r) * (‖w‖ * ‖w‖) := by
      have : 0 < ‖w‖ := lt_of_lt_of_le hmw hw
      positivity
    nlinarith
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
lemma radCollar_sub_of_open {O : Set Plane} (hO : IsOpen O) (hc : unitCircle ⊆ O) :
    ∃ a < 1, radCollar a ⊆ O := by
  have hsub : unitCircle ×ˢ ({1} : Set ℝ) ⊆ (fun p : Plane × ℝ => p.2 • p.1) ⁻¹' O := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hs1 : s = 1 := hs
    subst hs1
    show (1 : ℝ) • x ∈ O
    rw [one_smul]; exact hc hx
  have hopen : IsOpen ((fun p : Plane × ℝ => p.2 • p.1) ⁻¹' O) := hO.preimage (by fun_prop)
  obtain ⟨U, V, hU, hV, hcU, h1V, hUV⟩ :=
    generalized_tube_lemma unitCircle_isCompact (isCompact_singleton (x := (1 : ℝ))) hopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 1 (h1V rfl)
  refine ⟨1 - ε / 2, by linarith, ?_⟩
  rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
  have hsV : s ∈ V := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
    linarith [hs.1, hs.2])
  exact hUV ⟨hcU hx, hsV⟩
variable (C : Collar D)
lemma tube_collar : ∃ a < 1, ∀ z ∈ radCollar a,
    z ∈ Φ D '' C.U ∧ D.disk (C.inv z) ∈ Tm D.disk '' (tube D).U := by
  have hloc : ∀ e ∈ unitCircle, ∃ B : Set Plane, IsOpen B ∧ e ∈ B ∧
      ∀ z ∈ B, z ∈ Φ D '' C.U ∧ D.disk (C.inv z) ∈ Tm D.disk '' (tube D).U := by
    intro e he
    have hcont : ContinuousAt (fun z => D.disk (C.inv z)) e := by
      have h1 := (C.inv_contDiffAt he).continuousAt
      have h2 := (D.smooth e (unitCircle_sub he)).continuousAt
      rw [← C.inv_circle he] at h2
      exact ContinuousAt.comp (g := D.disk) h2 h1
    have hmem : D.disk (C.inv e) ∈ Tm D.disk '' (tube D).U := by
      rw [C.inv_circle he, ← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩
    have hT : Tm D.disk '' (tube D).U ∈ 𝓝 (D.disk (C.inv e)) := (tube D).openImg.mem_nhds hmem
    have hev := hcont.preimage_mem_nhds hT
    have hΦ : Φ D '' C.U ∈ 𝓝 e := C.openImg.mem_nhds ⟨e, C.circle he, Φ_circle D he⟩
    obtain ⟨B, hBsub, hB, heB⟩ := mem_nhds_iff.1 (inter_mem hΦ hev)
    exact ⟨B, hB, heB, fun z hz => ⟨(hBsub hz).1, (hBsub hz).2⟩⟩
  choose! B hB heB hBp using hloc
  set O := ⋃ e ∈ unitCircle, B e
  have hO : IsOpen O := isOpen_biUnion fun e he => hB e he
  have hcO : unitCircle ⊆ O := fun e he => mem_biUnion he (heB e he)
  obtain ⟨a, ha, hsub⟩ := radCollar_sub_of_open hO hcO
  refine ⟨a, ha, fun z hz => ?_⟩
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hsub hz)
  exact hBp e he z hze
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Real
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
theorem CollarData.exists' (C : Collar D) : Nonempty (CollarData C) := by
  obtain ⟨S⟩ := SliceData.exists' C
  obtain ⟨a, ha, hta⟩ := tube_collar C
  set δ := min S.δ (1 - a)
  have hδ : 0 < δ := lt_min S.hδ (by linarith)
  have hδS : δ ≤ S.δ := min_le_left _ _
  refine ⟨⟨⟨δ, S.m, hδ, lt_of_le_of_lt hδS S.hδ1, S.hm, fun x hx r hr => S.C1 x hx r
    ⟨by linarith [hr.1], hr.2⟩, fun x hx r hr => S.lower x hx r ⟨by linarith [hr.1], hr.2⟩,
    fun x hx r hr => S.deriv_neg x hx r ⟨by linarith [hr.1], hr.2⟩⟩, ?_⟩⟩
  intro x hx r hr
  exact hta _ (mem_radCollar hx ⟨by linarith [hr.1, min_le_right S.δ (1 - a)], hr.2⟩)
namespace CollarData
variable (T : CollarData C)
end CollarData
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
def CollarData.shrink (T : CollarData C) (δ' : ℝ) (h0 : 0 < δ') (h1 : δ' ≤ T.δ) : CollarData C where
  δ := δ'
  m := T.m
  hδ := h0
  hδ1 := lt_of_le_of_lt h1 T.hδ1
  hm := T.hm
  C1 x hx r hr := T.C1 x hx r ⟨by linarith [hr.1], hr.2⟩
  lower x hx r hr := T.lower x hx r ⟨by linarith [hr.1], hr.2⟩
  deriv_neg x hx r hr := T.deriv_neg x hx r ⟨by linarith [hr.1], hr.2⟩
  tube x hx r hr := T.tube x hx r ⟨by linarith [hr.1], hr.2⟩
theorem RoundData.exists' (C : Collar D) : Nonempty (RoundData C) := by
  obtain ⟨T⟩ := CollarData.exists' C
  obtain ⟨mw, hmw, hlow⟩ := wdir_lower C
  obtain ⟨δ₀, hδ₀, -, htay⟩ := F_taylor C (η := mw / 100) (by positivity)
  set δ := min T.δ δ₀
  have hδ : 0 < δ := lt_min T.hδ hδ₀
  have hδle : ∀ r, r ∈ Icc (1 - δ) 1 → r ∈ Icc (1 - δ₀) 1 := fun r hr =>
    ⟨by have := min_le_right T.δ δ₀; linarith [hr.1], hr.2⟩
  exact ⟨⟨T.shrink δ hδ (min_le_left _ _), mw, mw / 100, hmw, by positivity, le_rfl, hlow,
    fun x hx r hr => (htay x hx r (hδle r hr)).1, fun x hx r hr => (htay x hx r (hδle r hr)).2⟩⟩
namespace RoundData
variable (R : RoundData C)
end RoundData
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
lemma collar_good (C : Collar D) : ∃ a < 1, 0 < a ∧ ∀ u : Plane, planeNormSq u ∈ Icc a 1 →
    u ∈ C.U ∧ D.disk u ∈ Tm D.disk '' (tube D).U := by
  have hloc : ∀ e ∈ unitCircle, ∃ B : Set Plane, IsOpen B ∧ e ∈ B ∧
      ∀ u ∈ B, u ∈ C.U ∧ D.disk u ∈ Tm D.disk '' (tube D).U := by
    intro e he
    have hcont := (D.smooth e (unitCircle_sub he)).continuousAt
    have hmem : D.disk e ∈ Tm D.disk '' (tube D).U := by
      rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩
    have hev := hcont.preimage_mem_nhds ((tube D).openImg.mem_nhds hmem)
    obtain ⟨B, hBsub, hB, heB⟩ := mem_nhds_iff.1 (inter_mem (C.isOpen.mem_nhds (C.circle he)) hev)
    exact ⟨B, hB, heB, fun u hu => ⟨(hBsub hu).1, (hBsub hu).2⟩⟩
  choose! B hB heB hBp using hloc
  set O := ⋃ e ∈ unitCircle, B e
  have hO : IsOpen O := isOpen_biUnion fun e he => hB e he
  have hcO : unitCircle ⊆ O := fun e he => mem_biUnion he (heB e he)
  obtain ⟨a, ha, hsub⟩ := radCollar_sub_of_open hO hcO
  set a' := max a (1 / 2)
  refine ⟨a', max_lt ha (by norm_num), by positivity, fun u hu => ?_⟩
  have hpos : 0 < planeNormSq u := lt_of_lt_of_le (by positivity) hu.1
  set s := Real.sqrt (planeNormSq u)
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs1 : s ≤ 1 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hu.2
  have hsa : a ≤ s := by
    have h1 : a' ≤ planeNormSq u := hu.1
    have h2 : planeNormSq u ≤ s := by
      have := Real.sq_sqrt hpos.le
      nlinarith [Real.sqrt_nonneg (planeNormSq u)]
    linarith [le_max_left a (1 / 2)]
  have hx : nz u ∈ unitCircle := planeNormSq_nz hpos.ne'
  have hu' : u = s • nz u := by
    rw [nz, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hmem : u ∈ O := by rw [hu']; exact hsub (mem_radCollar hx ⟨hsa, hs1⟩)
  obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 hmem
  exact hBp e he u hue
namespace RoundData
variable (R : RoundData C)
def shrink (δ' : ℝ) (h0 : 0 < δ') (h1 : δ' ≤ R.δ) : RoundData C where
  toCollarData := R.toCollarData.shrink δ' h0 h1
  mw := R.mw
  η := R.η
  hmw := R.hmw
  hη := R.hη
  hη_small := R.hη_small
  wlow := R.wlow
  tay1 x hx r hr := R.tay1 x hx r ⟨by simp only [CollarData.shrink] at hr; linarith [hr.1], hr.2⟩
  tay2 x hx r hr := R.tay2 x hx r ⟨by simp only [CollarData.shrink] at hr; linarith [hr.1], hr.2⟩
end RoundData
theorem RoundSetup.exists' (C : Collar D) : Nonempty (RoundSetup C) := by
  obtain ⟨R⟩ := RoundData.exists' C
  obtain ⟨a, ha, ha0, hgood⟩ := collar_good C
  set δ' := min R.δ (1 - a)
  have h0 : 0 < δ' := lt_min R.hδ (by linarith)
  refine ⟨⟨R.shrink δ' h0 (min_le_left _ _), fun u hu => hgood u ⟨?_, hu.2⟩⟩⟩
  have := min_le_right R.δ (1 - a)
  have h1 := hu.1
  simp only [RoundData.shrink, CollarData.shrink] at h1
  linarith
namespace RoundSetup
variable (S : RoundSetup C)
end RoundSetup
namespace CollarData
variable (T : CollarData C) (Z : Zones)
variable {T Z}
end CollarData
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
lemma norm_mkq_sub (x n : Plane) : ‖mkq x n - qOf x‖ = ‖n‖ := by
  have e : mkq x n - qOf x = ![0, 0, n 0, n 1] := by ext i; fin_cases i <;> simp [mkq, qOf]
  rw [e]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i <;> simp
    · exact norm_le_pi_norm n 0
    · exact norm_le_pi_norm n 1
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · have := norm_le_pi_norm (![0, 0, n 0, n 1] : Phase) 2; simpa using this
    · have := norm_le_pi_norm (![0, 0, n 0, n 1] : Phase) 3; simpa using this
lemma norm_lt_of_planeNormSq_lt {n : Plane} {ε : ℝ} (hε : 0 < ε) (h : planeNormSq n < ε ^ 2) :
    ‖n‖ < ε := by
  have := sq_norm_le_planeNormSq n
  nlinarith [norm_nonneg n]
lemma tube_product (D : PositiveEllipticRationalDisk K) : ∃ ε > 0, ∀ x ∈ unitCircle, ∀ n : Plane,
    planeNormSq n < ε → mkq x n ∈ (tube D).U := by
  have hc : IsCompact (qOf '' unitCircle) :=
    unitCircle_isCompact.image (by unfold qOf; fun_prop)
  obtain ⟨ε₀, hε₀, hsub⟩ := hc.exists_thickening_subset_open (tube D).isOpen (tube D).core
  refine ⟨ε₀ ^ 2, by positivity, fun x hx n hn => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨qOf x, ⟨x, hx, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_mkq_sub]
  exact norm_lt_of_planeNormSq_lt hε₀ hn
lemma deep_sep (D : PositiveEllipticRationalDisk K) {a : ℝ} (ha : a < 1) :
    ∃ ε > 0, ∀ v ∈ closedUnitDisk, planeNormSq v ≤ a → ∀ x ∈ unitCircle, ∀ n : Plane,
      planeNormSq n < ε → D.disk v ≠ Tm D.disk (mkq x n) := by
  have hDc : ContinuousOn D.disk closedUnitDisk := fun u hu =>
    (D.smooth u hu).continuousAt.continuousWithinAt
  have hcirc : unitCircle ⊆ closedUnitDisk := fun u hu => unitCircle_sub hu
  have hK : IsCompact K := by
    rw [← D.boundary]; exact unitCircle_isCompact.image_of_continuousOn (hDc.mono hcirc)
  have hKne : K.Nonempty := by
    rw [← D.boundary]
    exact ⟨_, ![1, 0], by show planeNormSq ![1, 0] = 1; simp [planeNormSq], rfl⟩
  set A := {v : Plane | v ∈ closedUnitDisk ∧ planeNormSq v ≤ a}
  have hA : IsCompact A := by
    have hc := planeNormSq_contDiff.continuous
    have hcl : IsClosed A := (isClosed_le hc continuous_const).inter (isClosed_le hc continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := sq_norm_le_planeNormSq v
    have h1 : planeNormSq v ≤ 1 := hv.1
    nlinarith [norm_nonneg v]
  set f : Plane → ℝ := fun v => infDist (D.disk v) K
  have hf : ContinuousOn f A :=
    (continuous_infDist_pt K).comp_continuousOn (hDc.mono fun v hv => hv.1)
  have hfpos : ∀ v ∈ A, 0 < f v := by
    intro v hv
    refine (hK.isClosed.notMem_iff_infDist_pos hKne).1 fun hmem => ?_
    have hmem' : D.disk v ∈ D.disk '' unitCircle := by rw [D.boundary]; exact hmem
    obtain ⟨c, hc, hce⟩ := hmem'
    have := D.injective (hcirc hc) hv.1 hce
    have h1 : planeNormSq v = 1 := by rw [← this]; exact hc
    linarith [hv.2]
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨1, one_pos, fun v hv hva => ?_⟩
    have : v ∈ A := ⟨hv, hva⟩
    rw [hAe] at this; exact absurd this (notMem_empty v)
  obtain ⟨v₀, hv₀, hmin⟩ := hA.exists_isMinOn hAne hf
  set d := f v₀
  have hd : 0 < d := hfpos v₀ hv₀
  set E := (fun p : Plane × Plane => mkq p.1 p.2) '' (unitCircle ×ˢ closedBall (0 : Plane) 1)
  have hE : IsCompact E :=
    (unitCircle_isCompact.prod (isCompact_closedBall _ _)).image (by unfold mkq; fun_prop)
  have hTE : ContinuousOn (Tm D.disk) E := by
    rintro _ ⟨⟨x, n⟩, ⟨hx, -⟩, rfl⟩
    have hne : planeNormSq (pP (mkq x n)) ≠ 0 := by
      rw [pP_mkq, show planeNormSq x = 1 from hx]; norm_num
    exact (Tm_contDiffAt (tknot D) hne).continuousAt.continuousWithinAt
  have huc := hE.uniformContinuousOn_of_continuous hTE
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε₁, hε₁, hε₁c⟩ := huc d hd
  set ε₂ := min ε₁ 1
  have hε₂ : 0 < ε₂ := lt_min hε₁ one_pos
  refine ⟨ε₂ ^ 2, by positivity, fun v hv hva x hx n hn heq => ?_⟩
  have hn' : ‖n‖ < ε₂ := norm_lt_of_planeNormSq_lt hε₂ hn
  have hmem1 : mkq x n ∈ E := ⟨(x, n), ⟨hx, by
    rw [mem_closedBall, dist_zero_right]; linarith [min_le_right ε₁ 1]⟩, rfl⟩
  have hmem2 : mkq x 0 ∈ E := ⟨(x, 0), ⟨hx, by simp⟩, rfl⟩
  have hdist : dist (mkq x n) (mkq x 0) < ε₁ := by
    rw [dist_eq_norm, mkq_zero, norm_mkq_sub]; linarith [min_le_left ε₁ 1]
  have h1 := hε₁c _ hmem1 _ hmem2 hdist
  rw [mkq_zero, Tm_qOf (tknot D) hx, ← heq] at h1
  have hxK : D.disk x ∈ K := by
    have : D.disk x ∈ D.disk '' unitCircle := ⟨x, hx, rfl⟩
    rwa [D.boundary] at this
  have h2 : f v ≤ dist (D.disk v) (D.disk x) := infDist_le_dist_of_mem hxK
  have h3 : d ≤ f v := isMinOn_iff.1 hmin v ⟨hv, hva⟩
  linarith
namespace RoundSetup
variable (S : RoundSetup C) {Z : Zones}
variable {S}
end RoundSetup
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
namespace CollarData
variable (T : CollarData C)
lemma nmap1_bound {σr : ℝ} (hσr : σr ∈ Ioo 0 T.σmax) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧
    ∀ x ∈ unitCircle, ∀ m : Plane, ‖m‖ ≤ 1 →
      ‖fderiv ℝ (fun p : Plane × Plane => T.nmap (Zones.sc σr 1 one_pos) p.1 p.2) (x, m)‖ ≤ K₁ := by
  set E := unitCircle ×ˢ closedBall (0 : Plane) 1
  have hE : IsCompact E := unitCircle_isCompact.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fderiv ℝ (fun p : Plane × Plane =>
      T.nmap (Zones.sc σr 1 one_pos) p.1 p.2)) E := by
    rintro ⟨x, m⟩ ⟨hx, -⟩
    have h := T.nmap_contDiffAt (Z := Zones.sc σr 1 one_pos) hσr (n₀ := m) hx
    exact (h.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K₁, hK₁⟩ := hE.exists_bound_of_continuousOn hc
  refine ⟨max K₁ 0, le_max_right _ _, fun x hx m hm => ?_⟩
  have := hK₁ (x, m) ⟨hx, by rw [mem_closedBall, dist_zero_right]; exact hm⟩
  exact this.trans (le_max_left _ _)
end CollarData
namespace RoundSetup
variable (S : RoundSetup C)
lemma F_deriv_bound : ∃ MF : ℝ, 0 ≤ MF ∧
    ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - S.δ) 1, ‖fderiv ℝ C.F (r • x)‖ ≤ MF := by
  have hc : ContinuousOn (fderiv ℝ C.F) (radCollar (1 - S.δ)) := by
    rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
    exact ((S.F_contDiffAt_collar hx hr).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨MF, hMF⟩ := (radCollar_isCompact (1 - S.δ)).exists_bound_of_continuousOn hc
  exact ⟨max MF 0, le_max_right _ _, fun x hx r hr =>
    (hMF _ (mem_radCollar hx hr)).trans (le_max_left _ _)⟩
end RoundSetup
lemma lam_self (y : Phase) : phaseRadialContact y y = 0 := by
  simp only [phaseRadialContact, phaseSymplecticForm]; ring
lemma lam_Km (y : Phase) : phaseRadialContact y (Km y) = 0 := by
  simp [phaseRadialContact, phaseSymplecticForm, Km]; ring
lemma lam_Lm (y : Phase) : phaseRadialContact y (Lm y) = 0 := by
  simp [phaseRadialContact, phaseSymplecticForm, Lm]; ring
lemma lam_continuous : Continuous (fun p : Phase × Phase => phaseRadialContact p.1 p.2) := by
  unfold phaseRadialContact phaseSymplecticForm; fun_prop
lemma Λ_zero {x : Plane} (hx : x ∈ unitCircle) (ν : Plane) :
    Λ D x 0 ν = phaseRadialContact (D.disk x) (fderiv ℝ D.disk x (circleTangent x)) := by
  have h : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  rw [Λ, mkq_zero, Tm_d_apply (tknot D) hx, Tm_qOf (tknot D) hx]
  have c1 : mkq (circleTangent x) ν 0 * x 0 + mkq (circleTangent x) ν 1 * x 1 = 0 := by
    simp [mkq, circleTangent]; ring
  have c2 : -mkq (circleTangent x) ν 0 * x 1 + mkq (circleTangent x) ν 1 * x 0 = 1 := by
    simp [mkq, circleTangent]; nlinarith [h]
  rw [c1, c2, lam_add, lam_add, lam_add, lam_smul, lam_smul, lam_smul, lam_smul, lam_self,
    lam_Km, lam_Lm, one_mul]
  simp only [mul_zero, zero_add, add_zero]
  rfl
theorem char_est (D : PositiveEllipticRationalDisk K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ε > 0, ∀ x ∈ unitCircle, ∀ n ν : Plane, ‖n‖ < ε → ‖ν‖ ≤ M → 0 < Λ D x n ν := by
  set f : Plane × Plane × Plane → ℝ := fun p => Λ D p.1 p.2.1 p.2.2
  set E := unitCircle ×ˢ (closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) M)
  set E₀ := unitCircle ×ˢ (({0} : Set Plane) ×ˢ closedBall (0 : Plane) M)
  have hE : IsCompact E :=
    unitCircle_isCompact.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hE₀ : IsCompact E₀ :=
    unitCircle_isCompact.prod (isCompact_singleton.prod (isCompact_closedBall _ _))
  have hE₀E : E₀ ⊆ E := by
    rintro ⟨x, n, ν⟩ ⟨hx, hn, hν⟩
    refine ⟨hx, ?_, hν⟩
    rw [mem_singleton_iff.1 hn]; simp
  have hcont : ∀ p ∈ E, ContinuousAt f p := by
    rintro ⟨x, n, ν⟩ ⟨hx, -, -⟩
    have hmk : Continuous (fun p : Plane × Plane × Plane => mkq p.1 p.2.1) := by
      unfold mkq; fun_prop
    have hmk2 : Continuous (fun p : Plane × Plane × Plane => mkq (circleTangent p.1) p.2.2) := by
      unfold mkq circleTangent; fun_prop
    have hne : planeNormSq (pP (mkq x n)) ≠ 0 := by
      rw [pP_mkq, show planeNormSq x = 1 from hx]; norm_num
    have hT := Tm_contDiffAt (tknot D) hne
    have h1 : ContinuousAt (fun p : Plane × Plane × Plane => Tm D.disk (mkq p.1 p.2.1)) (x, n, ν) :=
      ContinuousAt.comp (g := Tm D.disk) hT.continuousAt hmk.continuousAt
    have h2 : ContinuousAt (fun p : Plane × Plane × Plane => fderiv ℝ (Tm D.disk) (mkq p.1 p.2.1))
        (x, n, ν) :=
      ContinuousAt.comp (g := fderiv ℝ (Tm D.disk))
        (hT.fderiv_right (m := 0) (by simp)).continuousAt hmk.continuousAt
    have h3 : ContinuousAt (fun p : Plane × Plane × Plane =>
        fderiv ℝ (Tm D.disk) (mkq p.1 p.2.1) (mkq (circleTangent p.1) p.2.2)) (x, n, ν) :=
      h2.clm_apply hmk2.continuousAt
    have h4 : ContinuousAt ((fun p : Phase × Phase => phaseRadialContact p.1 p.2) ∘
        (fun p : Plane × Plane × Plane => ((Tm D.disk (mkq p.1 p.2.1),
          fderiv ℝ (Tm D.disk) (mkq p.1 p.2.1) (mkq (circleTangent p.1) p.2.2)) : Phase × Phase)))
        (x, n, ν) :=
      ContinuousAt.comp (g := fun p : Phase × Phase => phaseRadialContact p.1 p.2)
        lam_continuous.continuousAt (h1.prodMk h3)
    exact h4
  have hcE : ContinuousOn f E := fun p hp => (hcont p hp).continuousWithinAt
  have hpos : ∀ p ∈ E₀, 0 < f p := by
    rintro ⟨x, n, ν⟩ ⟨hx, hn, -⟩
    have hn0 : n = 0 := hn
    subst hn0
    show 0 < Λ D x 0 ν
    rw [Λ_zero hx]; exact D.positive_boundary x hx
  have hne : E₀.Nonempty := ⟨(![1, 0], 0, 0), by
    show planeNormSq ![1, 0] = 1; simp [planeNormSq], rfl, by simp; exact hM⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hE₀.exists_isMinOn hne (hcE.mono hE₀E)
  set c₀ := f p₀
  have hc₀ : 0 < c₀ := hpos p₀ hp₀
  have huc := hE.uniformContinuousOn_of_continuous hcE
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε₁, hε₁, hε₁c⟩ := huc (c₀ / 2) (by positivity)
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun x hx n ν hn hν => ?_⟩
  have hpE : ((x, n, ν) : Plane × Plane × Plane) ∈ E :=
    ⟨hx, by rw [mem_closedBall, dist_zero_right]; linarith [min_le_right ε₁ 1],
      by rw [mem_closedBall, dist_zero_right]; exact hν⟩
  have hqE₀ : ((x, 0, ν) : Plane × Plane × Plane) ∈ E₀ :=
    ⟨hx, rfl, by rw [mem_closedBall, dist_zero_right]; exact hν⟩
  have hd : dist ((x, n, ν) : Plane × Plane × Plane) (x, 0, ν) < ε₁ := by
    simp only [Prod.dist_eq, dist_self, dist_zero_right]
    simp only [max_eq_left (norm_nonneg n), max_eq_right (norm_nonneg n)]
    linarith [min_le_left ε₁ 1]
  have h1 := hε₁c _ hpE _ (hE₀E hqE₀) hd
  have h2 : c₀ ≤ f (x, 0, ν) := isMinOn_iff.1 hmin _ hqE₀
  rw [Real.dist_eq, abs_lt] at h1
  show 0 < f (x, n, ν)
  linarith [h1.1]
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
namespace RoundSetup
variable {S : RoundSetup C}
variable (S) in
theorem Params.exists' : Nonempty (Params S) := by
  set σr := S.σmax / 2
  have hσr : σr ∈ Ioo 0 S.σmax := by
    have h1 := S.σmax_pos
    have h2 : σr = S.σmax / 2 := rfl
    exact ⟨by rw [h2]; positivity, by rw [h2]; linarith⟩
  obtain ⟨K₁, hK₁0, hK₁⟩ := S.nmap1_bound hσr
  obtain ⟨MF, hMF0, hMF⟩ := S.F_deriv_bound
  have hM : 0 ≤ K₁ * max 1 MF := mul_nonneg hK₁0 (le_max_of_le_left zero_le_one)
  obtain ⟨ε, hε, hΛ⟩ := char_est D hM
  obtain ⟨εU, hεU, hU⟩ := tube_product D
  obtain ⟨εd, hεd, hdeep⟩ := deep_sep D (a := 1 - S.δ) (by linarith [S.hδ])
  set b := (S.δ * S.m / 2) ^ 2
  have hb : 0 < b := by have := S.hδ; have := S.hm; positivity
  set s := min (min (min 1 (ε ^ 2 / 2)) (min εU εd)) (b / 2)
  have hs : 0 < s := lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min hεU hεd)) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsε : s < ε ^ 2 := by
    have : s ≤ ε ^ 2 / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have : 0 < ε ^ 2 := by positivity
    linarith
  have hsU : s ≤ εU := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsd : s ≤ εd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsb : s < b := by have : s ≤ b / 2 := min_le_right _ _; linarith
  let cd : CharData S σr s := ⟨hs, hs1, K₁, MF, ε, hK₁0, hMF0, hε, hK₁, hMF,
    fun x hx n ν hn hν => hΛ x hx n ν hn hν, hsε⟩
  have ok : ZoneOK S (Zones.sc σr s cd.hs) := ⟨hσr, hsb,
    fun x hx n hn => hU x hx n (lt_of_lt_of_le hn hsU),
    fun v hv hva x hx n hn => hdeep v hv hva x hx n (lt_of_lt_of_le hn hsd)⟩
  exact ⟨⟨σr, s, hσr, cd, ok⟩⟩
end RoundSetup
theorem rounding_exists (D : PositiveEllipticRationalDisk K) :
    ∃ (C : Collar D) (S : RoundSetup C), Nonempty (RoundSetup.Params S) := by
  obtain ⟨C⟩ := Collar.exists' D
  obtain ⟨S⟩ := RoundSetup.exists' C
  exact ⟨C, S, RoundSetup.Params.exists' S⟩
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
variable {K : Set Phase}
namespace TwistSetup
end TwistSetup
end
end Twist
namespace DiskDyn
variable {K : Set Phase}
def CenterChart.transfer {D D₂ : PositiveEllipticRationalDisk K} (cc : CenterChart D) (U : Set Plane)
    (hU : IsOpen U) (h0 : (0 : Plane) ∈ U) (hag : ∀ u ∈ U, D₂.disk u = D.disk u) :
    CenterChart D₂ where
  W := cc.W ∩ U
  Wopen := cc.Wopen.inter hU
  zero_mem := ⟨cc.zero_mem, h0⟩
  φ := cc.φ
  φ0 := cc.φ0
  smooth u hu := cc.smooth u hu.1
  inj := cc.inj.mono inter_subset_left
  eq u hu := by rw [hag u hu.2, hag 0 h0]; exact cc.eq u hu.1
  lt1 u hu := cc.lt1 u hu.1
  det0 := cc.det0
end DiskDyn
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn Planar
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
end
end Exit
end
section
open BirkhoffGlobalSection Set
namespace TopLevel
def Tight : Prop :=
  ∀ (K : Set Phase) (D : PositiveEllipticRationalDisk K), DiskDyn.NoPeriodic D.disk
def ConjugateConstruction : Prop :=
  Tight → ∀ K, PositiveEllipticRationalDisk K → ConjugateSphere K
end TopLevel
end
section
open scoped ContDiff
open Set DiskDyn Rounding Exit Planar
namespace Exit
theorem E2 {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
    (hnp : ∀ D' : PositiveEllipticRationalDisk K, NoPeriodic D'.disk) (q : S.Params)
    (cc : CenterChart (S.rounded q)) :
    ∃ (X : ExitSetup q) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) ∧
      ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y :=
  exitSetup_rotation_exists hnp q cc
end Exit
namespace Conj
theorem ConjData.exists' {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
    {RS : RoundSetup C} {q : RS.Params} (X : ExitSetup q) (hcol : Collar' X) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) :
    ∃ Q : ConjData q, Q.X = X ∧ Q.s = s :=
  conjData_exists X hcol hs he
theorem ConjData.conjugateSphere {K : Set Phase} {D : PositiveEllipticRationalDisk K}
    {C : Collar D} {RS : RoundSetup C} {q : RS.Params} (Q' : ConjData q) :
    TopLevel.ConjugateSphere K :=
  conjugateSphere_of_conjData Q'
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
theorem conjugateConstruction : TopLevel.ConjugateConstruction := by
  intro htight K D₀
  obtain ⟨D, ⟨cc⟩⟩ := exists_centerChart D₀
  obtain ⟨C, S, ⟨q⟩⟩ := rounding_exists D
  set U : Set Plane := {u | planeNormSq u < 1 - S.δ / 2}
  have hU : IsOpen U := isOpen_lt planeNormSq_contDiff.continuous continuous_const
  have h0 : (0 : Plane) ∈ U := by
    show planeNormSq (0 : Plane) < 1 - S.δ / 2
    have := S.hδ1
    simp [planeNormSq]; linarith
  have hag : ∀ u ∈ U, (S.rounded q).disk u = D.disk u := fun u hu =>
    (RoundSetup.eq_D_near q hu).eq_of_nhds
  set cc' : CenterChart (S.rounded q) := cc.transfer U hU h0 hag
  obtain ⟨X, s, hs, he, hcol⟩ := E2 (htight K) q cc'
  obtain ⟨Q, -, -⟩ := ConjData.exists' X hcol hs he
  exact ConjData.conjugateSphere Q
end
end Conj
end
end BirkhoffGlobalSection
open BirkhoffGlobalSection in
theorem solution
    (hnp : ∀ (K : Set Phase) (D : PositiveEllipticRationalDisk K), DiskDyn.NoPeriodic D.disk)
    (K : Set Phase) (D : PositiveEllipticRationalDisk K) : TopLevel.ConjugateSphere K :=
  Conj.conjugateConstruction hnp K D
