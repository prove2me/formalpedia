-- Prove2me | Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
-- name    : EulerChunk3641_008f
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:04:54.628262+00:00
-- url     : https://prove2.me/theorems/56e00cf7-ccbe-5b7f-abb3-104194dfecff
-- title:
--   Euler blowup chunk 008f (#3641)
-- statement:
--   Chunk 008f of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra

import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
section EulerChunkUnit

/-! The linear and bilinear packet operators on actual space-time value/derivative jets. -/

noncomputable section


namespace EulerPacketPointJets

open EulerSmoothLimit InnerProductSpace EulerFiniteGrades
open scoped ContDiff

abbrev Domain := ℝ × (Space × ℝ)
abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (Domain →L[ℝ] E)
abbrev VectorJet := Jet Space
abbrev ScalarJet := Jet ℝ

def timeDirection : Domain := (1, (0, 0))
def angleDirection : Domain := (0, (0, 1))

def spatialInjection : Space →L[ℝ] Domain :=
  (0 : Space →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ))

def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Domain → E) (z : Domain) : Jet E := (f z, fderiv ℝ f z)

def linearPart (M : Space →L[ℝ] Space) : VectorJet →ₗ[ℝ] Space where
  toFun J := J.2 timeDirection + M J.1
  map_add' J K := by simp [add_add_add_comm]
  map_smul' c J := by simp [smul_add]

def slowPressure (FInv : Space →L[ℝ] Space) : ScalarJet →ₗ[ℝ] Space where
  toFun J := FInv.adjoint ((toDual ℝ Space).symm (J.2.comp spatialInjection))
  map_add' J K := by simp [ContinuousLinearMap.add_comp]
  map_smul' c J := by simp [ContinuousLinearMap.smul_comp]

def fastPressure (m : Space) : ScalarJet →ₗ[ℝ] Space where
  toFun J := J.2 angleDirection • m
  map_add' J K := by simp [add_smul]
  map_smul' c J := by simp [smul_smul]

def slowAdvection (FInv : Space →L[ℝ] Space) : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] Space where
  toFun J :=
    { toFun := fun K => K.2 (spatialInjection (FInv J.1))
      map_add' K H := by simp
      map_smul' c K := by simp }
  map_add' J K := by
    apply LinearMap.ext
    intro H
    simp
  map_smul' c J := by
    apply LinearMap.ext
    intro K
    simp

def fastAdvection (m : Space) : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] Space where
  toFun J :=
    { toFun := fun K => ⟪m, J.1⟫_ℝ • K.2 angleDirection
      map_add' K H := by simp [smul_add]
      map_smul' c K := by simp [smul_smul, mul_comm] }
  map_add' J K := by
    apply LinearMap.ext
    intro H
    simp [inner_add_right, add_smul]
  map_smul' c J := by
    apply LinearMap.ext
    intro K
    simp [inner_smul_right, smul_smul]

def fieldSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ) (κ : ℝ) (u : ℕ → Domain → E) (z : Domain) : E :=
  evaluate M κ (fun n => u n z)

/-- Taking the actual first jet commutes with a finite packet sum. -/
theorem jet_fieldSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ) (κ : ℝ) (u : ℕ → Domain → E) (z : Domain)
    (hu : ∀ n ≤ M, DifferentiableAt ℝ (u n) z) :
    jet (fieldSum M κ u) z = evaluate M κ (fun n => jet (u n) z) := by
  have hd := HasFDerivAt.fun_sum (u := Finset.range (M+1))
    (fun n hn => ((hu n (by have h := Finset.mem_range.mp hn; omega)).hasFDerivAt).const_smul (κ^n))
  apply Prod.ext
  · change (∑ n ∈ Finset.range (M+1), κ^n • u n z) =
      (AddMonoidHom.fst E (Domain →L[ℝ] E))
        (∑ n ∈ Finset.range (M+1), κ^n • jet (u n) z)
    rw [map_sum]
    rfl
  · change fderiv ℝ (fieldSum M κ u) z = _
    rw [show fderiv ℝ (fieldSum M κ u) z =
      ∑ n ∈ Finset.range (M+1), κ^n • fderiv ℝ (u n) z from hd.fderiv]
    change (∑ n ∈ Finset.range (M+1), κ^n • fderiv ℝ (u n) z) =
      (AddMonoidHom.snd E (Domain →L[ℝ] E))
        (∑ n ∈ Finset.range (M+1), κ^n • jet (u n) z)
    rw [map_sum]
    rfl

/-- This is the literal normalized momentum expression evaluated through its true first derivatives. -/
def momentumResidual (κ : ℝ) (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : Domain → Space) (p : Domain → ℝ) (z : Domain) : Space :=
  linearPart M (jet u z) + slowPressure FInv (jet p z) + κ⁻¹ • fastPressure m (jet p z) +
    slowAdvection FInv (jet u z) (jet u z) + κ⁻¹ • fastAdvection m (jet u z) (jet u z)

theorem momentumResidual_formula (κ : ℝ) (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : Domain → Space) (p : Domain → ℝ) (z : Domain) :
    momentumResidual κ FInv M m u p z =
      fderiv ℝ u z timeDirection + M (u z) +
      FInv.adjoint ((toDual ℝ Space).symm ((fderiv ℝ p z).comp spatialInjection)) +
      κ⁻¹ • (fderiv ℝ p z angleDirection • m) +
      fderiv ℝ u z (spatialInjection (FInv (u z))) +
      κ⁻¹ • (⟪m, u z⟫_ℝ • fderiv ℝ u z angleDirection) := rfl

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual PDE jets on a closed time interval.  Time derivatives are within the
interval, while space and angle derivatives are ordinary Fréchet derivatives.
No smooth extension across a time endpoint is assumed.
-/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerFiniteGrades Finset Set

abbrev SpatialDomain := Space × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def joinDerivative (v : E) (D : SpatialDomain →L[ℝ] E) : Domain →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ SpatialDomain).smulRight v+
    D.comp (ContinuousLinearMap.snd ℝ ℝ SpatialDomain)

theorem joinDerivative_apply (v : E) (D : SpatialDomain →L[ℝ] E) (h : Domain) :
    joinDerivative v D h=h.1 • v+D h.2 := rfl

def slicedJet (s : Set ℝ) (f : Domain → E) (z : Domain) : Jet E :=
  (f z, joinDerivative (derivWithin (fun t => f (t,z.2)) s z.1)
    (fderiv ℝ (fun y => f (z.1,y)) z.2))

theorem slicedJet_time (s : Set ℝ) (f : Domain → E) (z : Domain) :
    (slicedJet s f z).2 timeDirection=derivWithin (fun t => f (t,z.2)) s z.1 := by
  change (1 : ℝ) • derivWithin (fun t => f (t,z.2)) s z.1+
    (fderiv ℝ (fun y => f (z.1,y)) z.2) (0 : SpatialDomain)=_
  simp

theorem slicedJet_space (s : Set ℝ) (f : Domain → E) (z : Domain) (v : Space) :
    (slicedJet s f z).2 (spatialInjection v)=fderiv ℝ (fun y => f (z.1,y)) z.2 (v,0) := by
  simp [slicedJet, joinDerivative, spatialInjection]

theorem slicedJet_angle (s : Set ℝ) (f : Domain → E) (z : Domain) :
    (slicedJet s f z).2 angleDirection=fderiv ℝ (fun y => f (z.1,y)) z.2 (0,1) := by
  simp [slicedJet, joinDerivative, angleDirection]

/-- The time entry is the derivative furnished by the actual interval evolution. -/
theorem slicedJet_time_eq (s : Set ℝ) (f : Domain → E) (z : Domain) (v : E)
    (hs : UniqueDiffWithinAt ℝ s z.1) (ht : HasDerivWithinAt (fun t => f (t,z.2)) v s z.1) :
    (slicedJet s f z).2 timeDirection=v := by
  rw [slicedJet_time, ht.derivWithin hs]

theorem slicedJet_fieldSum (s : Set ℝ) (M : ℕ) (κ : ℝ) (u : ℕ → Domain → E) (z : Domain)
    (hs : UniqueDiffWithinAt ℝ s z.1)
    (ht : ∀ n ≤ M, DifferentiableWithinAt ℝ (fun t => u n (t,z.2)) s z.1)
    (hx : ∀ n ≤ M, DifferentiableAt ℝ (fun y => u n (z.1,y)) z.2) :
    slicedJet s (fieldSum M κ u) z=evaluate M κ (fun n => slicedJet s (u n) z) := by
  have htime := HasDerivWithinAt.fun_sum (u := range (M+1))
    (fun n hn => ((ht n (by have h := mem_range.mp hn; omega)).hasDerivWithinAt).const_smul (κ^n))
  have hspace := HasFDerivAt.fun_sum (u := range (M+1))
    (fun n hn => ((hx n (by have h := mem_range.mp hn; omega)).hasFDerivAt).const_smul (κ^n))
  have hdt : derivWithin (fun t => fieldSum M κ u (t,z.2)) s z.1=
      ∑ n ∈ range (M+1), κ^n • derivWithin (fun t => u n (t,z.2)) s z.1 := htime.derivWithin hs
  have hdx : fderiv ℝ (fun y => fieldSum M κ u (z.1,y)) z.2=
      ∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y => u n (z.1,y)) z.2 := hspace.fderiv
  apply Prod.ext
  · change (∑ n ∈ range (M+1), κ^n • u n z)=
      (AddMonoidHom.fst E (Domain →L[ℝ] E)) (∑ n ∈ range (M+1), κ^n • slicedJet s (u n) z)
    rw [map_sum]
    rfl
  · change joinDerivative _ _=
      (AddMonoidHom.snd E (Domain →L[ℝ] E)) (∑ n ∈ range (M+1), κ^n • slicedJet s (u n) z)
    rw [hdt, hdx, map_sum]
    change joinDerivative
      (∑ n ∈ range (M+1), κ^n • derivWithin (fun t => u n (t,z.2)) s z.1)
      (∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y => u n (z.1,y)) z.2)=
      ∑ n ∈ range (M+1), κ^n • joinDerivative
        (derivWithin (fun t => u n (t,z.2)) s z.1) (fderiv ℝ (fun y => u n (z.1,y)) z.2)
    apply ContinuousLinearMap.ext
    intro h
    simp only [joinDerivative_apply, Finset.smul_sum, _root_.sum_apply,
      smul_apply, smul_smul, sum_add_distrib, smul_add]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [mul_comm]

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! The pressure entry contains only actual space/angle derivatives used by the PDE. -/

noncomputable section

namespace EulerPacketPointJets

open EulerFiniteGrades Finset

/-- The unused time slot is zero: no time derivative of the scalar potential is required. -/
def pressureJet (p : Domain → ℝ) (z : Domain) : ScalarJet :=
  (p z, joinDerivative 0 (fderiv ℝ (fun y => p (z.1,y)) z.2))

theorem pressureJet_space (p : Domain → ℝ) (z : Domain) (v : EulerSmoothLimit.Space) :
    (pressureJet p z).2 (spatialInjection v)=fderiv ℝ (fun y => p (z.1,y)) z.2 (v,0) := by
  simp [pressureJet, joinDerivative, spatialInjection]

theorem pressureJet_angle (p : Domain → ℝ) (z : Domain) :
    (pressureJet p z).2 angleDirection=fderiv ℝ (fun y => p (z.1,y)) z.2 (0,1) := by
  simp [pressureJet, joinDerivative, angleDirection]

theorem pressureJet_fieldSum (M : ℕ) (κ : ℝ) (p : ℕ → Domain → ℝ) (z : Domain)
    (hp : ∀ n ≤ M, DifferentiableAt ℝ (fun y => p n (z.1,y)) z.2) :
    pressureJet (fieldSum M κ p) z=evaluate M κ (fun n => pressureJet (p n) z) := by
  have hspace := HasFDerivAt.fun_sum (u := range (M+1))
    (fun n hn => ((hp n (by have h := mem_range.mp hn; omega)).hasFDerivAt).const_smul (κ^n))
  have hdx : fderiv ℝ (fun y => fieldSum M κ p (z.1,y)) z.2=
      ∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y => p n (z.1,y)) z.2 := hspace.fderiv
  apply Prod.ext
  · change (∑ n ∈ range (M+1), κ^n • p n z)=
      (AddMonoidHom.fst ℝ (Domain →L[ℝ] ℝ)) (∑ n ∈ range (M+1), κ^n • pressureJet (p n) z)
    rw [map_sum]
    rfl
  · change joinDerivative 0 _=
      (AddMonoidHom.snd ℝ (Domain →L[ℝ] ℝ)) (∑ n ∈ range (M+1), κ^n • pressureJet (p n) z)
    rw [hdx, map_sum]
    change joinDerivative 0 (∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y => p n (z.1,y)) z.2)=
      ∑ n ∈ range (M+1), κ^n • joinDerivative 0 (fderiv ℝ (fun y => p n (z.1,y)) z.2)
    apply ContinuousLinearMap.ext
    intro h
    simp only [joinDerivative_apply, smul_zero, zero_add, _root_.sum_apply, smul_apply]

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact residual expansion with genuine derivatives within the prescribed time interval. -/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerFiniteGrades EulerPacketResidual Finset Set

def slicedMomentumResidual (s : Set ℝ) (κ : ℝ) (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : Domain → Space) (p : Domain → ℝ) (z : Domain) : Space :=
  linearPart M (slicedJet s u z)+slowPressure FInv (pressureJet p z)+
    κ⁻¹ • fastPressure m (pressureJet p z)+
    slowAdvection FInv (slicedJet s u z) (slicedJet s u z)+
    κ⁻¹ • fastAdvection m (slicedJet s u z) (slicedJet s u z)

def slicedMomentumGrade (s : Set ℝ) (N : ℕ) (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain) (n : ℕ) : Space :=
  coefficient N (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => slicedJet s (u i) z)
      (fun i => pressureJet (p i) z) n

theorem slicedMomentum_fieldSum_eq (s : Set ℝ) (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain)
    (hs : UniqueDiffWithinAt ℝ s z.1)
    (hut : ∀ i ≤ N, DifferentiableWithinAt ℝ (fun t => u i (t,z.2)) s z.1)
    (hux : ∀ i ≤ N, DifferentiableAt ℝ (fun y => u i (z.1,y)) z.2)
    (hpx : ∀ i ≤ N, DifferentiableAt ℝ (fun y => p i (z.1,y)) z.2)
    (hu0 : slicedJet s (u 0) z=0) (hp0 : fastPressure m (pressureJet (p 0) z)=0) :
    slicedMomentumResidual s κ FInv M m (fieldSum N κ u) (fieldSum N κ p) z=
      evaluate (2*N) κ (slicedMomentumGrade s N FInv M m u p z) := by
  unfold slicedMomentumResidual
  rw [slicedJet_fieldSum s N κ u z hs hut hux, pressureJet_fieldSum N κ p z hpx]
  exact residual_eq_evaluate N κ hκ (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => slicedJet s (u i) z)
      (fun i => pressureJet (p i) z) hu0 hp0

/-- This identity is valid at both endpoints when s=[0,T] and T>0. -/
theorem slicedMomentum_fieldSum_tail (s : Set ℝ) (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain)
    (hs : UniqueDiffWithinAt ℝ s z.1)
    (hut : ∀ i ≤ N+1, DifferentiableWithinAt ℝ (fun t => u i (t,z.2)) s z.1)
    (hux : ∀ i ≤ N+1, DifferentiableAt ℝ (fun y => u i (z.1,y)) z.2)
    (hpx : ∀ i ≤ N+1, DifferentiableAt ℝ (fun y => p i (z.1,y)) z.2)
    (hu0 : slicedJet s (u 0) z=0) (hp0 : fastPressure m (pressureJet (p 0) z)=0)
    (hcancel : ∀ n ≤ N, slicedMomentumGrade s (N+1) FInv M m u p z n=0) :
    slicedMomentumResidual s κ FInv M m (fieldSum (N+1) κ u) (fieldSum (N+1) κ p) z=
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • slicedMomentumGrade s (N+1) FInv M m u p z n := by
  unfold slicedMomentumResidual
  rw [slicedJet_fieldSum s (N+1) κ u z hs hut hux,
    pressureJet_fieldSum (N+1) κ p z hpx]
  exact packet_residual_eq_tail N κ hκ (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => slicedJet s (u i) z)
      (fun i => pressureJet (p i) z) hu0 hp0 hcancel

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! The finite residual convolution is exactly the source's sum over i+j=n. -/

noncomputable section

namespace EulerFiniteGrades

open Finset Finset.HasAntidiagonal

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

theorem bounded_pairs_eq_antidiagonal (M n : ℕ) (hn : n ≤ M) :
    ((range (M+1)) ×ˢ (range (M+1))).filter (fun ij => ij.1+ij.2=n) = antidiagonal n := by
  ext ij
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem convolution_eq_antidiagonal (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ ij ∈ antidiagonal n, B (u ij.1) (v ij.2) := by
  rw [← bounded_pairs_eq_antidiagonal M n hn]
  simp only [sum_filter, sum_product, convolution]

theorem convolution_eq_range (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ i ∈ range (n+1), B (u i) (v (n-i)) := by
  rw [convolution_eq_antidiagonal M n hn]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B (u i) (v j)) n

/-- No coefficient above the target grade enters its slow convolution. -/
theorem convolution_congr_below (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u u' : ℕ → V) (v v' : ℕ → W)
    (hu : ∀ i ≤ n, u i=u' i) (hv : ∀ i ≤ n, v i=v' i) :
    convolution M B u v n = convolution M B u' v' n := by
  rw [convolution_eq_range M n hn, convolution_eq_range M n hn]
  apply sum_congr rfl
  intro i hi
  rw [hu i (by have h := mem_range.mp hi; omega), hv (n-i) (Nat.sub_le n i)]

end EulerFiniteGrades
end
end EulerChunkUnit

section EulerChunkUnit

/-! Which unknown coefficients can enter the slow and fast quadratic terms. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- With zero constant coefficient, the slow grade p depends only on grades below p. -/
theorem convolution_strict_congr (M p : ℕ) (hp : 0 < p) (hMp : p ≤ M)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : ℕ → V) (hu0 : u 0=0)
    (hu : ∀ i < p, u' i=u i) :
    convolution M B u' u' p = convolution M B u u p := by
  rw [convolution_eq_range M p hMp, convolution_eq_range M p hMp]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ p := by have h := mem_range.mp hi; omega
  by_cases hi0 : i=0
  · simp only [hi0, hu 0 hp, hu0, map_zero, LinearMap.zero_apply]
  by_cases hip : i=p
  · simp only [hip, Nat.sub_self, hu 0 hp, hu0, map_zero]
  rw [hu i (by omega), hu (p-i) (by omega)]

/-- The fast grade p has exactly two possible dependencies on the new grade p. -/
theorem convolution_next_delta (M p : ℕ) (hp : 2 ≤ p) (hMp : p+1 ≤ M)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : ℕ → V) (δ : V) (hu0 : u 0=0)
    (hu : ∀ i < p, u' i=u i) (hδ : u' p=u p+δ) :
    convolution M B u' u' (p+1) = convolution M B u u (p+1) +
      B δ (u 1) + B (u 1) δ := by
  rw [convolution_eq_range M (p+1) hMp, convolution_eq_range M (p+1) hMp]
  have hterm : ∀ i ∈ range (p+2),
      B (u' i) (u' (p+1-i)) = B (u i) (u (p+1-i)) +
        (if i=p then B δ (u 1) else 0) + (if i=1 then B (u 1) δ else 0) := by
    intro i hi
    have hi' : i ≤ p+1 := by have h := mem_range.mp hi; omega
    by_cases hi0 : i=0
    · simp [hi0, hu 0 (by omega), hu0, show (0 : ℕ) ≠ p by omega]
    by_cases hiend : i=p+1
    · simp [hiend, hu 0 (by omega), hu0, show p ≠ 0 by omega]
    by_cases hip : i=p
    · simp [hip, hδ, hu 1 (by omega), show p ≠ 1 by omega, map_add,
        LinearMap.add_apply]
    by_cases hi1 : i=1
    · simp [hi1, hδ, hu 1 (by omega), show 1 ≠ p by omega, map_add]
    rw [hu i (by omega), hu (p+1-i) (by omega)]
    simp [hip, hi1]
  calc
    _ = ∑ i ∈ range (p+2),
        (B (u i) (u (p+1-i)) + (if i=p then B δ (u 1) else 0) +
          (if i=1 then B (u 1) δ else 0)) := sum_congr rfl hterm
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib]
      simp only [sum_ite_eq', mem_range, show p < p+2 by omega,
        show 1 < p+2 by omega, ite_true]

end EulerFiniteGrades
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear packet operators have the triangular dependence claimed in (14). -/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerFiniteGrades InnerProductSpace

theorem fastAdvection_tangent_left (m : Space) (J K : VectorJet)
    (hJ : ⟪m, J.1⟫_ℝ=0) : fastAdvection m J K=0 := by
  simp [fastAdvection, hJ]

theorem fastAdvection_angleConstant_right (m : Space) (J K : VectorJet)
    (hK : K.2 angleDirection=0) : fastAdvection m J K=0 := by
  simp [fastAdvection, hK]

def nonlinearGrade (M p : ℕ) (FInv : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → VectorJet) : Space :=
  convolution M (slowAdvection FInv) u u p + convolution M (fastAdvection m) u u (p+1)

/-- Changing the new high coefficient and mean coefficient leaves just the mean-primary interaction. -/
theorem nonlinearGrade_update (M p : ℕ) (hp : 2 ≤ p) (hMp : p+1 ≤ M)
    (FInv : Space →L[ℝ] Space) (m : Space) (u u' : ℕ → VectorJet)
    (A B : VectorJet) (hu0 : u 0=0) (hu : ∀ i < p, u' i=u i)
    (hnew : u' p=u p+(A+B)) (hprimary : ⟪m, (u 1).1⟫_ℝ=0)
    (hA : ⟪m, A.1⟫_ℝ=0) :
    nonlinearGrade M p FInv m u' = nonlinearGrade M p FInv m u + fastAdvection m B (u 1) := by
  unfold nonlinearGrade
  rw [convolution_strict_congr M p (by omega) (by omega) _ u u' hu0 hu,
    convolution_next_delta M p hp hMp _ u u' (A+B) hu0 hu hnew]
  rw [map_add, LinearMap.add_apply,
    fastAdvection_tangent_left m A (u 1) hA,
    fastAdvection_tangent_left m (u 1) (A+B) hprimary]
  simp only [zero_add, add_zero, add_assoc]

/-- The surviving unknown term is literally (m dot B) times the primary angular derivative. -/
theorem nonlinearGrade_update_formula (M p : ℕ) (hp : 2 ≤ p) (hMp : p+1 ≤ M)
    (FInv : Space →L[ℝ] Space) (m : Space) (u u' : ℕ → VectorJet)
    (A B : VectorJet) (hu0 : u 0=0) (hu : ∀ i < p, u' i=u i)
    (hnew : u' p=u p+(A+B)) (hprimary : ⟪m, (u 1).1⟫_ℝ=0)
    (hA : ⟪m, A.1⟫_ℝ=0) :
    nonlinearGrade M p FInv m u' = nonlinearGrade M p FInv m u +
      ⟪m, B.1⟫_ℝ • (u 1).2 angleDirection :=
  nonlinearGrade_update M p hp hMp FInv m u u' A B hu0 hu hnew hprimary hA

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual mean-zero periodic angular primitive

This is an explicit Bochner integral, valid also for a Hilbert-valued angle
curve such as a time-L² pressure coefficient. Periodicity is proved from the
zero integral of the forcing; subtracting the actual mean fixes the constant.
-/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The raw angular primitive, anchored at angle zero. -/
def rawPrimitive (f : ℝ → E) (θ : ℝ) : E := ∫ s in 0..θ, f s

/-- The actual angular primitive with its mean over one period removed. -/
def primitive (P : ℝ) (f : ℝ → E) (θ : ℝ) : E :=
  rawPrimitive f θ - P⁻¹ • (∫ s in 0..P, rawPrimitive f s)

/-- The explicit integral has the actual derivative prescribed by the forcing. -/
theorem rawPrimitive_hasDerivAt (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (rawPrimitive f) (f θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The raw angular primitive is continuous. -/
theorem rawPrimitive_continuous (f : ℝ → E) (hf : Continuous f) : Continuous (rawPrimitive f) :=
  (show Differentiable ℝ (rawPrimitive f) from
    fun θ => (rawPrimitive_hasDerivAt f hf θ).differentiableAt).continuous

/-- Removing the mean does not change the actual angular derivative. -/
theorem primitive_hasDerivAt (P : ℝ) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (primitive P f) (f θ) θ :=
  (rawPrimitive_hasDerivAt f hf θ).sub_const _

/-- The normalized angular primitive is continuous. -/
theorem primitive_continuous (P : ℝ) (f : ℝ → E) (hf : Continuous f) :
    Continuous (primitive P f) :=
  (rawPrimitive_continuous f hf).sub continuous_const

omit [CompleteSpace E] in
/-- Zero angular mean of the forcing makes the raw integral periodic. -/
theorem rawPrimitive_periodic (P : ℝ) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) :
    Function.Periodic (rawPrimitive f) P := by
  intro θ
  unfold rawPrimitive
  rw [hper.intervalIntegral_add_eq_add 0 θ (fun a b => hf.intervalIntegrable a b),
    zero_add, hmean, add_zero]

omit [CompleteSpace E] in
/-- The normalized angular primitive is genuinely periodic. -/
theorem primitive_periodic (P : ℝ) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) :
    Function.Periodic (primitive P f) P := by
  intro θ
  simp only [primitive, rawPrimitive_periodic P f hf hper hmean θ]

/-- The normalization gives exactly zero integral over one angular period. -/
theorem primitive_mean_zero (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f) :
    (∫ θ in 0..P, primitive P f θ) = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_sub ((rawPrimitive_continuous f hf).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_smul,
    mul_inv_cancel₀ hP, one_smul, sub_self]

/-- The zero-mean angular primitive is unique among genuine differentiable primitives. -/
theorem primitive_unique (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (g : ℝ → E) (hg : ∀ θ, HasDerivAt g (f θ) θ)
    (hmean : ∫ θ in 0..P, g θ = 0) : g = primitive P f := by
  let d := fun θ => g θ - primitive P f θ
  have hd : ∀ θ, HasDerivAt d 0 θ := by
    intro θ
    change HasDerivAt (g - primitive P f) 0 θ
    simpa only [sub_self] using (hg θ).sub (primitive_hasDerivAt P f hf θ)
  have hconst : ∀ θ, d θ = d 0 :=
    fun θ => is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) θ 0
  have hdmean : (∫ θ in 0..P, d θ) = 0 := by
    change (∫ θ in 0..P, g θ - primitive P f θ) = 0
    rw [intervalIntegral.integral_sub
      ((show Continuous g from (show Differentiable ℝ g from fun x => (hg x).differentiableAt).continuous).intervalIntegrable _ _)
      ((primitive_continuous P f hf).intervalIntegrable _ _), hmean,
      primitive_mean_zero P hP f hf, sub_self]
  have hz : d 0 = 0 := by
    have hi : (∫ θ in 0..P, d θ) = P • d 0 := by
      simp only [hconst, intervalIntegral.integral_const, sub_zero]
    rw [hi] at hdmean
    exact (smul_eq_zero.mp hdmean).resolve_left hP
  funext θ
  exact sub_eq_zero.mp ((hconst θ).trans hz)

end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The mean of a genuine derivative of a periodic field is zero. -/

noncomputable section

namespace EulerPeriodicDerivativeMean

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_derivative_eq_zero (P : ℝ) (f f' : ℝ → E)
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : Function.Periodic f P) : (∫ θ in 0..P, f' θ)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf θ)
    (hf'.intervalIntegrable 0 P)]
  simpa only [zero_add] using sub_eq_zero.mpr (hper 0)

/-- A coefficient independent of angle cannot change this zero-mean conclusion. -/
theorem integral_constant_smul_derivative_eq_zero (P c : ℝ) (f f' : ℝ → E)
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : Function.Periodic f P) : (∫ θ in 0..P, c • f' θ)=0 := by
  rw [intervalIntegral.integral_smul, integral_derivative_eq_zero P f f' hf hf' hper,
    smul_zero]

end EulerPeriodicDerivativeMean
end
end EulerChunkUnit

section EulerChunkUnit

/-! The known forcing at a recursive grade uses only previously constructed coefficients. -/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerFiniteGrades InnerProductSpace

def history (p : ℕ) (u : ℕ → VectorJet) (previousCorrector : VectorJet) (i : ℕ) : VectorJet :=
  if i<p then u i else if i=p then previousCorrector else 0

/-- No unspecified coefficient at or above p enters the known part. -/
theorem history_congr (p : ℕ) (u v : ℕ → VectorJet) (c : VectorJet)
    (huv : ∀ i<p, u i=v i) : history p u c=history p v c := by
  funext i
  by_cases hi : i<p
  · simp only [history, hi, ite_true, huv i hi]
  · simp only [history, hi, ite_false]

/-- The only new nonlinear term is the mean coefficient against the primary angular derivative. -/
theorem nonlinearGrade_eq_history (M p : ℕ) (hp : 2 ≤ p) (hMp : p+1 ≤ M)
    (FInv : Space →L[ℝ] Space) (m : Space) (u : ℕ → VectorJet)
    (A B c : VectorJet) (hu0 : u 0=0) (hnew : u p=c+(A+B))
    (hprimary : ⟪m,(u 1).1⟫_ℝ=0) (hA : ⟪m,A.1⟫_ℝ=0) :
    nonlinearGrade M p FInv m u = nonlinearGrade M p FInv m (history p u c)+
      fastAdvection m B (u 1) := by
  have h0 : history p u c 0=0 := by simp [history, show 0<p by omega, hu0]
  have h1 : history p u c 1=u 1 := by simp [history, show 1<p by omega]
  have hsame : ∀ i<p, u i=history p u c i := by
    intro i hi
    simp [history, hi]
  have hnew' : u p=history p u c p+(A+B) := by simpa [history] using hnew
  simpa only [h1] using nonlinearGrade_update M p hp hMp FInv m (history p u c) u A B
    h0 hsame hnew' (by simpa only [h1] using hprimary) hA

/-- The unknown mean-primary interaction has exactly zero angular mean. -/
theorem mean_primary_interaction_zero (P : ℝ) (m B : Space) (A Aθ : ℝ → Space)
    (hA : ∀ θ, HasDerivAt A (Aθ θ) θ) (hAθ : Continuous Aθ)
    (hper : Function.Periodic A P) :
    (∫ θ in 0..P, ⟪m,B⟫_ℝ • Aθ θ)=0 :=
  EulerPeriodicDerivativeMean.integral_constant_smul_derivative_eq_zero P ⟪m,B⟫_ℝ
    A Aθ hA hAθ hper

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The well-founded profile recursion in (14), on literal time/space/angle fields.
Every new mean is computed before the new high coefficient.  The supplied
linear inverse maps are the interface to the analytic source constructions;
this file proves the recursion and its dependence only on earlier grades.
-/

noncomputable section

namespace EulerPacketProfileRecursion

open EulerSmoothLimit EulerPacketPointJets Set

abbrev VectorField := Domain → Space
abbrev ScalarField := Domain → ℝ

structure Profile where
  high : VectorField
  mean : VectorField
  corrector : VectorField
  highPressure : ScalarField
  meanPressure : ScalarField

instance : Zero Profile := ⟨⟨0,0,0,0,0⟩⟩

structure Operators where
  interval : Set ℝ
  period : ℝ
  inverseFrame : Domain → Space →L[ℝ] Space
  strain : Domain → Space →L[ℝ] Space
  normal : VectorField
  meanSolve : VectorField → VectorField × ScalarField
  highSolve : VectorField → VectorField × ScalarField
  curlCorrector : VectorField → VectorField

/-- Literal angular averaging at each time and spatial label. -/
def angleMean (P : ℝ) (f : VectorField) : VectorField :=
  fun z => P⁻¹ • ∫ θ in 0..P, f (z.1,(z.2.1,θ))

/-- The stored coefficients determine the jets of V_i=A_i+B_i+C_{i-1}. -/
def velocityJet (s : Set ℝ) (a : ℕ → Profile) (z : Domain) (i : ℕ) : VectorJet :=
  if i=0 then 0 else slicedJet s (a i).high z+slicedJet s (a i).mean z+
    slicedJet s (a (i-1)).corrector z

def knownJets (O : Operators) (p : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → VectorJet :=
  history p (velocityJet O.interval a z) (slicedJet O.interval (a (p-1)).corrector z)

/-- All terms of the grade-p forcing that are already determined. -/
def knownForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z => -(linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)+
    slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)+
    nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z))

def meanForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  angleMean O.period (knownForce O p a)

def meanResult (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField × ScalarField :=
  O.meanSolve (meanForce O p a)

/-- The sole new mean-primary interaction is added after solving the mean. -/
def highForce (O : Operators) (p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z => knownForce O p a z-meanForce O p a z-
    fastAdvection (O.normal z) (slicedJet O.interval (meanResult O p a).1 z)
      (slicedJet O.interval (a 1).high z)

def step (O : Operators) (p : ℕ) (a : ℕ → Profile) : Profile :=
  let b := meanResult O p a
  let h := O.highSolve (highForce O p a)
  ⟨h.1,b.1,O.curlCorrector h.1,h.2,b.2⟩

theorem velocityJet_congr (s : Set ℝ) (p : ℕ) (a b : ℕ → Profile)
    (h : ∀ i<p, a i=b i) (z : Domain) (i : ℕ) (hi : i<p) :
    velocityJet s a z i=velocityJet s b z i := by
  by_cases hz : i=0
  · simp only [velocityJet, hz, ite_true]
  · simp only [velocityJet, hz, ite_false, h i hi, h (i-1) (by omega)]

theorem knownJets_congr (O : Operators) (p : ℕ) (hp : 1 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i<p, a i=b i) (z : Domain) : knownJets O p a z=knownJets O p b z := by
  unfold knownJets
  rw [h (p-1) (by omega)]
  exact history_congr p _ _ _ (fun i hi => velocityJet_congr O.interval p a b h z i hi)

theorem knownForce_congr (O : Operators) (p : ℕ) (hp : 1 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i<p, a i=b i) : knownForce O p a=knownForce O p b := by
  funext z
  unfold knownForce
  rw [h (p-1) (by omega), knownJets_congr O p hp a b h z]

/-- At p≥2 the complete new profile depends only on the strict prefix. -/
theorem step_congr (O : Operators) (p : ℕ) (hp : 2 ≤ p) (a b : ℕ → Profile)
    (h : ∀ i<p, a i=b i) : step O p a=step O p b := by
  have hf := knownForce_congr O p (by omega) a b h
  have h₁ := h 1 (by omega)
  have hh : highForce O p a=highForce O p b := by
    funext z
    simp only [highForce, meanResult, meanForce, hf, h₁]
  simp only [step, meanResult, meanForce, hf, hh]

def recursionStep (O : Operators) (primary : Profile) (p : ℕ)
    (a : (i : ℕ) → i<p → Profile) : Profile :=
  if p=0 then 0 else if p=1 then primary else
    step O p (fun i => if hi : i<p then a i hi else 0)

/-- All finite profile families are restrictions of this one well-founded sequence. -/
def profiles (O : Operators) (primary : Profile) : ℕ → Profile :=
  Nat.strongRec (recursionStep O primary)

theorem profiles_unfold (O : Operators) (primary : Profile) (p : ℕ) :
    profiles O primary p=recursionStep O primary p (fun i _ => profiles O primary i) :=
  Nat.strongRec_eq (recursionStep O primary) p

@[simp] theorem profiles_zero (O : Operators) (primary : Profile) : profiles O primary 0=0 := by
  rw [profiles_unfold]
  simp only [recursionStep, ite_true]

@[simp] theorem profiles_one (O : Operators) (primary : Profile) : profiles O primary 1=primary := by
  rw [profiles_unfold]
  simp only [recursionStep, one_ne_zero, ite_false, ite_true]

/-- This is an actual recursive construction, not an existence assumption on profiles. -/
theorem profiles_step (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    profiles O primary p=step O p (profiles O primary) := by
  rw [profiles_unfold]
  simp only [recursionStep, show p ≠ 0 by omega, show p ≠ 1 by omega, ite_false]
  apply step_congr O p hp
  intro i hi
  simp only [dif_pos hi]

theorem profiles_mean (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    (profiles O primary p).mean=(meanResult O p (profiles O primary)).1 := by
  rw [profiles_step O primary p hp]
  rfl

theorem profiles_high (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    (profiles O primary p).high=(O.highSolve (highForce O p (profiles O primary))).1 := by
  rw [profiles_step O primary p hp]
  rfl

theorem profiles_corrector (O : Operators) (primary : Profile) (p : ℕ) (hp : 2 ≤ p) :
    (profiles O primary p).corrector=O.curlCorrector (profiles O primary p).high := by
  rw [profiles_step O primary p hp]
  rfl

end EulerPacketProfileRecursion
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual cylinder-path witnesses for raw packet fields

These records contain a genuine continuous L² path, its true smooth mixed
translation orbit, and equality with the raw field on the time interval.
Time derivatives are an actual L² evolution identity, stated separately.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport
  EulerLiftedWeakDerivative EulerPacketPointJets EulerPacketProfileRecursion EulerVolterraConvolution
open scoped ContDiff

structure Field (P T : ℝ) [Fact (0 < P)] (raw : VectorField) where
  path : C(Icc (0 : ℝ) T,LiftL2 P)
  orbit : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a path)
  raw_eq : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t,(x,θ)) = pointField P path orbit t (x,(θ : AddCircle P))

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

/-- The derivative witness is an actual within-interval derivative in the Hilbert L² space. -/
def TimeDerivative (hT : 0 ≤ T) (G : Field P T raw) (H : Field P T raw_t) : Prop :=
  ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT G.path)
    (H.path t) (Icc (0 : ℝ) T) t

namespace Field

variable (G : Field P T raw)

include G in
theorem raw_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => raw (t,y)) := by
  have he : (fun y : Space × ℝ => raw (t,y)) =
      fun y : LiftTangent => pointField P G.path G.orbit t (y.1,(y.2 : AddCircle P)) :=
    funext (fun y => G.raw_eq t y.1 y.2)
  rw [he]
  exact coverField_contDiff P _ (pointField_smooth P G.path G.orbit t)

theorem raw_fderiv (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    fderiv ℝ (fun y : Space × ℝ => raw (t,y)) (x,θ) =
      fieldFDeriv P (pointField P G.path G.orbit t) (x,(θ : AddCircle P)) := by
  have he : (fun y : Space × ℝ => raw (t,y)) =
      fun y : LiftTangent => pointField P G.path G.orbit t (y.1,(y.2 : AddCircle P)) :=
    funext (fun y => G.raw_eq t y.1 y.2)
  rw [he,coverField_fderiv]

theorem slicedJet_spatial (s : Set ℝ) (t : Icc (0 : ℝ) T) (x v : Space) (θ : ℝ) :
    (slicedJet s raw (t,(x,θ))).2 (spatialInjection v) =
      fieldFDeriv P (pointField P G.path G.orbit t) (x,(θ : AddCircle P)) (v,0) := by
  rw [slicedJet_space,G.raw_fderiv]

theorem slicedJet_angular (s : Set ℝ) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    (slicedJet s raw (t,(x,θ))).2 angleDirection =
      fieldFDeriv P (pointField P G.path G.orbit t) (x,(θ : AddCircle P)) (0,1) := by
  rw [slicedJet_angle,G.raw_fderiv]

theorem raw_hasDerivWithinAt (hT : 0 ≤ T) (H : Field P T raw_t)
    (h : TimeDerivative hT G H) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun r => raw (r,(x,θ))) (raw_t (t,(x,θ))) (Icc (0 : ℝ) T) t := by
  have hd := pointField_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit h t
    (x,(θ : AddCircle P))
  rw [← H.raw_eq t x θ] at hd
  apply hd.congr_of_mem _ t.property
  intro r hr
  simpa only [projIcc_of_mem hT hr] using G.raw_eq ⟨r,hr⟩ x θ

theorem slicedJet_temporal (hT : 0 < T) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) T) raw (t,(x,θ))).2 timeDirection = raw_t (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc hT) _ t.property)
    (G.raw_hasDerivWithinAt hT.le H h t x θ)

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit


