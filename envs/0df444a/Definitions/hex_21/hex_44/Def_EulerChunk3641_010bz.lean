-- Prove2me | Definitions.hex_21.hex_44.Def_EulerChunk3641_010bz
-- name    : EulerChunk3641_010bz
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T15:51:42.394611+00:00
-- url     : https://prove2.me/theorems/2144522e-2d49-537a-8bbd-ce96a77832cd
-- title:
--   Euler blowup chunk 010bz (#3641)
-- statement:
--   Chunk 010bz of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

import Definitions.hex_ee.hex_91.Def_EulerChunk3641_010a
section EulerChunkUnit

/-!
# Actual coefficient bounds for the transverse forward equation

The Gram inverse is genuinely constructed and differentiated. Its one fixed
factorial shift is absorbed into a coefficient radius enlargement. The source
generator and projected forcing coefficients then have shift-zero bounds by
actual composition, with explicit polynomial amplitudes.
-/

noncomputable section


namespace EulerTransverseForwardCoefficientGevrey

open Set ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus
  EulerContinuousPathCalculus EulerContinuousPathComposition EulerContinuousGramPath
  EulerContinuousGramGevrey EulerTimeLpGramGevrey EulerTransverseGramPath
  EulerTransverseForwardInverse EulerTransverseForwardRegularity
open scoped ContDiff

theorem inverseRadius_bounds (c C Rc R : ℝ) (hc : 0 < c) (hRc : 0 ≤ Rc)
    (hR : 2*gramCost c C 1*(Rc+1) ≤ R) : 0 ≤ R ∧ Rc ≤ 4*R := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcost : 1 ≤ gramCost c C 1 := by
    unfold gramCost
    nlinarith [sq_nonneg C]
  have hp : 0 ≤ (gramCost c C 1-1)*(Rc+1) :=
    mul_nonneg (sub_nonneg.mpr hcost) (by linarith)
  constructor <;> nlinarith

variable {P V E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T,V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)

private local instance : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,V →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,V →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] V) := inferInstance

include hQr hRc hC₀ hRi hbQ in
/-- The genuine inverse becomes a shift-zero coefficient at radius `4 Ri`. -/
theorem inversePath_coefficient_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramInversePath T (Q y) c hc (hQ y)) x‖ ≤
      Ri*majorant (4*Ri) 0 n := by
  exact (inversePath_gevrey T Q c hc hQ hQr Rc C₀ hRc hC₀ hbQ Ri hRi n x).trans
    (majorant_one_le_radius_four Ri (inverseRadius_bounds c C₀ Rc Ri hc hRc hRi).1 n)

include hQr hRc hC₀ hRi hbQ in
/-- The actual left inverse `K⁻¹ Q*` has a polynomial multiplier amplitude. -/
theorem frameLeftInversePath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) x‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant (4*Ri) 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₀)
  have hbAdj := EulerContinuousPathComposition.adjoint_bound Q hQr (4*Ri) C₀ hrad hC₀ 0 hbQ'
  have h := compose_bound (fun y => gramInversePath T (Q y) c hc (hQ y))
    (fun y => adjointMap (Q y)) (gramInversePath_contDiff T c hc Q hQ hQr)
    (contDiff_adjoint Q hQr) (4*Ri) Ri C₀ hrad hi hC₀ 0 0
    (inversePath_coefficient_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbAdj n x
  simp only [Nat.add_zero] at h
  convert h using 1
  all_goals rfl

include hQr hQ₁r hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The ordinary generator in (12) has actual shift-zero coefficient bounds. -/
theorem generator_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => generator T (Q y) (Q₁ y) c hc (hQ y)) x‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ₁' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁*majorant (4*Ri) 0 j :=
    (hbQ₁ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₁)
  let S := fun y => compose (frameLeftInversePath T (Q y) c hc (hQ y)) (Q₁ y)
  have hSr : ContDiff ℝ ∞ S := contDiff_compose _ Q₁
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hQ₁r
  have hSb : ‖iteratedFDeriv ℝ n S x‖ ≤ (3*(3*Ri*C₀)*C₁)*majorant (4*Ri) 0 n := by
    exact compose_bound (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) Q₁
      (frameLeftInversePath_contDiff T Q c hc hQ hQr) hQ₁r (4*Ri) (3*Ri*C₀) C₁
      hrad (by positivity) hC₁ 0 0
      (frameLeftInversePath_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbQ₁' n x
  change ‖iteratedFDeriv ℝ n (fun y => (-2 : ℝ) • S y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hSr.contDiffAt.of_le ENat.LEInfty.out), norm_smul]
  norm_num only [norm_neg, Real.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hSb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

include hQr hRc hC₀ hRi hbQ in
/-- Multiplication by the actual projected-forcing coefficient preserves the
input factorial shift, with a polynomial amplitude. -/
theorem projected_forcing_bound (f : P → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ ∞ f)
    (R D : ℝ) (hR : 4*Ri ≤ R) (hD : 0 ≤ D) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => forcingOperator T (Q y) c hc (hQ y) (f y)) x‖ ≤
      (9*Ri*C₀*D)*majorant R d n := by
  have hi := (inverseRadius_bounds c C₀ Rc Ri hc hRc hRi).1
  have hrad : 0 ≤ 4*Ri := by positivity
  have hR0 : 0 ≤ R := hrad.trans hR
  have hbL (j : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ j (fun z => frameLeftInversePath T (Q z) c hc (hQ z)) y‖ ≤
        (3*Ri*C₀)*majorant R 0 j :=
    (frameLeftInversePath_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ j y).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) R hrad hR 0 j) (by positivity))
  have h := apply_bound (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) f
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hf R (3*Ri*C₀) D hR0 (by positivity) hD 0 d hbL hbf n x
  have he : 3*(3*Ri*C₀)*D = 9*Ri*C₀*D := by ring
  simp only [Nat.zero_add, he] at h
  convert h using 1
  all_goals rfl

end EulerTransverseForwardCoefficientGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual source forward generator in uniform space-time coefficient norm

The Gram inverse is constructed in the bounded-field Banach algebra. This
produces the literal source coefficient -2(Q*Q)⁻¹Q*Q₁ and the projected-forcing
coefficient (Q*Q)⁻¹Q*. Spatial translation covariance and coefficient estimates
are proved for these actual fields.
-/

noncomputable section

namespace EulerBoundedFieldForwardGenerator

open Set ContinuousLinearMap EulerBoundedFieldCalculus EulerBoundedFieldGramInverse
  EulerTransverseGramInverse EulerOperatorGevreyCalculus EulerGevrey EulerTimeLpGramGevrey
  EulerTransverseForwardCoefficientGevrey EulerSmoothLimit EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable {α K U E : Type*} [TopologicalSpace α] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual projected-forcing coefficient field. -/
def leftInversePath (c : ℝ) (hc : 0 < c) (Q : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) : C(K,α →ᵇ E →L[ℝ] U) :=
  pathCompositionMap (inversePath c hc Q hQ) (pathAdjointMap Q)

/-- The actual ordinary coefficient in source equation (12). -/
def generatorPath (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) : C(K,α →ᵇ U →L[ℝ] U) :=
  (-2 : ℝ) • pathCompositionMap (leftInversePath c hc Q hQ) Q₁

@[simp] theorem leftInversePath_apply (c : ℝ) (hc : 0 < c) (Q : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) (t : K) (x : α) :
    leftInversePath c hc Q hQ t x = (gramInverse (Q t x) c hc (hQ t x)).comp (Q t x).adjoint := rfl

@[simp] theorem generatorPath_apply (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) (t : K) (x : α) :
    generatorPath c hc Q Q₁ hQ t x =
      (-2 : ℝ) • (gramInverse (Q t x) c hc (hQ t x)).comp ((Q t x).adjoint.comp (Q₁ t x)) := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Genuine parameter regularity of the actual projected-forcing coefficient. -/
theorem leftInversePath_contDiff (c : ℝ) (hc : 0 < c) (Q : P → C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2) {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) :
    ContDiff ℝ n (fun y => leftInversePath c hc (Q y) (hQ y)) :=
  pathComposition_contDiff _ _ (inversePath_contDiff c hc Q hQ hQr) ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr)

/-- Genuine parameter regularity of the actual source generator. -/
theorem generatorPath_contDiff (c : ℝ) (hc : 0 < c) (Q Q₁ : P → C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2) {n : ℕ∞ω}
    (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun y => generatorPath c hc (Q y) (Q₁ y) (hQ y)) :=
  (pathComposition_contDiff _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r).const_smul (-2 : ℝ)

variable (Q Q₁ : P → C(K,α →ᵇ U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)

include hQr hRc hC₀ hRi hbQ in
/-- The projected-forcing coefficient has a polynomial shift-zero amplitude. -/
theorem leftInversePath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => leftInversePath c hc (Q y) (hQ y)) x‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant (4*Ri) 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₀)
  have hbAdj := contraction_bound (pathAdjointMap (α := α) (K := K) (U := U) (E := E))
    pathAdjointMap_norm Q hQr (4*Ri) C₀ hrad hC₀ 0 hbQ'
  exact pathComposition_bound (fun y => inversePath c hc (Q y) (hQ y))
    (fun y => pathAdjointMap (Q y)) (inversePath_contDiff c hc Q hQ hQr)
    ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr) (4*Ri) Ri C₀ hrad hi hC₀ 0 0
    (EulerBoundedFieldGramInverse.inversePath_coefficient_bound Q c hc hQ hQr Rc C₀ hRc hC₀ hbQ Ri hi hRi)
    hbAdj n x

include hQr hQ₁r hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The literal generator in (12) satisfies the source's polynomial coefficient bound. -/
theorem generatorPath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => generatorPath c hc (Q y) (Q₁ y) (hQ y)) x‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ₁' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁*majorant (4*Ri) 0 j :=
    (hbQ₁ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₁)
  let A := fun y => pathCompositionMap (leftInversePath c hc (Q y) (hQ y)) (Q₁ y)
  have hAr : ContDiff ℝ ∞ A := pathComposition_contDiff _ Q₁
    (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
  have hAb : ‖iteratedFDeriv ℝ n A x‖ ≤ (3*(3*Ri*C₀)*C₁)*majorant (4*Ri) 0 n :=
    pathComposition_bound _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
      (4*Ri) (3*Ri*C₀) C₁ hrad (by positivity) hC₁ 0 0
      (leftInversePath_bound Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbQ₁' n x
  change ‖iteratedFDeriv ℝ n (fun y => (-2 : ℝ) • A y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hAr.contDiffAt.of_le ENat.LEInfty.out),norm_smul]
  norm_num only [norm_neg,Real.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hAb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end EulerBoundedFieldForwardGenerator
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual source forward coefficient and its translated factorial bounds

The input consists of the source frame fields and their genuine uniform jets.
The generator itself is constructed by the bounded-field Gram inverse. Its
spatial translation family is identified pointwise and estimated in the actual
uniform time-space norm.
-/

noncomputable section

namespace EulerSourceForwardCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerBoundedFieldForwardGenerator
  EulerTransverseGramInverse EulerGevrey EulerTimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable {K U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (Q Q₁ : SmoothCoefficientPath K (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual bounded continuous source generator. -/
def sourceGenerator : C(K,Space →ᵇ U →L[ℝ] U) := generatorPath c hc Q.field Q₁.field hQ

/-- The actual bounded continuous projected-forcing coefficient. -/
def sourceForcing : C(K,Space →ᵇ E →L[ℝ] U) := leftInversePath c hc Q.field hQ

include hQ in
omit [CompleteSpace U] [CompleteSpace E] in
/-- Source lower bounds hold at every translated label. -/
theorem translated_lower (a : Space) (t : K) (x : Space) (v : U) :
    c*‖v‖^2 ≤ ‖translateCoefficientPath Q.field a t x v‖^2 := hQ t (x+a) v

/-- This is an equality of actual fields, not a chosen translated inverse. -/
theorem sourceGenerator_translated (a : Space) :
    generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
      (translated_lower Q c hQ a) = translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) a := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem sourceForcing_translated (a : Space) :
    leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) =
      translateCoefficientPath (sourceForcing Q c hc hQ) a := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

/-- The actual generator's translated family is genuinely smooth in the uniform time-space norm. -/
theorem sourceGenerator_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a => generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) := funext (fun a => (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_contDiff c hc (translateCoefficientPath Q.field) (translateCoefficientPath Q₁.field)
    (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff

theorem sourceForcing_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceForcing Q c hc hQ)) := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a => leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a => (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_contDiff c hc (translateCoefficientPath Q.field) (translated_lower Q c hQ)
    Q.translation_contDiff

variable (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)

include hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The constructed source generator has a polynomial shift-zero coefficient bound. -/
theorem sourceGenerator_translation_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) a‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a => generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) := funext (fun a => (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_bound (translateCoefficientPath Q.field) (translateCoefficientPath Q₁.field)
    c hc (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff
    Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi
    (fun j x => Q.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x)
    (fun j x => Q₁.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (hbQ₁ j) x) n a

include hRc hC₀ hRi hbQ in
/-- The actual projected-forcing coefficient has the corresponding polynomial bound. -/
theorem sourceForcing_translation_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceForcing Q c hc hQ)) a‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a => leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a => (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_bound (translateCoefficientPath Q.field) c hc (translated_lower Q c hQ)
    Q.translation_contDiff Rc C₀ Ri hRc hC₀ hRi
    (fun j x => Q.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x) n a

end EulerSourceForwardCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual profile normalization of continuous time paths

A positive scalar time profile gives inverse bounded linear scaling maps.
The norm of a normalized path is bounded directly by its profile estimate;
no quotient of the maximum and minimum profile enters that estimate.
-/

noncomputable section


namespace EulerContinuousTimeWeight

open Set ContinuousLinearMap EulerContinuousTimeIntegral

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by the literal scalar profile. -/
def weight (g : C(K,ℝ)) : C(K,E) →L[ℝ] C(K,E) :=
  multiplier ⟨fun t => g t • ContinuousLinearMap.id ℝ E,
    g.continuous.smul continuous_const⟩

@[simp] theorem weight_apply (g : C(K,ℝ)) (f : C(K,E)) (t : K) :
    weight g f t = g t • f t := rfl

/-- The reciprocal of a positive continuous profile is an actual continuous path. -/
def reciprocal (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : C(K,ℝ) :=
  ⟨fun t => (g t)⁻¹, g.continuous.inv₀ (fun t => (hg t).ne')⟩

/-- Profile division as a genuine bounded linear map. -/
def normalize (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : C(K,E) →L[ℝ] C(K,E) :=
  weight (reciprocal g hg)

@[simp] theorem normalize_apply (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) (t : K) :
    normalize g hg f t = (g t)⁻¹ • f t := rfl

/-- Weighting and normalization are actual inverse operators. -/
theorem normalize_weight (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) :
    normalize g hg (weight g f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, inv_mul_cancel₀ (hg t).ne', one_smul]

/-- Normalization and weighting are inverse in the other order too. -/
theorem weight_normalize (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) :
    weight g (normalize g hg f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, mul_inv_cancel₀ (hg t).ne', one_smul]

/-- Literal pointwise control of a weighted path, with no profile extremum. -/
theorem weight_pointwise_bound (g : C(K,ℝ)) (hg : ∀ t, 0 ≤ g t) (f : C(K,E)) (t : K) :
    ‖weight g f t‖ ≤ g t * ‖f‖ := by
  rw [weight_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg t)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (hg t)

/-- A pointwise profile bound gives the normalized uniform norm directly. -/
theorem normalize_norm_le (g : C(K,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(K,E)) (D : ℝ) (hD : 0 ≤ D) (hf : ∀ t, ‖f t‖ ≤ D*g t) :
    ‖normalize g hg f‖ ≤ D := by
  apply (ContinuousMap.norm_le _ hD).2
  intro t
  rw [normalize_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg t))]
  calc
    _ ≤ (g t)⁻¹ * (D*g t) := mul_le_mul_of_nonneg_left (hf t) (inv_nonneg.mpr (hg t).le)
    _ = D := by field_simp [(hg t).ne']

/-- Scalar normalization commutes with every coefficient multiplier. -/
theorem normalize_multiplier (g : C(K,ℝ)) (hg : ∀ t, 0 < g t)
    (A : C(K,E →L[ℝ] E)) (f : C(K,E)) :
    normalize g hg (multiplier A f) = multiplier A (normalize g hg f) := by
  ext t
  simp only [normalize_apply, multiplier_apply, map_smul]

/-- Scalar weighting commutes with every coefficient multiplier. -/
theorem weight_multiplier (g : C(K,ℝ)) (A : C(K,E →L[ℝ] E)) (f : C(K,E)) :
    weight g (multiplier A f) = multiplier A (weight g f) := by
  ext t
  simp only [weight_apply, multiplier_apply, map_smul]

end EulerContinuousTimeWeight
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Duhamel operators in the source's time profile

The bounded Green operator in the normalized continuous-path space inherits
its constant directly from the relative homogeneous propagator bound. The
frozen-coefficient identity is exact and will be differentiated for quantitative
parameter estimates; no norm of the weighted primitive is used.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerVolterraConvolution EulerContinuousTimeIntegral
  EulerContinuousTimeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

/-- The actual homogeneous data map, normalized by the profile. -/
def weightedInitial : E →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (normalize g hg).comp U.initialOperator

/-- The actual Green map for forcing measured in the source profile. -/
def weightedForcing : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (normalize g hg).comp (U.forcingOperator.comp (weight g))

omit [CompleteSpace E] in
/-- The initial-data norm uses just the relative propagator constant. -/
theorem weightedInitial_norm (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s) :
    ‖U.weightedInitial g hg‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro a₀
  apply normalize_norm_le g hg (U.initialOperator a₀) (C*‖a₀‖) (mul_nonneg hC (norm_nonneg a₀))
  intro t
  exact (U.initialOperator_profile_bound a₀ g hg₀ C hU t).trans_eq (by ring)

/-- The Green-operator norm is interval length times the relative propagator
constant. Neither the maximum nor minimum of the profile appears. -/
theorem weightedForcing_norm (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s) :
    ‖U.weightedForcing g hg‖ ≤ C*T := by
  apply opNorm_le_bound _ (mul_nonneg hC hT)
  intro f
  apply normalize_norm_le g hg (U.forcingOperator (weight g f)) (C*T*‖f‖)
    (mul_nonneg (mul_nonneg hC hT) (norm_nonneg f))
  intro t
  have hp := U.forcingOperator_profile_bound (weight g f) g hg hg₀ C ‖f‖ hC hU
    (fun s => (weight_pointwise_bound g (fun s => (hg s).le) f s).trans_eq (mul_comm _ _)) t
  have ht := mul_le_mul_of_nonneg_right t.property.2
    (mul_nonneg (mul_nonneg hC (hg t).le) (norm_nonneg f))
  nlinarith

/-- The normalized constructed path, with normalized forcing as input. -/
def weightedSolution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) : C(Icc (0 : ℝ) T,E) :=
  normalize g hg (U.solution (weight g f) a₀)

/-- The normalized solution is still exactly the two actual data maps. -/
theorem weightedSolution_eq (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.weightedSolution g hg f a₀ = U.weightedInitial g hg a₀ + U.weightedForcing g hg f := by
  unfold weightedSolution
  rw [U.solution_eq_operators, map_add]
  rfl

variable {D : C(Icc (0 : ℝ) T,E →L[ℝ] E)} (V : Evolution T hT D)

/-- Freezing the coefficient is an actual identity of constructed solutions. -/
theorem frozen_solution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.solution f a₀ = U.initialOperator a₀ +
      U.forcingOperator (f + multiplier (D-B) (V.solution f a₀)) := by
  rw [← U.solution_eq_operators]
  ext t
  apply U.solution_unique _ a₀ (V.solutionReal f a₀) _ (V.solution_initial f a₀) t
  intro s
  have hd := V.solution_derivative f a₀ s
  convert hd using 1
  change B s (V.solution f a₀ s) +
    (f s + (D s-B s) (V.solution f a₀ s)) = D s (V.solution f a₀ s) + f s
  rw [sub_apply]
  abel

/-- The exact frozen identity in the fixed profile-normalized path space. -/
theorem weighted_frozen_solution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.weightedSolution g hg f a₀ = U.weightedInitial g hg a₀ +
      U.weightedForcing g hg (f + multiplier (D-B) (V.weightedSolution g hg f a₀)) := by
  have he := U.frozen_solution V (weight g f) a₀
  have hw : weight g (f + multiplier (D-B) (V.weightedSolution g hg f a₀)) =
      weight g f + multiplier (D-B) (V.solution (weight g f) a₀) := by
    rw [map_add, weight_multiplier]
    change _ + multiplier (D-B) (weight g (normalize g hg (V.solution (weight g f) a₀))) = _
    rw [weight_normalize]
  change normalize g hg (V.solution (weight g f) a₀) =
    normalize g hg (U.initialOperator a₀) +
      normalize g hg (U.forcingOperator (weight g (f + multiplier (D-B) (V.weightedSolution g hg f a₀))))
  rw [hw]
  simpa only [map_add] using congrArg (normalize g hg) he

end Evolution

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine scalar-profile normalization commutes with bounded linear intertwiners. -/

noncomputable section

namespace EulerLinearDuhamel.Evolution

open Set ContinuousLinearMap EulerContinuousTimeWeight EulerContinuousTimeIntegral

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {hT : 0 ≤ T}
  {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}
  {D : C(Icc (0 : ℝ) T,F →L[ℝ] F)}
  (U : Evolution T hT B) (V : Evolution T hT D)
  (L : E →L[ℝ] F) (hL : ∀ t u, D t (L u) = L (B t u))

include hL

/-- Exact naturality of the actual normalized Duhamel solution. -/
theorem weightedSolution_map (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.weightedSolution g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (U.weightedSolution g hg f a₀) := by
  have hw : weight g (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (weight g f) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L (g t) (f t)).symm
  have hn (p : C(Icc (0 : ℝ) T,E)) :
      normalize g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) p) =
        L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (normalize g hg p) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L ((g t)⁻¹) (p t)).symm
  unfold weightedSolution
  rw [hw, U.solution_map V L hL, hn]

end EulerLinearDuhamel.Evolution
end
end EulerChunkUnit


