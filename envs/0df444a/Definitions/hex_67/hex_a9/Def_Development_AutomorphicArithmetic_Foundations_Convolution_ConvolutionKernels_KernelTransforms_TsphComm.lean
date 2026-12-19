-- Prove2me | Definitions.hex_67.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TsphComm
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TsphComm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:48:46.336735+00:00
-- url     : https://prove2.me/theorems/67a922e6-0b20-5969-a0f5-8ec664247919
-- title:
--   Tsph Comm
-- statement:
--   Definitions and structural lemmas for Tsph Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/TsphComm.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_29.hex_2a.Def_GroundTheory_AutomorphicForms_SphericalCommutative
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_9f.Thm_GroundTheory_Automorphic_indicator_mem_locallyConstantCompactSupport
import Theorems.hex_78.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_commPrj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [ν.IsHaarMeasure] {J : Subgroup G}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
omit [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem dc_compact (hJc : IsCompact (J : Set G)) (x : G) :
    IsCompact ((J : Set G) * {x} * (J : Set G)) :=
  (hJc.mul isCompact_singleton).mul hJc
omit [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem dc_open (hJo : IsOpen (J : Set G)) (x : G) :
    IsOpen ((J : Set G) * {x} * (J : Set G)) :=
  hJo.mul_left
variable (ν) in

noncomputable def dcF (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G)) (x : G) : HeckeAlgebra ν :=
  HeckeAlgebra.mk ν (((J : Set G) * {x} * (J : Set G)).indicator fun _ => (1 : ℂ))
    (indicator_mem_locallyConstantCompactSupport (dc_compact hJc x) (dc_open hJo x) _)
end Abstract
section Concrete
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
theorem rhoL_mul (g h : GL (Fin n) (w.adicCompletion K)) :
    rhoL μ w (g * h) = rhoL μ w g ∘L rhoL μ w h := by
  unfold rhoL
  rw [map_mul]
  exact (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.1 _ _
theorem rhoL_one : rhoL μ w (1 : GL (Fin n) (w.adicCompletion K)) = 1 := by
  unfold rhoL
  rw [map_one]
  exact (UpperTheory.ConvolutionTheory.Tf.commPrj K n μ ⊥).2.2.2.2.2.2.1
noncomputable def locRep : Representation ℂ (GL (Fin n) (w.adicCompletion K)) (LL μ) where
  toFun g := (rhoL μ w g : LL μ →ₗ[ℂ] LL μ)
  map_one' := by
    rw [rhoL_one]
    rfl
  map_mul' g h := by
    rw [rhoL_mul]
    rfl
end Concrete


