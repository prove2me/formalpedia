-- Prove2me | Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:16:42.739261+00:00
-- url     : https://prove2.me/theorems/04897b28-6a8c-5f36-940c-e113effeec09
-- title:
--   Smoothing Finite
-- statement:
--   Definitions and structural lemmas for Smoothing Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_51.hex_ec.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_finOne
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance compactSpace_integralFiniteGL : CompactSpace (AdelicGLn.integralFiniteGL K n) :=
  isCompact_iff_compactSpace.1 (AdelicGLn.isCompact_integralFiniteGL K n)
section FinAvg
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
include hU in
theorem compactSpace_of_isOpen : CompactSpace U :=
  isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
def haarProb (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] : Measure H :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
section Prob
variable (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
instance : (haarProb H).IsHaarMeasure := by
  unfold haarProb
  infer_instance
instance : IsProbabilityMeasure (haarProb H) := by
  constructor
  rw [← TopologicalSpace.PositiveCompacts.coe_top (α := H)]
  exact Measure.haarMeasure_self
end Prob
def finAvgFun (g : normOneGL K n → ℂ) (x : normOneGL K n) : ℂ :=
  have := compactSpace_of_isOpen U hU
  ∫ u : U, g ((finOne K n u)⁻¹ * x) ∂haarProb U
theorem continuous_finAvgFun (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    Continuous (finAvgFun U hU g) := by
  have := compactSpace_of_isOpen U hU
  have : finAvgFun U hU g = fun x => ∫ u in (univ : Set U), g ((finOne K n u)⁻¹ * x) ∂haarProb U := by
    funext x
    rw [Measure.restrict_univ]
    rfl
  rw [this]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  exact g.continuous.comp (((continuous_finOne.comp (continuous_subtype_val.comp
    continuous_snd)).inv).mul continuous_fst)
theorem finAvgFun_eq_zero_of_notMem (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    {x : normOneGL K n}
    (hx : x ∉ (fun u : U => finOne K n u) '' univ * tsupport (g : normOneGL K n → ℂ)) :
    finAvgFun U hU g x = 0 := by
  have := compactSpace_of_isOpen U hU
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
  have : (finOne K n u)⁻¹ * x ∉ tsupport (g : normOneGL K n → ℂ) := fun h =>
    hx ⟨finOne K n u, ⟨u, mem_univ _, rfl⟩, _, h, mul_inv_cancel_left _ _⟩
  exact image_eq_zero_of_notMem_tsupport this
include hU in
theorem isCompact_finOne_image : IsCompact ((fun u : U => finOne K n (u : AdelicGLn.integralFiniteGL K n)) '' univ) :=
  have := compactSpace_of_isOpen U hU
  isCompact_univ.image (continuous_finOne.comp continuous_subtype_val)
def finAvg (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    CompactlySupportedContinuousMap (normOneGL K n) ℂ :=
  ⟨⟨finAvgFun U hU g, continuous_finAvgFun U hU g⟩,
    HasCompactSupport.intro ((isCompact_finOne_image U hU).mul g.hasCompactSupport)
      fun _ hx => finAvgFun_eq_zero_of_notMem U hU g hx⟩
end FinAvg
end CuspidalSpectrum
end
end GroundTheory.Automorphic


