-- Prove2me | Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:58.296137+00:00
-- url     : https://prove2.me/theorems/702aa5ad-6f31-5680-83f9-fa58ea271669
-- title:
--   Summands Are Cusp Forms
-- statement:
--   Definitions and structural lemmas for Summands Are Cusp Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
def liftOne (F : normOneGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) : ℂ := F (retractOne g)
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
omit [μ.IsHaarMeasure] in

theorem slice_eq_integral {Φ : normOneGL K n → ℂ} {κ : archGroup K n → ℂ}
    (hΦκ : ∀ y, Φ y = ∫ a, κ a * Φ (y * archP K n a) ∂ν) (y : normOneGL K n) :
    (fun x : archGroup K n => Φ (y * archP K n x)) =
      fun x => ∫ a, (fun x : archGroup K n => Φ (y * archP K n x)) (x * a) * κ a ∂ν := by
  funext x
  refine (hΦκ (y * archP K n x)).trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
  show κ a * Φ (y * archP K n x * archP K n a) = Φ (y * archP K n (x * a)) * κ a
  rw [map_mul, mul_assoc y, mul_comm]
omit [μ.IsHaarMeasure] in

theorem isSmoothFun_slice {Φ : normOneGL K n → ℂ} (hΦc : Continuous Φ) {κ : archGroup K n → ℂ}
    (hκt : (isExpLieAlgebra K n).IsTestFunction κ)
    (hΦκ : ∀ y, Φ y = ∫ a, κ a * Φ (y * archP K n a) ∂ν) (y : normOneGL K n) :
    (isExpLieAlgebra K n).IsSmoothFun (fun x : archGroup K n => Φ (y * archP K n x)) := by
  have hΨ : Continuous (fun x : archGroup K n => Φ (y * archP K n x)) :=
    hΦc.comp (continuous_const.mul continuous_archP)
  rw [slice_eq_integral ν hΦκ y]
  exact (isExpLieAlgebra K n).isSmoothFun_integral_mul ν hΨ hκt
def IsZKFinite (v : CuspL2 μ) : Prop :=
  ∃ hs : (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) v,
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
      (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v)) ∧
    FiniteDimensional ℂ (Submodule.span ℂ ((fun z => (isExpLieAlgebra K n).uAction (archRepT μ) z
      ⟨v, hs⟩) '' ((isExpLieAlgebra K n).centerU : Set _)))
end CuspidalSpectrum
end
end GroundTheory.Automorphic


