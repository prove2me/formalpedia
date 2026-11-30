-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_indGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:42:10.844927+00:00
-- url     : https://prove2.me/submissions/5be854a1-a281-47a0-b6a1-f63fe0bb31fe

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Theorems.hex_eb.hex_6a.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin m) F)) {S : Set (GL (Fin m) F)}
    (hS : MeasurableSet S) {f : GL (Fin m) F → ℂ} {x₀ : GL (Fin m) F}
    (hf : ∀ g ∈ S, f g = f x₀) :
    ∫ g, indGL S (g : Matrix (Fin m) (Fin m) F) * f g ∂μ = μ.real S * f x₀ := by
  classical
  have : (fun g : GL (Fin m) F => indGL S (g : Matrix (Fin m) (Fin m) F) * f g) =
      S.indicator (fun _ => f x₀) := by
    funext g
    rw [indGL_val]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul, hf g hg]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [this, integral_indicator_const _ hS, Complex.real_smul]
end GroundTheory.Automorphic.GodementJacquet
