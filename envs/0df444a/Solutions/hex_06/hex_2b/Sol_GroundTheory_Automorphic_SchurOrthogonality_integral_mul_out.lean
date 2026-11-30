-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_mul_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:32:09.230831+00:00
-- url     : https://prove2.me/submissions/b70bc630-90e1-4f2a-a9a3-ffa2441f8e76

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_f9.hex_de.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_mul_left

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
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
variable [Z.Normal]
variable [TopologicalSpace G] [TopologicalSpace β]
variable [IsTopologicalGroup G] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [ν.IsMulLeftInvariant] {F : G → E}
    (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (h : G) :
    ∫ q, F (h * q.out) ∂ν = ∫ q, F q.out ∂ν := by
  have := integral_mul_left_eq_self (μ := ν) (fun q => F q.out) (h : G ⧸ Z)
  simp only [apply_out_mul_left hF] at this
  exact this
end GroundTheory.Automorphic.SchurOrthogonality
