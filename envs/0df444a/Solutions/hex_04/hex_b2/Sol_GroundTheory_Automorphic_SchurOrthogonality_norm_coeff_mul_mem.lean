-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.norm_coeff_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:17:07.591874+00:00
-- url     : https://prove2.me/submissions/60b9d33f-8311-4a3d-944c-8ac76cc491e7

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution {π : Representation ℂ G V}
    (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) (v : V) (φ : Module.Dual ℂ V) :
    ∀ g, ∀ z ∈ Z, ‖φ (π (g * z) v)‖ = ‖φ (π g v)‖ := by
  intro g z hz
  obtain ⟨c, hc1, hc⟩ := h1 z hz
  rw [map_mul, Module.End.mul_apply, hc, map_smul, map_smul, smul_eq_mul, norm_mul, hc1, one_mul]
end GroundTheory.Automorphic.SchurOrthogonality
