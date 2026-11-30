-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.commute_symTransl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:47:49.154388+00:00
-- url     : https://prove2.me/submissions/f5dd77de-9c47-4897-bb0c-63e5b7382d61

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_4d.hex_fb.Thm_GroundTheory_Automorphic_CompactAbelianFourier_commute_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (i j : Bool × C) : Commute (symTransl μ i) (symTransl μ j) := by
  have c := commute_transl μ
  obtain ⟨b, h⟩ := i
  obtain ⟨b', h'⟩ := j
  cases b <;> cases b' <;> simp only [symTransl]
  · exact (((c _ _).sub_right (c _ _)).sub_left ((c _ _).sub_right (c _ _))).smul_left _ |>.smul_right _
  · exact (((c _ _).add_right (c _ _)).sub_left ((c _ _).add_right (c _ _))).smul_left _
  · exact (((c _ _).sub_right (c _ _)).add_left ((c _ _).sub_right (c _ _))).smul_right _
  · exact ((c _ _).add_right (c _ _)).add_left ((c _ _).add_right (c _ _))
end GroundTheory.Automorphic.CompactAbelianFourier
