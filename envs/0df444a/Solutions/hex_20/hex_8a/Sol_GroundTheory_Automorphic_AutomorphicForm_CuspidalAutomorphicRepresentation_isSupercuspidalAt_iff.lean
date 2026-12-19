-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.isSupercuspidalAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:45:31.427591+00:00
-- url     : https://prove2.me/submissions/b38f137f-479f-4302-8a81-8c75aeee70b4

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Theorems.hex_08.hex_18.Thm_GroundTheory_Automorphic_Parabolic_IsSupercuspidal_of_equiv
import Theorems.hex_fb.hex_d7.Thm_GroundTheory_Automorphic_AutomorphicForm_AdelicDecomposition_nonempty_equiv_local
import Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
import Theorems.hex_98.hex_81.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_nonempty_adelicDecomposition
import Theorems.hex_89.hex_80.Thm_GroundTheory_Automorphic_UnitaryRep_IsIrreducible_of_equiv
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum Parabolic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable (π : CuspidalAutomorphicRepresentation K n)
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    π.IsSupercuspidalAt v ↔ ∀ D : AdelicDecomposition π.toModule, IsSupercuspidal (D.finite.π v) := by
  constructor
  · rintro ⟨D, hD⟩ D'
    obtain ⟨e⟩ := AdelicDecomposition.nonempty_equiv_local D D' v
    exact hD.of_equiv e
  · intro h
    obtain ⟨D⟩ := π.nonempty_adelicDecomposition
    exact ⟨D, h D⟩
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
