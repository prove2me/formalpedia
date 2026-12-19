-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.E2_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:30:46.782503+00:00
-- url     : https://prove2.me/submissions/65122c49-8ece-4d52-8acb-d9520cdddcb6

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn RestrictedTensor PiTensorProduct
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V} (D : AdelicDecomposition Mx)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (g : FiniteAdelicGL K n) (y : D.toDecomposition.W₂) :
    E2 D (D.toDecomposition.π₂ g y) =
      adelicTensorRep D.finite.π D.finite.ξ D.finite.mem_fixedVectors g (E2 D y) :=
  Representation.IntertwiningMap.isIntertwining _ _ D.finite.equiv.toIntertwiningMap g y
end GroundTheory.Automorphic.GJStandardLCuspidal
