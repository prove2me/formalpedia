-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.coe_finRepCusp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:12:29.744605+00:00
-- url     : https://prove2.me/submissions/21662836-3c94-4890-9e86-d6347b3c2243

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (g : FiniteAdelicGL ℚ 2) (ψ : cuspForms ℚ 2) (x : AdelicGL ℚ 2) :
    ((finRepCusp ℚ 2 g ψ : cuspForms ℚ 2) : AdelicGL ℚ 2 → ℂ) x = (ψ : AdelicGL ℚ 2 → ℂ) (x * finEmb ℚ 2 g) :=
  rfl
end GroundTheory.Automorphic.GL2Classical
