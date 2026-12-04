-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.centralSection_of_mem_translateSpanCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:22:09.447699+00:00
-- url     : https://prove2.me/submissions/c429f8d1-042d-4956-afc7-c7451d34f646

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Theorems.hex_0e.hex_89.Thm_GroundTheory_Automorphic_GL2Classical_apply_centralSection_mul
import Theorems.hex_8a.hex_27.Thm_GroundTheory_Automorphic_GL2Classical_posScalar_of_mem_translateSpanCusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {ψ : cuspForms ℚ 2} (hψ : ψ ∈ translateSpanCusp f) (s : {r : ℝ // 0 < r}) (x : AdelicGL ℚ 2) :
    (ψ : AdelicGL ℚ 2 → ℂ) (Reduction.centralSection ℚ 2 s * x) = (ψ : AdelicGL ℚ 2 → ℂ) x :=
  apply_centralSection_mul (posScalar_of_mem_translateSpanCusp f hψ) s x
end GroundTheory.Automorphic.GL2Classical
