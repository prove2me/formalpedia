-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2Classical.eq_zero_of_cuspFormLp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:16:38.836741+00:00
-- url     : https://prove2.me/submissions/d30505bc-decd-48ef-bf09-1ba30d7a1184

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Theorems.hex_01.hex_00.Thm_GroundTheory_Automorphic_CuspidalSpectrum_injOn_cuspToL2
import Theorems.hex_1a.hex_cc.Thm_GroundTheory_Automorphic_GL2Classical_centralSection_of_mem_translateSpanCusp
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {v : cuspForms ℚ 2} (hv : v ∈ translateSpanCusp f) (h0 : cuspToL2 μ v = 0) : v = 0 :=
  injOn_cuspToL2 μ (fun s x => centralSection_of_mem_translateSpanCusp f hv s x)
    (fun _ _ => rfl) (h0.trans (map_zero _).symm)
end GroundTheory.Automorphic.GL2Classical
