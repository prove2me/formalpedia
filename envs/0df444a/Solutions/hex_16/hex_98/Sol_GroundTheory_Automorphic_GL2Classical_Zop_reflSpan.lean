-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Zop_reflSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:42.894138+00:00
-- url     : https://prove2.me/submissions/33d7bd07-ffb1-4164-9c2a-875675ca58c5

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_Automorphic_GL2Classical_Zop_T
import Theorems.hex_12.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_reflSpan_induction
import Theorems.hex_a1.hex_49.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_cuspOp_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) : Zop s = 0 := by
  refine reflSpan_induction f (P := fun s => Zop s = 0) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a ha => by rw [map_smul, ha, smul_zero]) (fun x _ t ht => ?_) hs
  rw [← archCompactRepCusp_cuspOp_one, Zop_T f ht, map_zero]
end GroundTheory.Automorphic.GL2Classical
