-- Prove2me | solution 3 for GroundTheory.Automorphic.GL2Classical.coe_cuspOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:01.858643+00:00
-- url     : https://prove2.me/submissions/c8b88205-6fa5-47cd-87bf-277a8ecb78d7

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
theorem solution (B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : cuspForms ℚ 2) :
    ((cuspOp B ψ : cuspForms ℚ 2) : AdelicGL ℚ 2 → ℂ) = (complexOpGL2 B (cuspToArch ψ) : AdelicGL ℚ 2 → ℂ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold AdelicGL; first | rfl | simp_all | ring | omega | grind | aesop)
