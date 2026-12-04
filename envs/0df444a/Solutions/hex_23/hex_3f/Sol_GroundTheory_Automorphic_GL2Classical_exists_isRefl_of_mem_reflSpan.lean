-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_isRefl_of_mem_reflSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:40.225751+00:00
-- url     : https://prove2.me/submissions/bac3b607-c916-4979-8e51-64ba1554f730

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan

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
theorem _root_.solution {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) (hs0 : s ≠ 0) :
    ∃ y, IsRefl y := by
  by_contra h
  have h' : ∀ y, ¬ IsRefl y := fun y hy => h ⟨y, hy⟩
  have hbot : reflSpan f = ⊥ := by
    rw [reflSpan, Submodule.span_eq_bot]
    rintro v ⟨x, hx, -⟩
    exact absurd hx (h' x)
  rw [hbot] at hs
  exact hs0 ((Submodule.mem_bot ℂ).1 hs)
end GroundTheory.Automorphic.GL2Classical
