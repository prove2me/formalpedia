-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finRightRep_eq_of_mem_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:34.326628+00:00
-- url     : https://prove2.me/submissions/f1d58f20-c7d2-409a-bfeb-92e715bfa133

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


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
theorem _root_.solution {ψ : cuspForms ℚ 2}
    (hψ : ψ ∈ Representation.invariants ((finRepCusp ℚ 2).comp (Gamma0Level N).subtype)) :
    ∀ u ∈ Gamma0Level N, finRightRep u (ψ : AdelicGL ℚ 2 → ℂ) = ψ := fun u hu =>
  congrArg Subtype.val (hψ ⟨u, hu⟩)
end GroundTheory.Automorphic.GL2Classical
