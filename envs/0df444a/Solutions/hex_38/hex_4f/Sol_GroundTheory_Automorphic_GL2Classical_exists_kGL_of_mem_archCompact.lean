-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_kGL_of_mem_archCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:21:25.715485+00:00
-- url     : https://prove2.me/submissions/08e22016-a8b6-4580-bd6a-49370501b5b1

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_84.hex_dd.Thm_GroundTheory_Automorphic_GL2Classical_realPart_realEmb
import Theorems.hex_58.hex_74.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_kGL_of_orthogonal
import Theorems.hex_a3.hex_dc.Thm_GroundTheory_Automorphic_GL2Classical_infEmb_eq_realEmb
import Theorems.hex_ec.hex_a1.Thm_GroundTheory_Automorphic_GL2Classical_realPart_orthogonal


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
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (x : archCompact ℚ 2) :
    ∃ (w : ℂ) (hw : w ≠ 0), ‖w‖ = 1 ∧ (kMat x = kGL w hw ∨ kMat x = toReal epsilon * kGL w hw) := by
  have hx : infEmb ℚ 2 (x : archGroup ℚ 2) ∈ Reduction.maxCompact := x.2
  rw [infEmb_eq_realEmb] at hx
  obtain ⟨h1, h2, h3⟩ := realPart_orthogonal hx
  rw [realPart_realEmb] at h1 h2 h3
  exact exists_eq_kGL_of_orthogonal _ h1 h2 h3
end GroundTheory.Automorphic.GL2Classical
