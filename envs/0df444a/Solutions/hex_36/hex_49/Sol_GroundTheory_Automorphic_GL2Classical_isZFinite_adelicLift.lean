-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isZFinite_adelicLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:00:00.713382+00:00
-- url     : https://prove2.me/submissions/d9c2975f-322f-4372-b5c0-3c00d3b9afd7

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_2e.hex_74.Thm_GroundTheory_Automorphic_GL2Classical_gl2ArchRep_conj_adelicLift
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift
import Theorems.hex_5b.hex_6c.Thm_GroundTheory_Automorphic_GL2Classical_isZFinite_of_gl2ArchRep_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f) :
    IsZFinite (⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ : archSmooth ℚ 2) :=
  isZFinite_of_gl2ArchRep_conj cayleyGL2 _ (gl2ArchRep_conj_adelicLift hf hhol).1
    (gl2ArchRep_conj_adelicLift hf hhol).2
end GroundTheory.Automorphic.GL2Classical
