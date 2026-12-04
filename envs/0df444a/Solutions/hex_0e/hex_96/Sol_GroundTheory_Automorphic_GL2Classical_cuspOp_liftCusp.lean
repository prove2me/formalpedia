-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.cuspOp_liftCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:29:25.876774+00:00
-- url     : https://prove2.me/submissions/2387587e-e7ec-468c-a8a4-ec2afb57f576

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_d8.hex_71.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_cuspOp
import Theorems.hex_6f.hex_01.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_injective
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift
import Theorems.hex_9a.hex_dc.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e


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
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : gl2HolCoeff B = 0) : cuspOp B (liftCusp f) = gl2WeightChar k B • liftCusp f := by
  have hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), (f : ℍ → ℂ) ∣[k] γ = f :=
    fun γ hγ => SlashInvariantForm.slash_action_eqn f.toSlashInvariantForm γ hγ
  apply cuspToArch_injective
  rw [cuspToArch_cuspOp]
  have e : cuspToArch (liftCusp f) = ⟨adelicLift N k f, isArchSmooth_adelicLift hf f.holo'⟩ := rfl
  rw [e, ← gl2ArchRep_ι, gl2ArchRep_ι_adelicLift_of_holCoeff hf f.holo' hB]
  rfl
end GroundTheory.Automorphic.GL2Classical
