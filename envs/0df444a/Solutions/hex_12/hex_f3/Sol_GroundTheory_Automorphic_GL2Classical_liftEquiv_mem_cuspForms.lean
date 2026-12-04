-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftEquiv_mem_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:02.635485+00:00
-- url     : https://prove2.me/submissions/1762ebb6-88a3-424c-9077-742fd77a6a87

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_77.hex_c3.Thm_GroundTheory_Automorphic_GL2Classical_isZFinite_liftEquiv_of_mdifferentiable
import Theorems.hex_03.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_mem_cuspForms_of_isZFinite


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
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∈ cuspForms ℚ 2 :=
  mem_cuspForms_of_isZFinite f (isZFinite_liftEquiv_of_mdifferentiable f.toSlashInvariantForm f.holo')
end GroundTheory.Automorphic.GL2Classical
