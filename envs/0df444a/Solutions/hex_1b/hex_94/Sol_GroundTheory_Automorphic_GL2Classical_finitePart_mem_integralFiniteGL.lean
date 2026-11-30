-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finitePart_mem_integralFiniteGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:41.125689+00:00
-- url     : https://prove2.me/submissions/57e89157-9b21-4690-92e8-1b25105f4691

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall
import Theorems.hex_11.hex_5f.Thm_GroundTheory_Automorphic_Reduction_mem_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {x : AdelicGL ℚ 2} (hx : x ∈ Reduction.maxCompact) :
    (prodEquiv ℚ 2 x).2 ∈ integralFiniteGL ℚ 2 :=
  (mem_integralFiniteGL_iff_forall ℚ 2).2 fun v => (Reduction.mem_maxCompact.1 hx).2 v
end GroundTheory.Automorphic.GL2Classical
