-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_finAt_eq_one_of_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:20.607132+00:00
-- url     : https://prove2.me/submissions/df01a784-c8fb-432d-9102-52e0f8c19580

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_86.hex_aa.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_eq_one_of_mem_integralGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {k : AdelicGLn.AdelicGL K n}
    (hk : k ∈ maxCompact) (v : HeightOneSpectrum (𝓞 K)) : locHeight (finAt v k) = 1 :=
  locHeight_eq_one_of_mem_integralGL (hk.2 v)
end GroundTheory.Automorphic.AutomorphicForm
