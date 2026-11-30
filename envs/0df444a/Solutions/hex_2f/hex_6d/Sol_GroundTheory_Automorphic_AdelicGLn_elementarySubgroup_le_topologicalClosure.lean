-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.elementarySubgroup_le_topologicalClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:29:26.464261+00:00
-- url     : https://prove2.me/submissions/ca486510-810a-4850-accf-a259f1548d41

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_da.hex_97.Thm_GroundTheory_Automorphic_AdelicGLn_transvectionGL_mem_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution :
    elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) ≤
      (rationalFiniteSL K n).topologicalClosure := by
  rw [elementarySubgroup, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  exact transvectionGL_mem_topologicalClosure K n t
end GroundTheory.Automorphic.AdelicGLn
