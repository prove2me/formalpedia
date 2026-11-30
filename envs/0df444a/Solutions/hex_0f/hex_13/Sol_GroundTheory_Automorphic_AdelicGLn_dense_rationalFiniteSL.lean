-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.dense_rationalFiniteSL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:34:44.128986+00:00
-- url     : https://prove2.me/submissions/725a2f8a-544d-413c-98f8-51fca549361a

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_8d.hex_95.Thm_GroundTheory_Automorphic_AdelicGLn_rationalFiniteSL_le_finiteSL
import Theorems.hex_c1.hex_62.Thm_GroundTheory_Automorphic_AdelicGLn_finiteSL_le_topologicalClosure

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
variable {K n}
variable (K n)
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution :
    Dense (((rationalFiniteSL K n).subgroupOf (finiteSL K n) : Subgroup (finiteSL K n)) :
      Set (finiteSL K n)) := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro x
  have hx := finiteSL_le_topologicalClosure K n x.2
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hx
  refine closure_mono (fun g hg => ?_) hx
  exact ⟨⟨g, rationalFiniteSL_le_finiteSL K n hg⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩
end GroundTheory.Automorphic.AdelicGLn
