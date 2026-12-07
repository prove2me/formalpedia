-- Prove2me | solution 2 for Formalism.MainNotions.G.GLWeightTheory.v2rep_res_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:39:45.912072+00:00
-- url     : https://prove2.me/submissions/dea5e219-12f7-4c95-bc74-7ca1764d4634

import Definitions.hex_6f.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repExistsHwv
import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem solution (E : GLOps n K V) (W : Submodule K V) (hW : IsStableUnderOperators E W) (a b : Fin n) (x : W) :
    ((restrictToStableSubmodule E W hW a b x : W) : V) = E a b x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
