-- Prove2me | solution 3 for Formalism.MainNotions.G.GLWeightTheory.v2rep_res_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:54.186485+00:00
-- url     : https://prove2.me/submissions/35bebc28-b558-4416-b500-c8f555db4ed8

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
