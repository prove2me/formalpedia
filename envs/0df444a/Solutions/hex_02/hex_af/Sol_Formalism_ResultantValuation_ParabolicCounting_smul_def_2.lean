-- Prove2me | solution 2 for Formalism.ResultantValuation.ParabolicCounting.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:10.717694+00:00
-- url     : https://prove2.me/submissions/f5b702cf-bfdd-4ce6-be33-052a9ce76258

import Definitions.hex_31.hex_a4.Def_Formalism_ResultantValuation_SubspaceCount
import Definitions.hex_1f.hex_ca.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Parabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ResultantValuation
open Module
open Formalism.ResultantValuation.ParabolicCounting
variable (F : Type) [Field F] (r t : ℕ)
attribute [local instance] act
theorem solution (g : GL (Fin (r + t)) F) (W : Submodule F (Fin (r + t) → F)) :
    g • W = W.map (Matrix.mulVecLin (g : Matrix (Fin (r + t)) (Fin (r + t)) F)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
