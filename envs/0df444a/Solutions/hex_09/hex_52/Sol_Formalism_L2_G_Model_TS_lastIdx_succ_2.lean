-- Prove2me | solution 2 for Formalism.L2.G.Model.TS.lastIdx_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:09.322735+00:00
-- url     : https://prove2.me/submissions/61f66c89-3108-4624-a031-40529156182c

import Definitions.hex_6c.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormSK
import Definitions.hex_fb.hex_75.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FormSK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST
theorem solution (m : ℕ) : lastIdx (m + 1) = Fin.last m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
