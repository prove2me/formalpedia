-- Prove2me | solution 2 for GlobalTheory.Doubling.gram_hneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:33.003235+00:00
-- url     : https://prove2.me/submissions/65c28e66-3b78-48c6-a0b5-0d2c4909029e

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (V : HSpace E) : (hneg V).gram = -V.gram := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
