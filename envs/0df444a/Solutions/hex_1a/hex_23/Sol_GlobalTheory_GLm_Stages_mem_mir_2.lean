-- Prove2me | solution 2 for GlobalTheory.GLm.Stages.mem_mir
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:42.707857+00:00
-- url     : https://prove2.me/submissions/6c1e9284-0acd-4f2b-9f99-918a52af5d65

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem solution {n : ℕ} (p : Gn g n) : p ∈ mir g n ↔ InMir (p : Mt g n) := by 
  exact Iff.rfl
