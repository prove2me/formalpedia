-- Prove2me | solution 2 for GlobalTheory.SgGlob.mem_spanX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:00.654574+00:00
-- url     : https://prove2.me/submissions/b4ececdf-70c1-4d24-94b3-44a4ceb50396

import Mathlib
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrameLats
import Definitions.hex_72.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDifferentPair
import Definitions.hex_8f.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiagMemCongruencePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SgGlob
variable {E : Type} [Field E] [NumberField E]
variable {σ : E →+* E} {n m r : ℕ} {J : Matrix (Fin n) (Fin n) E} {Jb : Matrix (Fin m) (Fin m) E}
omit [NumberField E]
theorem solution (P : Matrix (Fin n) (Fin (r + 1)) E) (v : Fin n → E) :
    v ∈ spanX P ↔ ∃ c, eOf P *ᵥ c = v := by 
  exact Iff.rfl
