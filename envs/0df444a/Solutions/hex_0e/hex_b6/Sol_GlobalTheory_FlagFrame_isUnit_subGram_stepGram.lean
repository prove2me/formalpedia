-- Prove2me | solution 1 for GlobalTheory.FlagFrame.isUnit_subGram_stepGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:21:12.834119+00:00
-- url     : https://prove2.me/submissions/204ccf88-af9f-4e5c-a729-0bfc4ec32d64

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_f9.hex_f1.Thm_GlobalTheory_FlagFrame_posDef_stepGram
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) (i : Fin n) :
    IsUnit (subGram (stepGram K i)).det :=
  (isUnit_iff_isUnit_det _).1 (posDef_subGram (posDef_stepGram h i)).isUnit
end GlobalTheory.FlagFrame
