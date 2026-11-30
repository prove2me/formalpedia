-- Prove2me | solution 1 for GlobalTheory.Amp.Rad.esI_ne_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:15:00.811111+00:00
-- url     : https://prove2.me/submissions/05b26a83-544d-4073-9309-b707cfa25d6c

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_Amp_Rad_eI_ne_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}
namespace GlobalTheory.Amp.Rad
theorem _root_.solution (a b : Fin r) : esI k r a ≠ eI k r b := (eI_ne_esI b a).symm
end GlobalTheory.Amp.Rad
