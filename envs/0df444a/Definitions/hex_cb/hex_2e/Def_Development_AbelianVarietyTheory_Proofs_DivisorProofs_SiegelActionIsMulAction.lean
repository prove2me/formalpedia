-- Prove2me | Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:08.312116+00:00
-- url     : https://prove2.me/theorems/cb2eed7c-d3f0-4a6e-990d-a9aa4281efeb
-- title:
--   Siegel Action Is Mul Action
-- statement:
--   Definitions and structural lemmas for Siegel Action Is Mul Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.SympUnivGroup
variable {g : ℕ}
def cx {m n : Type} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map (fun t : ℝ => (t : ℂ))
section Skew
variable {A B C D : Matrix (Fin g) (Fin g) ℂ}
end Skew
end GlobalTheory.SympUnivGroup
namespace GlobalTheory.SympUnivGroup
variable {g : ℕ}
end GlobalTheory.SympUnivGroup


