-- Prove2me | Definitions.hex_a2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:13:41.977121+00:00
-- url     : https://prove2.me/theorems/a26743e1-f950-52a8-a617-3f1d730f1c32
-- title:
--   Squarefree Monic Poly Labels Semisimple Parameter
-- statement:
--   Definitions and structural lemmas for Squarefree Monic Poly Labels Semisimple Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeMonicPolyLabelsSemisimpleParameter.lean

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
namespace GlobalTheory.ParamExists
open GlobalTheory.GoodCharsCompare
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.ParamExists
end


