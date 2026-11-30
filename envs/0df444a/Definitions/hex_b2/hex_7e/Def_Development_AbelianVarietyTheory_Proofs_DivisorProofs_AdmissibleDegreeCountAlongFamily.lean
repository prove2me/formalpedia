-- Prove2me | Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:04.49455+00:00
-- url     : https://prove2.me/theorems/b27e15e8-993d-52f5-b454-58d880b2bab1
-- title:
--   Admissible Degree Count Along Family
-- statement:
--   Definitions and structural lemmas for Admissible Degree Count Along Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleDegreeCountAlongFamily.lean

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine
import Definitions.hex_97.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossBoundNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
namespace GlobalTheory.AdmissibleDegree
open Formalism.MainNotions.G GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
end GlobalTheory.AdmissibleDegree


