-- Prove2me | Definitions.hex_31.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardFramedLiftsLevelCoverConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardFramedLiftsLevelCoverConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:31:51.967769+00:00
-- url     : https://prove2.me/theorems/310a0922-4af5-51a1-ba5f-892a71ba731c
-- title:
--   Card Framed Lifts Level Cover Const
-- statement:
--   Definitions and structural lemmas for Card Framed Lifts Level Cover Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardFramedLiftsLevelCoverConst.lean

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_d2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverFibreTorsorTrivialLevelChangesStatement
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv
import Definitions.hex_c0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedBlockSelfApply
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open CategoryTheory
namespace GlobalTheory.LevDegree
end GlobalTheory.LevDegree


