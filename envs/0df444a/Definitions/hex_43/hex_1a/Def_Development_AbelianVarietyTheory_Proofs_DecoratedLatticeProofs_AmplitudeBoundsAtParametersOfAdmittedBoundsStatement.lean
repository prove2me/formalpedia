-- Prove2me | Definitions.hex_43.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeBoundsAtParametersOfAdmittedBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeBoundsAtParametersOfAdmittedBoundsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:04.697892+00:00
-- url     : https://prove2.me/theorems/431a5ab9-e3e7-59e9-81a2-225b0836ac51
-- title:
--   Amplitude Bounds At Parameters Of Admitted Bounds Statement
-- statement:
--   Definitions and structural lemmas for Amplitude Bounds At Parameters Of Admitted Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmplitudeBoundsAtParametersOfAdmittedBoundsStatement.lean

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeBoundsAtParamsOfAdmittedBounds
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma GlobalTheory.Core.Deg


