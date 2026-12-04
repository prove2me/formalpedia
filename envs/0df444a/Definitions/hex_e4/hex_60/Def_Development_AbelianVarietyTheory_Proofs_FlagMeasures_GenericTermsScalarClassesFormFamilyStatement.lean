-- Prove2me | Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamilyStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:23:34.530769+00:00
-- url     : https://prove2.me/theorems/e46071aa-6d4a-5f8e-b4d7-7f92ac2f8317
-- title:
--   Generic Terms Scalar Classes Form Family Statement
-- statement:
--   Definitions and structural lemmas for Generic Terms Scalar Classes Form Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericTermsScalarClassesFormFamilyStatement.lean

import Mathlib
import Definitions.hex_76.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamily
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


