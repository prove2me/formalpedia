-- Prove2me | Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMeanEmbeddedPairsLeMassMulPairBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMeanEmbeddedPairsLeMassMulPairBoundStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:08:10.173603+00:00
-- url     : https://prove2.me/theorems/0a9a609a-79ce-5233-a6a4-fb2b0e7b8046
-- title:
--   Genus Mean Embedded Pairs Le Mass Mul Pair Bound Statement
-- statement:
--   Definitions and structural lemmas for Genus Mean Embedded Pairs Le Mass Mul Pair Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenusMeanEmbeddedPairsLeMassMulPairBoundStatement.lean

import Mathlib
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMeanEmbeddedPairsLeMassMulPairBound
import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCMFieldOfStar
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


