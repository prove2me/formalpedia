-- Prove2me | Definitions.hex_b8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelQuotientEqTwistedTop
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelQuotientEqTwistedTop
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T15:04:18.90275+00:00
-- url     : https://prove2.me/theorems/b84dd54c-0512-52ec-86c2-5d56958c4b3b
-- title:
--   Level Quotient Eq Twisted Top
-- statement:
--   Definitions and structural lemmas for Level Quotient Eq Twisted Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelQuotientEqTwistedTop.lean

import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_5e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockExtMemTwistedK1Statement
import Definitions.hex_9f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceLeTwistedK1Statement
import Definitions.hex_d1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecompositionStatement
import Definitions.hex_29.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTypeCharacterBlockSumOneEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
namespace GlobalTheory.TopLevQ
section Gen
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
end Gen
section Top
end Top
end GlobalTheory.TopLevQ


