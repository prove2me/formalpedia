-- Prove2me | Definitions.hex_31.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockDetResidueCharEqOneOfCongModQ
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockDetResidueCharEqOneOfCongModQ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:54:10.063575+00:00
-- url     : https://prove2.me/theorems/31b84e04-43c7-5006-a4f8-47c2c7f8c9c7
-- title:
--   Block Det Residue Char Eq One Of Cong Mod Q
-- statement:
--   Definitions and structural lemmas for Block Det Residue Char Eq One Of Cong Mod Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockDetResidueCharEqOneOfCongModQ.lean

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.LamQBCong
open GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
end GlobalTheory.LamQBCong


