-- Prove2me | Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T12:30:21.494733+00:00
-- url     : https://prove2.me/theorems/d7d1b03a-d9fa-50bf-88b4-01c48298f59c
-- title:
--   Row Character Id Add QSmul Lattice Preserving Eq One
-- statement:
--   Definitions and structural lemmas for Row Character Id Add QSmul Lattice Preserving Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowCharacterIdAddQSmulLatticePreservingEqOne.lean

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
namespace GlobalTheory.LamRowCong
open GlobalTheory.TopStep
section Gen
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
end Gen
section Ent
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
end Ent
end GlobalTheory.LamRowCong


