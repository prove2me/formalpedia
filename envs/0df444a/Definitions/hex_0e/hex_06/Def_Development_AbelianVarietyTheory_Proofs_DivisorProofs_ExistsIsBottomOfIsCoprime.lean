-- Prove2me | Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsBottomOfIsCoprime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsBottomOfIsCoprime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:17.975008+00:00
-- url     : https://prove2.me/theorems/0e063632-b97f-510b-8984-de0fef40c1b9
-- title:
--   Exists Is Bottom Of Is Coprime
-- statement:
--   Definitions and structural lemmas for Exists Is Bottom Of Is Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsBottomOfIsCoprime.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBetaInvHeckeU
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUAlphaH
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberReferenceTupleStatement
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberReferenceTupleStatement
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
namespace GlobalTheory.FunObj.SqNum
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
end GlobalTheory.FunObj.SqNum


