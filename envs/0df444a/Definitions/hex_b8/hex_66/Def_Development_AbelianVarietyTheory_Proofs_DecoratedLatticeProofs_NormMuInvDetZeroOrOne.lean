-- Prove2me | Definitions.hex_b8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormMuInvDetZeroOrOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormMuInvDetZeroOrOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:53.477719+00:00
-- url     : https://prove2.me/theorems/b866da52-ab63-5d38-81ff-26962fe432b5
-- title:
--   Norm Mu Inv Det Zero Or One
-- statement:
--   Definitions and structural lemmas for Norm Mu Inv Det Zero Or One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormMuInvDetZeroOrOne.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
namespace GlobalTheory.ScalarModulusS
end GlobalTheory.ScalarModulusS


