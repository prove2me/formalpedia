-- Prove2me | Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardMatrixStepIndicesLeExp
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardMatrixStepIndicesLeExp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:01:35.818805+00:00
-- url     : https://prove2.me/theorems/fc4fe4cf-b819-555c-bb5c-8425948ee6e0
-- title:
--   Card Matrix Step Indices Le Exp
-- statement:
--   Definitions and structural lemmas for Card Matrix Step Indices Le Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardMatrixStepIndicesLeExp.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_9f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEleventh
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BadPrimesSharp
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
namespace GlobalTheory.Core.Ht2.IndexCountS
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv GlobalTheory.SymLevelDatum GlobalTheory.IndexCount
end GlobalTheory.Core.Ht2.IndexCountS


