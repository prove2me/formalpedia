-- Prove2me | Definitions.hex_e5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSize
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSize
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:05.531578+00:00
-- url     : https://prove2.me/theorems/e5a9e3fc-25b6-5fb1-90f8-8d40040711de
-- title:
--   Matrix Entry Finite Datum Bounded Level Size
-- statement:
--   Definitions and structural lemmas for Matrix Entry Finite Datum Bounded Level Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixEntryFiniteDatumBoundedLevelSize.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_41.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSixth
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BadPrimesSharp
import Definitions.hex_35.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedEntryTypePrimeSupportPeriodSizeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
namespace GlobalTheory.Core.Ht2.EntryDatumS
open GlobalTheory.ColNorms.EntryDatum
end GlobalTheory.Core.Ht2.EntryDatumS


