-- Prove2me | Definitions.hex_10.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSizeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSizeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:44.036495+00:00
-- url     : https://prove2.me/theorems/10a27bbd-bb0a-5752-bf3a-033a06576465
-- title:
--   Matrix Entry Finite Datum Bounded Level Size Statement
-- statement:
--   Definitions and structural lemmas for Matrix Entry Finite Datum Bounded Level Size Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixEntryFiniteDatumBoundedLevelSizeStatement.lean

import Mathlib
import Definitions.hex_e5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSize
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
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


