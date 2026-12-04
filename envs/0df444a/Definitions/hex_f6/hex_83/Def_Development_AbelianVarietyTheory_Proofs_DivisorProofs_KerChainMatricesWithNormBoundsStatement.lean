-- Prove2me | Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBoundsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:03:30.522479+00:00
-- url     : https://prove2.me/theorems/f68354a1-1982-5f91-8c0c-573a66fb4b05
-- title:
--   Ker Chain Matrices With Norm Bounds Statement
-- statement:
--   Definitions and structural lemmas for Ker Chain Matrices With Norm Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerChainMatricesWithNormBoundsStatement.lean

import Mathlib
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBounds
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows


