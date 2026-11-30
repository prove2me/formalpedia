-- Prove2me | Definitions.hex_be.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBoundsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:56.388416+00:00
-- url     : https://prove2.me/theorems/bef05151-1e1f-5276-8694-13ea182713d2
-- title:
--   Ray Class Number Bounds Statement
-- statement:
--   Definitions and structural lemmas for Ray Class Number Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassNumberBoundsStatement.lean

import Mathlib
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors


