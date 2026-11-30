-- Prove2me | Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaClosed
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaClosed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:15:12.395002+00:00
-- url     : https://prove2.me/theorems/9ba958b3-d5fe-4b32-8e36-c85daf1aeac4
-- title:
--   Explicit Formula Closed
-- statement:
--   Definitions and structural lemmas for Explicit Formula Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaClosed.lean

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_d9.hex_06.Def_Formalism_LandauZeroFreeBounds_Statement
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_74.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteBox
import Definitions.hex_9e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedExplicitFormula
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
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
namespace GlobalTheory.ExplicitFormulaClosed
end GlobalTheory.ExplicitFormulaClosed


