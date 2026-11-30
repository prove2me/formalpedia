-- Prove2me | Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:29:28.98541+00:00
-- url     : https://prove2.me/theorems/89c8bf6d-3b2f-50f1-b0bd-12d03c3021a9
-- title:
--   Factor Of Automorphy Logarithm
-- statement:
--   Definitions and structural lemmas for Factor Of Automorphy Logarithm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
end GlobalTheory.FactorDegreeZero


