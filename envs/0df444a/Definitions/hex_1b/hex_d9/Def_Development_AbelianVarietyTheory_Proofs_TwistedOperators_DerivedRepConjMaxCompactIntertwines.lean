-- Prove2me | Definitions.hex_1b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwines
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwines
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:38:24.341584+00:00
-- url     : https://prove2.me/theorems/1bd9f37f-fa6f-5a59-89d2-7b5999a3839e
-- title:
--   Derived Rep Conj Max Compact Intertwines
-- statement:
--   Definitions and structural lemmas for Derived Rep Conj Max Compact Intertwines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedRepConjMaxCompactIntertwines.lean

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta
open GlobalTheory.SmoothGlob (lieSet)
namespace GlobalTheory.GKLie
end GlobalTheory.GKLie


