-- Prove2me | Definitions.hex_5a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariantsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:52.377127+00:00
-- url     : https://prove2.me/theorems/5a732bc2-b4e7-5199-81d5-9f9c2747fc2b
-- title:
--   Exists Scaled Period Pair Invariants Statement
-- statement:
--   Definitions and structural lemmas for Exists Scaled Period Pair Invariants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledPeriodPairInvariantsStatement.lean

import Mathlib
import Definitions.hex_7d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariants
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology


