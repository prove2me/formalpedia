-- Prove2me | Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:00.39654+00:00
-- url     : https://prove2.me/theorems/81e660da-1613-5d20-914d-dfa626d1e4bf
-- title:
--   Eq Of Has Support Singleton
-- statement:
--   Definitions and structural lemmas for Eq Of Has Support Singleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfHasSupportSingleton.lean

import Mathlib
import Definitions.hex_ad.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDZHeckeGen
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.GenericUnitary GlobalTheory.KTypeTest GlobalTheory.KTypeDatum GlobalTheory.DZero
  GlobalTheory.DZeroHecke
namespace GlobalTheory.DZeroDegOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.DZeroDegOne


