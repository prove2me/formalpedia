-- Prove2me | Definitions.hex_53.hex_0e.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfSteps
-- name    : CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfSteps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:27:35.343809+00:00
-- url     : https://prove2.me/theorems/530e2289-7cd9-5a4e-a3b8-1e37283a7a7c
-- title:
--   Exhaustion Of Steps
-- statement:
--   Definitions and structural lemmas for Exhaustion Of Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/ExhaustionOfSteps.lean

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_f4.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExhUnipRadOne_e9c494e0d52b1fb0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
namespace CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end CompanionTheory.Exh
end


