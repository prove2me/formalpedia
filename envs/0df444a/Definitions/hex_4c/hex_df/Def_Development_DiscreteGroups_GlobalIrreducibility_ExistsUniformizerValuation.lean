-- Prove2me | Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
-- name    : Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:00.593492+00:00
-- url     : https://prove2.me/theorems/4cdfcecb-0449-51e7-8cfd-d6d07205cfd2
-- title:
--   Exists Uniformizer Valuation
-- statement:
--   Definitions and structural lemmas for Exists Uniformizer Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsUniformizerValuation.lean

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
namespace DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end DiscreteGroups.sglob.DzType


