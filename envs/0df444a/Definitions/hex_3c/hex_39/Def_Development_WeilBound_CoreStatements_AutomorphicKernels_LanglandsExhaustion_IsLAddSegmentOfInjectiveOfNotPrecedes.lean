-- Prove2me | Definitions.hex_3c.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:28.484035+00:00
-- url     : https://prove2.me/theorems/3c39ee26-d156-53b0-b26d-d440c962f6fb
-- title:
--   Is LAdd Segment Of Injective Of Not Precedes
-- statement:
--   Definitions and structural lemmas for Is LAdd Segment Of Injective Of Not Precedes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/IsLAddSegmentOfInjectiveOfNotPrecedes.lean

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_9a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSnoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc GlobalTheory.CompanionTheory.ExhGood
namespace PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Exh
end


