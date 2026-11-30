-- Prove2me | Definitions.hex_0d.hex_28.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepF
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvSepF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:04.464909+00:00
-- url     : https://prove2.me/theorems/0d282e0f-8663-5904-886e-365afc95bc1c
-- title:
--   LConv Sep F
-- statement:
--   Definitions and structural lemmas for LConv Sep F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepF.lean

import Mathlib
import Definitions.hex_37.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepI
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
namespace DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle}
end DiscreteGroups.sglob.LConv
end


