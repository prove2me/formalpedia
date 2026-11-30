-- Prove2me | Definitions.hex_14.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsPowValEqZpow
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsPowValEqZpow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:42:35.893352+00:00
-- url     : https://prove2.me/theorems/14ae77a9-64ee-5e5f-9b96-d6f62e942bcf
-- title:
--   Abs Pow Val Eq Zpow
-- statement:
--   Definitions and structural lemmas for Abs Pow Val Eq Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsPowValEqZpow.lean

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
namespace GlobalTheory.TotDisjUnlinked
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.TotDisjUnlinked


