-- Prove2me | Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T20:57:51.52813+00:00
-- url     : https://prove2.me/theorems/4d40f21b-e4f5-52d3-b253-6e4f796e0993
-- title:
--   Measure Cball Zpow
-- statement:
--   Definitions and structural lemmas for Measure Cball Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureCballZpow.lean

import Mathlib
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValue
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell
namespace GlobalTheory.OrdShellInt
end GlobalTheory.OrdShellInt
namespace GlobalTheory.OrdShellInt
def wt (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => q ^ (m + 1) - q ^ m
end GlobalTheory.OrdShellInt
namespace GlobalTheory.OrdShellInt
open ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.OrdShellInt
namespace GlobalTheory.OrdShellInt
open ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.OrdShellInt
namespace GlobalTheory.OrdShellInt
open ValuativeRel
end GlobalTheory.OrdShellInt


