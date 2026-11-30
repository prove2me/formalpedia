-- Prove2me | Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:29.268928+00:00
-- url     : https://prove2.me/theorems/ceab27dd-111b-59f2-8834-be7536eaa545
-- title:
--   Invariant Extension Integrable On Compact
-- statement:
--   Definitions and structural lemmas for Invariant Extension Integrable On Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvariantExtensionIntegrableOnCompact.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomainStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Formalism.MainNotions.S GlobalTheory.RightRegFund
open scoped ENNReal Pointwise
namespace GlobalTheory.LocalL2Isometry
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] {Γ : Subgroup G} [Countable Γ]
  {D : Set G} {r : G → G}
end GlobalTheory.LocalL2Isometry


