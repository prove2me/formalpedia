-- Prove2me | Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:48:49.062648+00:00
-- url     : https://prove2.me/theorems/9de4d99c-2f5a-49e7-81af-5995346fe8ee
-- title:
--   Height Bound Setup
-- statement:
--   Definitions and structural lemmas for Height Bound Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
namespace CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
def emb (p : InfinitePlace I.F × Bool) : I.E →+* ℂ := if p.2 then (starRingEnd ℂ).comp (I.φ p.1) else I.φ p.1
def IntM {E : Type} [Field E] {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : Prop := ∀ i j, IsIntegral ℤ (A i j)
end CompanionTheory.D.gk.RF.PE
namespace CompanionTheory.D.gk.RF
open Formalism.MainNotions.S PE
end CompanionTheory.D.gk.RF


