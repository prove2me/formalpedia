-- Prove2me | Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:36.7825+00:00
-- url     : https://prove2.me/theorems/dead2fe6-291c-56ad-a30c-c01538474a42
-- title:
--   PWeight Cocycle
-- statement:
--   Definitions and structural lemmas for PWeight Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
namespace WeightCocycle
variable {X : Type} [TopologicalSpace X]
def tupleOfList (n : ℕ) (L : List (LocPot X)) : Fin n → LocPot X :=
  fun i => L.getD i (LocPot.ofFun fun _ => 0)
variable [CompactSpace X] [T2Space X]
end WeightCocycle
section Family
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
end Family
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


