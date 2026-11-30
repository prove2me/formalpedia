-- Prove2me | Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
-- name    : ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:25:58.423457+00:00
-- url     : https://prove2.me/theorems/d2079bdf-8965-4b2a-b5b7-2289bd263b8f
-- title:
--   MInt Sum Cont
-- statement:
--   Definitions and structural lemmas for MInt Sum Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MIntSumCont.lean

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
end
end ReciprocityTheory.AnForm.M.PLAux


