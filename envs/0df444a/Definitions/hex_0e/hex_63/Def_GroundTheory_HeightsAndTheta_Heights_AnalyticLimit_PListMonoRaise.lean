-- Prove2me | Definitions.hex_0e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMonoRaise
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMonoRaise
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:33:41.308892+00:00
-- url     : https://prove2.me/theorems/0e63e6eb-8e8c-569c-b782-2101e06e6ea3
-- title:
--   PList Mono Raise
-- statement:
--   Definitions and structural lemmas for PList Mono Raise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListMonoRaise.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_06.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoRaise
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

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
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential potSmoothAt)
end GroundTheory.Heights₂.Heights.AnalyticLimit


