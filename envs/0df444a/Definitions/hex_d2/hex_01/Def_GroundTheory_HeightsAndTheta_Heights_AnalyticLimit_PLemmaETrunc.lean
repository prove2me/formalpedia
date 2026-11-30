-- Prove2me | Definitions.hex_d2.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETrunc
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETrunc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:41.65079+00:00
-- url     : https://prove2.me/theorems/d201b270-8a78-5d32-b035-fe82c8757e18
-- title:
--   PLemma ETrunc
-- statement:
--   Definitions and structural lemmas for PLemma ETrunc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETrunc.lean

import Mathlib
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
import Definitions.hex_2e.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListProductMass
import Definitions.hex_24.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncSmooth
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous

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
open ReciprocityTheory.AnForm.A (regMax tmax regMax_thm)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh isPotentialAdd isPotential_ofFun
  st_smooth_continuous)
end GroundTheory.Heights₂.Heights.AnalyticLimit


