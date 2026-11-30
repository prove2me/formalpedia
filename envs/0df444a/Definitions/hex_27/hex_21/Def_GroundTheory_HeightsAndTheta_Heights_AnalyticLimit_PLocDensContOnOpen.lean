-- Prove2me | Definitions.hex_27.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLocDensContOnOpen
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLocDensContOnOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:09.616923+00:00
-- url     : https://prove2.me/theorems/2721b8f8-4bed-584a-894c-7f52089e7073
-- title:
--   PLoc Dens Cont On Open
-- statement:
--   Definitions and structural lemmas for PLoc Dens Cont On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLocDensContOnOpen.lean

import Mathlib
import Definitions.hex_29.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLocDensContOnOpen
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_AnForm_M_maDens_congr_hessC
import Theorems.hex_78.hex_91.Thm_ReciprocityTheory_AnForm_M_maDens_continuousOn
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_M_potSmoothOn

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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential locDens potSmoothOn hessCGerm maDens_congr_hessC
  maDens_continuousOn)
end GroundTheory.Heights₂.Heights.AnalyticLimit


