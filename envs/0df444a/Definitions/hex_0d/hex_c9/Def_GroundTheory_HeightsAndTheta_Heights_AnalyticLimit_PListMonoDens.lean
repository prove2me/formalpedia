-- Prove2me | Definitions.hex_0d.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMonoDens
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMonoDens
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:11.995071+00:00
-- url     : https://prove2.me/theorems/0dc973ec-ae9e-5ec3-b371-c009c51d24ea
-- title:
--   PList Mono Dens
-- statement:
--   Definitions and structural lemmas for PList Mono Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListMonoDens.lean

import Mathlib
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_72.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoDens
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
open Topology
open scoped ComplexOrder Matrix
open ReciprocityTheory.AnForm (levi hessC maDens)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential locDens)
end GroundTheory.Heights₂.Heights.AnalyticLimit


