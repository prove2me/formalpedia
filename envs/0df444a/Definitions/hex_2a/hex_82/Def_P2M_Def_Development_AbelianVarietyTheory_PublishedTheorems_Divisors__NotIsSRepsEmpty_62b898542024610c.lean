-- Prove2me | Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:20.08327+00:00
-- url     : https://prove2.me/theorems/2a8293c1-95e0-5eee-94cc-a2d01d9db2aa
-- title:
--   Not Is SReps Empty
-- statement:
--   Definitions and structural lemmas for Not Is SReps Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.SUVol.TamModel


