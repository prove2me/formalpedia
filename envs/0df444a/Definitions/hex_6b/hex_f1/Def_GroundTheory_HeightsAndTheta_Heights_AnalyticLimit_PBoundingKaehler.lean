-- Prove2me | Definitions.hex_6b.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBoundingKaehler
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBoundingKaehler
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:55.460544+00:00
-- url     : https://prove2.me/theorems/6bf1629f-1f75-59ae-9677-1596df0c7c58
-- title:
--   PBounding Kaehler
-- statement:
--   Definitions and structural lemmas for PBounding Kaehler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBoundingKaehler.lean

import Mathlib
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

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
open ReciprocityTheory.AnForm (levi levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


