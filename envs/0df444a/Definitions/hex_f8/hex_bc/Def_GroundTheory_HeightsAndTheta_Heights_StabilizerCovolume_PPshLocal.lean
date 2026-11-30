-- Prove2me | Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:23.33466+00:00
-- url     : https://prove2.me/theorems/f8bc472f-387e-56b4-8eb3-231d66b646da
-- title:
--   PPsh Local
-- statement:
--   Definitions and structural lemmas for PPsh Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}
end
end GroundTheory.Heights₂.Heights.NineStatements


