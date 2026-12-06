-- Prove2me | Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T17:49:34.262853+00:00
-- url     : https://prove2.me/theorems/c71f3820-67ef-5858-ba48-d8404121b4ad
-- title:
--   GJStandard LEngine
-- statement:
--   Definitions and structural lemmas for GJStandard LEngine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEngine.lean

import Mathlib
import Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end GJStandardL
end
end GroundTheory.Automorphic


