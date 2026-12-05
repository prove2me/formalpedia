-- Prove2me | Definitions.hex_95.hex_c9.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLPartial
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T22:59:23.98762+00:00
-- url     : https://prove2.me/theorems/95c96e6a-2bdc-5f49-8fa1-3ec9f6409b8f
-- title:
--   GJStandard LPartial
-- statement:
--   Definitions and structural lemmas for GJStandard LPartial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLPartial.lean

import Mathlib
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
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
set_option linter.unusedSectionVars false
section Continuity
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Continuity
section Partial
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Partial
section Main
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Main
end GJStandardL
end
end GroundTheory.Automorphic


