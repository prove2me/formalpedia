-- Prove2me | Definitions.hex_30.hex_28.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:25:17.373914+00:00
-- url     : https://prove2.me/theorems/3028f1f3-347c-5740-aa74-b75ca4f46b1e
-- title:
--   GJGlobal Lattice Summable
-- statement:
--   Definitions and structural lemmas for GJGlobal Lattice Summable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeSummable.lean

import Mathlib
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end GJGlobal
end
end GroundTheory.Automorphic


