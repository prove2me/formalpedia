-- Prove2me | Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:56.169121+00:00
-- url     : https://prove2.me/theorems/4fa5c21b-50a6-5583-8c54-9f1611d8681d
-- title:
--   GJGlobal Lattice Cont
-- statement:
--   Definitions and structural lemmas for GJGlobal Lattice Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end GJGlobal
end
end GroundTheory.Automorphic


