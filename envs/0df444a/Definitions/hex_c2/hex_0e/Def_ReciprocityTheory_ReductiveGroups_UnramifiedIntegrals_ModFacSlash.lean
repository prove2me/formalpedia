-- Prove2me | Definitions.hex_c2.hex_0e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFacSlash
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFacSlash
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:07:55.71133+00:00
-- url     : https://prove2.me/theorems/c20e1cf5-9d1f-4f70-ad47-45b336a3397a
-- title:
--   Mod Fac Slash
-- statement:
--   Definitions and structural lemmas for Mod Fac Slash, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModFacSlash.lean

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
namespace ReciprocityTheory.ChartRestriction.L1
end ReciprocityTheory.ChartRestriction.L1


