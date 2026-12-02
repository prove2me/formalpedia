-- Prove2me | Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:39:16.652867+00:00
-- url     : https://prove2.me/theorems/a01f7f7e-b721-58bd-8745-24a674ee229b
-- title:
--   Cont Diff At Of Diff
-- statement:
--   Definitions and structural lemmas for Cont Diff At Of Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
section Deriv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Deriv
section Pi
variable {E : Type} [Field E] [NumberField E]
end Pi
section Log
variable {E : Type} [Field E] [NumberField E]
end Log
end Formalism.L2.Pj.I2FramePointLemmas


