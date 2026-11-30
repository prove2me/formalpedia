-- Prove2me | Definitions.hex_3a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:46:54.600898+00:00
-- url     : https://prove2.me/theorems/3a6ba1f8-5713-54b7-adfe-8f87de3c7e72
-- title:
--   PTwo Block Module Cycle
-- statement:
--   Definitions and structural lemmas for PTwo Block Module Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean

import Mathlib
import Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace TwoBlockModuleCycleAlt
section General
variable {K : Type} {ι : K → Type} {τ : Type}
end General
section TwoBlock
variable {Ω : Type} [Field Ω] {κ : Type}
end TwoBlock
end TwoBlockModuleCycleAlt
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


