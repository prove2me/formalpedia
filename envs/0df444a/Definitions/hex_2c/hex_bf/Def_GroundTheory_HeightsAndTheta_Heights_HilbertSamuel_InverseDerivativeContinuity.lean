-- Prove2me | Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:45.858763+00:00
-- url     : https://prove2.me/theorems/2cbf0251-a7f6-5f92-958e-ea065eb8a9e7
-- title:
--   Inverse Derivative Continuity
-- statement:
--   Definitions and structural lemmas for Inverse Derivative Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace G1
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end G1
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


