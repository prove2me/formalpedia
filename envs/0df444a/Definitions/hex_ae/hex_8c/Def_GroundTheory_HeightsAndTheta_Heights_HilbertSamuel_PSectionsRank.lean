-- Prove2me | Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:50.082405+00:00
-- url     : https://prove2.me/theorems/ae8c5734-b736-50b5-b961-57146451a1aa
-- title:
--   PSections Rank
-- statement:
--   Definitions and structural lemmas for PSections Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean

import Mathlib
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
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
open scoped Pointwise
noncomputable section
namespace SectionsRank
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}
end SectionsRank
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


