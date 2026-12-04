-- Prove2me | Definitions.hex_d1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedSectionTendstoConstantTermImaginaryFlow
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedSectionTendstoConstantTermImaginaryFlow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:47:56.625593+00:00
-- url     : https://prove2.me/theorems/d1bfd31c-bba2-59d1-a7c5-472c04f06511
-- title:
--   Bounded Section Tendsto Constant Term Imaginary Flow
-- statement:
--   Definitions and structural lemmas for Bounded Section Tendsto Constant Term Imaginary Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoundedSectionTendstoConstantTermImaginaryFlow.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_f0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjCauchyBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
namespace GlobalTheory.HeckeEx
end GlobalTheory.HeckeEx


