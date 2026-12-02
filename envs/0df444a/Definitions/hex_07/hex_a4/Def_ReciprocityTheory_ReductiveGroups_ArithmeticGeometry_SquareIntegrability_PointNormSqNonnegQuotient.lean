-- Prove2me | Definitions.hex_07.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PointNormSqNonnegQuotient
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PointNormSqNonnegQuotient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:05.901842+00:00
-- url     : https://prove2.me/theorems/07a4c8cf-bc0b-5f9c-a292-94c71d4d2348
-- title:
--   Point Norm Sq Nonneg Quotient
-- statement:
--   Definitions and structural lemmas for Point Norm Sq Nonneg Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PointNormSqNonnegQuotient.lean

import Definitions.hex_de.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TopLeSpanBf
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
def gam (hI : IsSplit P I) (n : Fin (Module.finrank ℝ (IR I)) → ℤ) : Vsp X.dim := ∑ j, n j • cp hI j
end ZM
end
end ReciprocityTheory.ChartRestriction.G.I2


