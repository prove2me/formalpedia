-- Prove2me | Definitions.hex_cf.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ExistsFieldOfFf
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ExistsFieldOfFf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:26:00.841225+00:00
-- url     : https://prove2.me/theorems/cf67bb0b-1186-57bc-bf6e-4f8ea43ad2e5
-- title:
--   Exists Field Of Ff
-- statement:
--   Definitions and structural lemmas for Exists Field Of Ff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ExistsFieldOfFf.lean

import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end ReciprocityTheory.ChartRestriction.G.PullbackSections


