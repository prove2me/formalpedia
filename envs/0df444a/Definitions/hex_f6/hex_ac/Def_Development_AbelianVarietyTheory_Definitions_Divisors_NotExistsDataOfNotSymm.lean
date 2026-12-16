-- Prove2me | Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:38:02.389705+00:00
-- url     : https://prove2.me/theorems/f6ac9a98-1d9f-5205-adf5-92dcc46d7ae3
-- title:
--   Not Exists Data Of Not Symm
-- statement:
--   Definitions and structural lemmas for Not Exists Data Of Not Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)
end GlobalTheory.PolDeg.TautBaseModel


