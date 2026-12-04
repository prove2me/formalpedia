-- Prove2me | Definitions.hex_07.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:25.113013+00:00
-- url     : https://prove2.me/theorems/078cc2ff-f499-517e-ba22-e6d80b0a84f8
-- title:
--   Lie Divided Hom Tangent Image Base Change
-- statement:
--   Definitions and structural lemmas for Lie Divided Hom Tangent Image Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieDividedHomTangentImageBaseChange.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLieImg IsLinHom IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HeckeLieBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
end GlobalTheory.HeckeLieBC
namespace GlobalTheory.HeckeLieBC
open GlobalTheory.HeckeFrCompare (toFib_fst toFib_snd)
end GlobalTheory.HeckeLieBC


