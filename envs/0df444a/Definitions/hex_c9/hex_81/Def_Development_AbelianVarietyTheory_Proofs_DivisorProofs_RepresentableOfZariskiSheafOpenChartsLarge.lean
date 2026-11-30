-- Prove2me | Definitions.hex_c9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLarge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLarge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:22.69615+00:00
-- url     : https://prove2.me/theorems/c981666a-6189-5a11-9744-5330666d5b57
-- title:
--   Representable Of Zariski Sheaf Open Charts Large
-- statement:
--   Definitions and structural lemmas for Representable Of Zariski Sheaf Open Charts Large, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOfZariskiSheafOpenChartsLarge.lean

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_b1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalOfZariskiSheafOpenChartsStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOfSeparatedPresheafOpenChartsStatement
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartsRepresentedFunctorOpenCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


