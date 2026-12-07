-- Prove2me | Definitions.hex_ad.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPowMemAndSpaceVLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPowMemAndSpaceVLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:49:50.849391+00:00
-- url     : https://prove2.me/theorems/ad01820d-49f8-5eff-b1e4-5173c74e5232
-- title:
--   Mul Pow Mem And Space VLe
-- statement:
--   Definitions and structural lemmas for Mul Pow Mem And Space VLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPowMemAndSpaceVLe.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
namespace GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.HSCore


