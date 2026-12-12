-- Prove2me | Definitions.hex_ec.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDataFirstFactorAdjointPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDataFirstFactorAdjointPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:49.378069+00:00
-- url     : https://prove2.me/theorems/ec1391f5-1f5b-5cf5-8a70-680f2749be95
-- title:
--   Product Data First Factor Adjoint Pair
-- statement:
--   Definitions and structural lemmas for Product Data First Factor Adjoint Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDataFirstFactorAdjointPair.lean

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomSectionOfProdTrivial
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusion
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSum
import Definitions.hex_8f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateComp
import Definitions.hex_04.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeBundleIsoExternalTensorFirstFactor
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
noncomputable section
namespace GlobalTheory.MumProdAdj
end GlobalTheory.MumProdAdj


