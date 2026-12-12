-- Prove2me | Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegenerationFirstFactorAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegenerationFirstFactorAdjoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:44.487564+00:00
-- url     : https://prove2.me/theorems/d06b0924-8009-5205-bbc2-a45db86897e6
-- title:
--   Product Degeneration First Factor Adjoint
-- statement:
--   Definitions and structural lemmas for Product Degeneration First Factor Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDegenerationFirstFactorAdjoint.lean

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_ff.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomSectionOfProdTrivialStatement
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusionStatement
import Definitions.hex_96.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSumStatement
import Definitions.hex_b2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateCompStatement
import Definitions.hex_78.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeBundleIsoExternalTensorFirstFactorStatement
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIsoStatement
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
namespace GlobalTheory.MumProd
end GlobalTheory.MumProd


