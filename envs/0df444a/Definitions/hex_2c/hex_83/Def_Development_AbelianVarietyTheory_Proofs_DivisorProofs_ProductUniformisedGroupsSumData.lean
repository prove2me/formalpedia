-- Prove2me | Definitions.hex_2c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsSumData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:50:50.968117+00:00
-- url     : https://prove2.me/theorems/2c836aae-944f-50fc-8216-cb12cd76c35a
-- title:
--   Product Uniformised Groups Sum Data
-- statement:
--   Definitions and structural lemmas for Product Uniformised Groups Sum Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductUniformisedGroupsSumData.lean

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSumStatement
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianTensorOverSchemeStatement
import Definitions.hex_68.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDataFirstFactorAdjointPairStatement
import Definitions.hex_25.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDegDataSecondFactorInclProjAdjointStatement
import Definitions.hex_af.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsUniformisedBySumStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
namespace GlobalTheory.MumProd
end GlobalTheory.MumProd


