-- Prove2me | Definitions.hex_0b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsUniformisedBySum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductUniformisedGroupsUniformisedBySum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:17.4191+00:00
-- url     : https://prove2.me/theorems/0bd37950-3dea-56f3-b88c-ed456bfbf7ea
-- title:
--   Product Uniformised Groups Uniformised By Sum
-- statement:
--   Definitions and structural lemmas for Product Uniformised Groups Uniformised By Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductUniformisedGroupsUniformisedBySum.lean

import Mathlib
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProdUnif
import Definitions.hex_df.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroupsStatement
import Definitions.hex_33.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeClsPullHom
import Definitions.hex_df.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GAdjSndOfIsProdUnif
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfTorusHomOfZero
import Definitions.hex_a1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomLiftOneId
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
namespace GlobalTheory.MumProdUnifSum
end GlobalTheory.MumProdUnifSum


