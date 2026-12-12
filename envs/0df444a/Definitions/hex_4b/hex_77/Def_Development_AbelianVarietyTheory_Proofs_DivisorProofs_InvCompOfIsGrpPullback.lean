-- Prove2me | Definitions.hex_4b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvCompOfIsGrpPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvCompOfIsGrpPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:15:01.710625+00:00
-- url     : https://prove2.me/theorems/4b771101-2fcf-5fc1-b158-325aae734f65
-- title:
--   Inv Comp Of Is Grp Pullback
-- statement:
--   Definitions and structural lemmas for Inv Comp Of Is Grp Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvCompOfIsGrpPullback.lean

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_87.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIsoOfGenericIsoNormalLocalBase
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SymSpread
end GlobalTheory.SymSpread


