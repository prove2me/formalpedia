-- Prove2me | Definitions.hex_74.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T00:24:45.863529+00:00
-- url     : https://prove2.me/theorems/743b0a91-dd0c-5225-8777-3fb9987ae25e
-- title:
--   Cm Elliptic Curve Is Pure Hodge Endomorphism Base Change
-- statement:
--   Definitions and structural lemmas for Cm Elliptic Curve Is Pure Hodge Endomorphism Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmEllipticCurveIsPureHodgeEndomorphismBaseChange.lean

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationCrystalFormPerfectSelfAnnihila
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.PureLift GlobalTheory.DeRham GlobalTheory.Cris GlobalTheory.CatCoh GlobalTheory.GrpTangent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PureLift
end GlobalTheory.PureLift


