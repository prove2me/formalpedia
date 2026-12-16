-- Prove2me | Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:44:33.794651+00:00
-- url     : https://prove2.me/theorems/fcd6748b-57ec-528c-b8ed-95f68b9bc510
-- title:
--   Rational Squaring Paths Rigid Of Fibre
-- statement:
--   Definitions and structural lemmas for Rational Squaring Paths Rigid Of Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidOfFibre.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_e8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMapFieldCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
namespace GlobalTheory.Nef
end GlobalTheory.Nef


