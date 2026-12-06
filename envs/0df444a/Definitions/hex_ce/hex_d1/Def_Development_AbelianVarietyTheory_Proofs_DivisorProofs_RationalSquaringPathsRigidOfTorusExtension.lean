-- Prove2me | Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfTorusExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfTorusExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:17.78251+00:00
-- url     : https://prove2.me/theorems/ced13696-d002-580c-b937-f0506ac285e9
-- title:
--   Rational Squaring Paths Rigid Of Torus Extension
-- statement:
--   Definitions and structural lemmas for Rational Squaring Paths Rigid Of Torus Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidOfTorusExtension.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_8b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalSquaringPathsBaseChangeAndHomStatement
import Definitions.hex_83.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfProperCharZeroStatement
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecInjectiveRingMapCancellationStatement
import Definitions.hex_ac.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusRationalSquaringPathsRigidCharZeroStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef.TorExt
end GlobalTheory.Nef.TorExt
namespace GlobalTheory.Nef
end GlobalTheory.Nef


