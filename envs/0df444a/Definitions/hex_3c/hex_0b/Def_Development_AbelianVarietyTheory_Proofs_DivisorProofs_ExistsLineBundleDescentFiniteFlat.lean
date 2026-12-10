-- Prove2me | Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T12:10:33.213476+00:00
-- url     : https://prove2.me/theorems/3c0b2cfe-f6e4-5e70-9d1a-b0989e00618c
-- title:
--   Exists Line Bundle Descent Finite Flat
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Descent Finite Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleDescentFiniteFlat.lean

import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFiniteStatement
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumFrameCocycleUnitStatement
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatUnitCocycleLocallyCoboundaryStatement
import Definitions.hex_aa.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatumStatement
import Definitions.hex_68.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfDescentInvariantFramesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


