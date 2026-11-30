-- Prove2me | Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:26.859726+00:00
-- url     : https://prove2.me/theorems/82fd750f-f846-4056-91a1-21b39c658aa8
-- title:
--   Exists Is Line Bundle Iso On Open Of Restriction Iso
-- statement:
--   Definitions and structural lemmas for Exists Is Line Bundle Iso On Open Of Restriction Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLineBundleIsoOnOpenOfRestrictionIso.lean

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_6f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueLineBundles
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


