-- Prove2me | Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUSetupProj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUSetupProj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:30:18.895008+00:00
-- url     : https://prove2.me/theorems/47adb5f2-f56c-5fe7-aea4-245d4444d887
-- title:
--   Exists USetup Proj
-- statement:
--   Definitions and structural lemmas for Exists USetup Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUSetupProj.lean

import Mathlib
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc.GSetup
end GlobalTheory.UPoinc.GSetup


