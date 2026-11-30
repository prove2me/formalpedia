-- Prove2me | Definitions.hex_44.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfPerfect
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfPerfect
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:38:05.227845+00:00
-- url     : https://prove2.me/theorems/44c053f7-a6b8-4b16-9504-8a0ef804bee5
-- title:
--   KTriv Of Perfect
-- statement:
--   Definitions and structural lemmas for KTriv Of Perfect, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KTrivOfPerfect.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.PerfectTensorKernel
open GlobalTheory.CechPic GlobalTheory.HermTensorKernel GlobalTheory.Serre
end GlobalTheory.PerfectTensorKernel


