-- Prove2me | Definitions.hex_eb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:17:11.71652+00:00
-- url     : https://prove2.me/theorems/ebc2ae83-fbf4-581f-9408-905ff0cacb9b
-- title:
--   Lie Norm Sq Base Change
-- statement:
--   Definitions and structural lemmas for Lie Norm Sq Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieNormSqBaseChange.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl
end GlobalTheory.CompanionTheory.Ar.Fl


