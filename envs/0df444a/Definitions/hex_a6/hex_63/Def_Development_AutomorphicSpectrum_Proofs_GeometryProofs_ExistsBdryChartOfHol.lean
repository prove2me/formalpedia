-- Prove2me | Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:09:13.522484+00:00
-- url     : https://prove2.me/theorems/a663f0c8-f1be-59c1-b051-5de9daa2bae1
-- title:
--   Exists Bdry Chart Of Hol
-- statement:
--   Definitions and structural lemmas for Exists Bdry Chart Of Hol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBdryChartOfHol.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
namespace HolChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end HolChart
end GlobalTheory.CompanionTheory.Ar.Flat


