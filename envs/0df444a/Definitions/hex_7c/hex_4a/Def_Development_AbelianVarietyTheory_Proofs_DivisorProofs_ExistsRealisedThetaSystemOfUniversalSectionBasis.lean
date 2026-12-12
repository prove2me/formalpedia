-- Prove2me | Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealisedThetaSystemOfUniversalSectionBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealisedThetaSystemOfUniversalSectionBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:26:00.14042+00:00
-- url     : https://prove2.me/theorems/7c4a94d0-fcc9-5348-bec0-55ac9810b6cf
-- title:
--   Exists Realised Theta System Of Universal Section Basis
-- statement:
--   Definitions and structural lemmas for Exists Realised Theta System Of Universal Section Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealisedThetaSystemOfUniversalSectionBasis.lean

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrime
import Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaSectionGeneratorPower
import Definitions.hex_49.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateGeometricPoint
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
namespace GlobalTheory.ThetaSBasis
end GlobalTheory.ThetaSBasis
end
end
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


