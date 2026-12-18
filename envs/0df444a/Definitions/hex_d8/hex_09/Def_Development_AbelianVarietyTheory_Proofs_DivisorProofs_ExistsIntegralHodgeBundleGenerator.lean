-- Prove2me | Definitions.hex_d8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHodgeBundleGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHodgeBundleGenerator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:58.331678+00:00
-- url     : https://prove2.me/theorems/d8096909-7064-5950-a63b-0c39c8431984
-- title:
--   Exists Integral Hodge Bundle Generator
-- statement:
--   Definitions and structural lemmas for Exists Integral Hodge Bundle Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralHodgeBundleGenerator.lean

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_d0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullback
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenSmoothOfRelativeDimensionOfGeneri
import Definitions.hex_8d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameChart
import Definitions.hex_11.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundlePullbackGenOfFrameIsGenStatement
import Definitions.hex_30.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGeneratorValuePullbackStatement
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitPullbackSemiAbelianModelIdentificationStatement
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory.SiegJoin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HodgeFrameGen
open GlobalTheory.QCoh (pullbackSections)
namespace GlobalTheory.HodgeFrameGen
end GlobalTheory.HodgeFrameGen


