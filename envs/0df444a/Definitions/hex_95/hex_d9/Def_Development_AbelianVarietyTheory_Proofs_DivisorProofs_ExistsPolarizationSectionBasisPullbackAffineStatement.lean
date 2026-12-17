-- Prove2me | Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationSectionBasisPullbackAffineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationSectionBasisPullbackAffineStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:59:16.976312+00:00
-- url     : https://prove2.me/theorems/95d9fed2-7d3d-5943-8e72-cd11bc1e4f1e
-- title:
--   Exists Polarization Section Basis Pullback Affine Statement
-- statement:
--   Definitions and structural lemmas for Exists Polarization Section Basis Pullback Affine Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationSectionBasisPullbackAffineStatement.lean

import Mathlib
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationSectionBasisPullbackAffine
import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEndOfEighthPowerOfPolAVPullback
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisOfPolAVPullback
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtension
import Definitions.hex_6b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithBaseFiniteContainingRootOfUnity
import Definitions.hex_16.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExists
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationPullbackStable
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


