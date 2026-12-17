-- Prove2me | Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConjugateInvariantWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConjugateInvariantWeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:11.649489+00:00
-- url     : https://prove2.me/theorems/d76b20a8-18a0-57ad-b873-17234d972d0f
-- title:
--   Exists Smooth Conjugate Invariant Weight
-- statement:
--   Definitions and structural lemmas for Exists Smooth Conjugate Invariant Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothConjugateInvariantWeight.lean

import Mathlib
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNorms
import Definitions.hex_26.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInduced
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Definitions.hex_2a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothHermitianMetricProjectiveVariety
import Definitions.hex_69.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSmoothAtGeneratorStatement
import Definitions.hex_f5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinationMetricLocalExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ModelTwistLift
end GlobalTheory.ModelTwistLift


