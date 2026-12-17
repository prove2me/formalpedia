-- Prove2me | Definitions.hex_15.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_HermitianDistinctLettersOrthogonal
-- name    : Development_AutomorphicArithmetic_DivisorFrames_HermitianDistinctLettersOrthogonal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:28.329516+00:00
-- url     : https://prove2.me/theorems/15701acb-0f36-5866-bee7-30dd0b1d9cea
-- title:
--   Hermitian Distinct Letters Orthogonal
-- statement:
--   Definitions and structural lemmas for Hermitian Distinct Letters Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HermitianDistinctLettersOrthogonal.lean

import Mathlib
import Definitions.hex_19.hex_7b.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsExponentialUniformization
import Definitions.hex_eb.hex_ce.Def_Development_AutomorphicArithmetic_DivisorFrames_ExponentialHermitianHolomorphic
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieHt GlobalTheory.LieRead GlobalTheory.GradedNorm GlobalTheory.Mean4O
open scoped ComplexOrder


