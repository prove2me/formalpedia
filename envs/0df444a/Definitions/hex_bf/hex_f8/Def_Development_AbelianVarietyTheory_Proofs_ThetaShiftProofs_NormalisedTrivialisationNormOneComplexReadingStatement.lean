-- Prove2me | Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormalisedTrivialisationNormOneComplexReadingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormalisedTrivialisationNormOneComplexReadingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:34:08.054101+00:00
-- url     : https://prove2.me/theorems/bff889b1-340e-5d2c-9680-aabdd1d98f64
-- title:
--   Normalised Trivialisation Norm One Complex Reading Statement
-- statement:
--   Definitions and structural lemmas for Normalised Trivialisation Norm One Complex Reading Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NormalisedTrivialisationNormOneComplexReadingStatement.lean

import Mathlib
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormalisedTrivialisationNormOneComplexReading
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries


