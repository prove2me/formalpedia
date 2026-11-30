-- Prove2me | Definitions.hex_1e.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormula
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:44.291874+00:00
-- url     : https://prove2.me/theorems/1edb6f6f-275d-566a-9b56-d89961a83e91
-- title:
--   Kronecker Character Period Formula
-- statement:
--   Definitions and structural lemmas for Kronecker Character Period Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KroneckerCharacterPeriodFormula.lean

import Mathlib
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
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
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl.TopLL
end GlobalTheory.CompanionTheory.Ar.Fl.TopLL


