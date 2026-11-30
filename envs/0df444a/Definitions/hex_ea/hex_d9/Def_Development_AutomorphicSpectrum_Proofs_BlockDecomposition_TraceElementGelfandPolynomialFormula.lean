-- Prove2me | Definitions.hex_ea.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:38:54.23253+00:00
-- url     : https://prove2.me/theorems/ead95e20-3eef-49f8-ba12-31a075b9c86f
-- title:
--   Trace Element Gelfand Polynomial Formula
-- statement:
--   Definitions and structural lemmas for Trace Element Gelfand Polynomial Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceElementGelfandPolynomialFormula.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_94.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetAddOnesField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.GelfRec
open Polynomial Matrix
noncomputable def entrySum {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ[X]) (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) : ℂ[X] :=
  ∑ a, ∑ b, (E * (A ^ k).map C) a b
end GlobalTheory.CompanionTheory.GelfRec


