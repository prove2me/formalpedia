-- Prove2me | Definitions.hex_e1.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAll
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:44.75886+00:00
-- url     : https://prove2.me/theorems/e1042c4e-fec3-514e-8739-369bdad6aa5d
-- title:
--   Rational Element Integral Almost All
-- statement:
--   Definitions and structural lemmas for Rational Element Integral Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalElementIntegralAlmostAll.lean

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
namespace GlobalTheory.CompanionTheory.LocalHypotheses
end GlobalTheory.CompanionTheory.LocalHypotheses


