-- Prove2me | Definitions.hex_d5.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:42:04.819424+00:00
-- url     : https://prove2.me/theorems/d5e8a32c-7e3d-5799-81ee-4b73cc723890
-- title:
--   Swap Twist Compact Part In Prod Statement
-- statement:
--   Definitions and structural lemmas for Swap Twist Compact Part In Prod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwapTwistCompactPartInProdStatement.lean

import Mathlib
import Definitions.hex_2f.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProd
import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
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


