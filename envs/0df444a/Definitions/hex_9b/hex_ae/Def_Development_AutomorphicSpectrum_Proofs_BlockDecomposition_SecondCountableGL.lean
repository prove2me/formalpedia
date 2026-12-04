-- Prove2me | Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:31.59602+00:00
-- url     : https://prove2.me/theorems/9bae7cb6-f13b-54d9-9b35-8556a7720b9a
-- title:
--   Second Countable GL
-- statement:
--   Definitions and structural lemmas for Second Countable GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
namespace GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)
end GlobalTheory.CompanionTheory.LefPair
end


