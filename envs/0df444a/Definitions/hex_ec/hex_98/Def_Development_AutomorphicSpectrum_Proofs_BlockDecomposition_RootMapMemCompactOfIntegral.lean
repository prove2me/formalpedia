-- Prove2me | Definitions.hex_ec.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:47.319125+00:00
-- url     : https://prove2.me/theorems/ec98f7ef-15fc-52f7-bb2b-c92980f01ebb
-- title:
--   Root Map Mem Compact Of Integral
-- statement:
--   Definitions and structural lemmas for Root Map Mem Compact Of Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootMapMemCompactOfIntegral.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
noncomputable section
namespace GlobalTheory.CompanionTheory.SwapRoot
section RootInt
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
end RootInt
end GlobalTheory.CompanionTheory.SwapRoot
end


