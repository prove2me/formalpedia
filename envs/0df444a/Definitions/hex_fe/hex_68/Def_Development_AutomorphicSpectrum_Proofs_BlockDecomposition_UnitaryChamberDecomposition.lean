-- Prove2me | Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryChamberDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryChamberDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:12.805096+00:00
-- url     : https://prove2.me/theorems/fe681d5d-0eee-52af-9c47-80a111248cfa
-- title:
--   Unitary Chamber Decomposition
-- statement:
--   Definitions and structural lemmas for Unitary Chamber Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
namespace GlobalTheory.CompanionTheory.ChamberInd
variable {m : ℕ}
def nrm (χ : Fin m → ℂˣ) : Fin m → ℝ := fun i => ‖(χ i : ℂ)‖
def wt (a : Fin m → ℝ) : ℝ := ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * Real.log (a i)
end GlobalTheory.CompanionTheory.ChamberInd
end


