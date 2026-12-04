-- Prove2me | Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:22.998278+00:00
-- url     : https://prove2.me/theorems/57dddc25-af73-51dc-9bcb-fa01b5266aa8
-- title:
--   Is Compact Of Bounded
-- statement:
--   Definitions and structural lemmas for Is Compact Of Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
namespace GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _
def lag (z : Fin n → ℂ) (i : Fin n) : ℂ[X] := Lagrange.basis Finset.univ (fun k => z k ^ 2) i
def tr (z : Fin n → ℂ) (i : Fin n) (y : GL (Fin n) ℂ) : ℂ :=
  trace (aeval ((y * θ y).val) (lag z i) * y.val)
def twy (x d : GL (Fin n) ℂ) : GL (Fin n) ℂ := x⁻¹ * d * θ x
end GlobalTheory.CompanionTheory.DiagProperProof


