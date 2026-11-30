-- Prove2me | Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConj
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:23:19.008216+00:00
-- url     : https://prove2.me/theorems/042093d6-076f-50b0-a1a7-23ab350e166c
-- title:
--   Reflection Root Diagonal Conj
-- statement:
--   Definitions and structural lemmas for Reflection Root Diagonal Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean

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
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
namespace GlobalTheory.CompanionTheory.SwapRoot.Torus
section Mat
variable {L : Type} [Field L] {n : ℕ}
def dS (a : ℕ) (h : 2 * (a + 2) ≤ n) (d : Fin n → L) (k : Fin n) : L :=
  if k = cI n a h 0 then d (cI n a h 1) else if k = cI n a h 1 then d (cI n a h 0) else
  if k = cJ n a h 0 then d (cJ n a h 1) else if k = cJ n a h 1 then d (cJ n a h 0) else d k
end Mat
section Ord
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Ord
end GlobalTheory.CompanionTheory.SwapRoot.Torus
end


