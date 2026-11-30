-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.eps_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:28.473615+00:00
-- url     : https://prove2.me/submissions/059ebe57-c74a-4f74-bccd-9f6ee46c7dfd

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
import Theorems.hex_ea.hex_72.Thm_GlobalTheory_CompanionTheory_TorusChar_matrixExtendByZero_add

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution (a b : Fin (n / 2) → ℤ) (i : Fin n) : eps n (a + b) i = eps n a i + eps n b i := by
  unfold eps; rw [matrixExtendByZero_add, matrixExtendByZero_add]; ring
end GlobalTheory.CompanionTheory.TorusChar
