-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinAlg.transpose_fromCols_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:41:23.135797+00:00
-- url     : https://prove2.me/submissions/75754012-6f74-4b0d-b566-ca3fb1a81fdd

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_68.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoBasesComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinAlg
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinAlg
theorem _root_.solution {ι κ μ : Type} (f : ι → Fin n → K) (g : κ → Fin n → K)
    (h : μ → Fin n → K) :
    (fromCols (of f)ᵀ (fromCols (of g)ᵀ (of h)ᵀ))ᵀ = of (Sum.elim f (Sum.elim g h)) := by
  ext i j
  rcases i with i | i | i <;> rfl
end GlobalTheory.CompanionTheory.LinAlg
