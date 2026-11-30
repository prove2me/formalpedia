-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BruhatIw.trU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:12.910646+00:00
-- url     : https://prove2.me/submissions/f89cfc8c-fbfd-4226-926e-32368073c814

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatIw
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}
namespace GlobalTheory.CompanionTheory.BruhatIw
theorem _root_.solution (g h : GU σ n) : trU (g * h) = trU h * trU g := by
  apply Subtype.ext; apply Units.ext
  show (mat g * mat h).transpose = (mat h).transpose * (mat g).transpose
  rw [Matrix.transpose_mul]
end GlobalTheory.CompanionTheory.BruhatIw
