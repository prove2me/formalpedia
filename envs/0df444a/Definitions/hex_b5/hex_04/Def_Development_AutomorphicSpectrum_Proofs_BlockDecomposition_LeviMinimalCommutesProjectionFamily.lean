-- Prove2me | Definitions.hex_b5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalCommutesProjectionFamily
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalCommutesProjectionFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:22.382975+00:00
-- url     : https://prove2.me/theorems/b5043bf4-5344-5bdc-b6fe-a70e01a22fdb
-- title:
--   Levi Minimal Commutes Projection Family
-- statement:
--   Definitions and structural lemmas for Levi Minimal Commutes Projection Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalCommutesProjectionFamily.lean

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.ParCocompact.LeviComm
section Ring
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {Xm Ym : Matrix (Fin n) (Fin r) R}
end Ring
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.CompanionTheory.ParCocompact.LeviComm
end


