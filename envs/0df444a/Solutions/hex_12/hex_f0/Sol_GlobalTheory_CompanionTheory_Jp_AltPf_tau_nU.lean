-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.tau_nU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:02.863573+00:00
-- url     : https://prove2.me/submissions/116d5d61-bb33-49d6-b0d7-a89d44b21a9b

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_3e.hex_3c.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_scM_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (w : Lˣ) (y : Matrix (Fin n) (Fin n) L) :
    tauM w * nU y = nU ((w⁻¹ : Lˣ).1 • y) * tauM w := by
  apply Units.ext
  simp [tauM, pM, nU, fromBlocks_multiply, scM_val, Matrix.smul_mul, smul_smul]
end GlobalTheory.CompanionTheory.Jp.AltPf
