-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.lo_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:26:02.186136+00:00
-- url     : https://prove2.me/submissions/4f609422-a212-4dd2-b7d1-e2ce0c7a09b0

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Theorems.hex_9c.hex_a3.Thm_GlobalTheory_Dec_IwKC_lo_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}
namespace GlobalTheory.Dec.IwKC
theorem _root_.solution {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsLo a) (hu : IsUnit a) : IsLo a⁻¹ := by
  rw [lo_iff] at ha ⊢
  have := hu.invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular ha
end GlobalTheory.Dec.IwKC
