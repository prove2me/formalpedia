-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.isClosed_GU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:56:34.743889+00:00
-- url     : https://prove2.me/submissions/1c032a66-1cd0-4175-ad28-d11cd9bef161

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_a3.hex_6a.Thm_GlobalTheory_CompanionTheory_IwUnit_continuous_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution {σ : L →+* L} (hv : ∀ x, Valued.v (σ x) = Valued.v x) :
    IsClosed ((GU σ n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by
  have hc : Continuous fun g : GL (Fin n) L => cT σ (g : Matrix (Fin n) (Fin n) L) := by
    unfold cT
    exact (Units.continuous_val.matrix_map (continuous_sigma hv)).matrix_transpose
  exact isClosed_eq ((hc.matrix_mul continuous_const).matrix_mul Units.continuous_val) continuous_const
end GlobalTheory.CompanionTheory.IwUnit
