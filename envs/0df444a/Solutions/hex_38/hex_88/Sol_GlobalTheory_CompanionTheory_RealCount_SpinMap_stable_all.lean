-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.SpinMap.stable_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:05:56.734376+00:00
-- url     : https://prove2.me/submissions/0802567a-7999-482d-a5bc-ae1b1d21177e

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
import Theorems.hex_72.hex_57.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_range_le
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_stable_word

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RealCount.SpinMap
theorem _root_.solution {S : Fin n → Fin n → Module.End ℂ V} (hS : Formalism.REAL.GlRel S) (q : V)
    (hd : ∀ a, ∃ m : ℂ, S a a q = m • q) (hl : ∀ a b, a < b → S b a q = 0) (a b : Fin n) {r : V}
    (hr : r ∈ LinearMap.range (lowL (tw S) q)) : S a b r ∈ LinearMap.range (lowL (tw S) q) := by
  have : LinearMap.range (lowL (tw S) q) ≤ (LinearMap.range (lowL (tw S) q)).comap (S a b) :=
    range_le _ q _ fun l => stable_word hS q hd hl l.1 l.2 a b
  exact this hr
end GlobalTheory.CompanionTheory.RealCount.SpinMap
