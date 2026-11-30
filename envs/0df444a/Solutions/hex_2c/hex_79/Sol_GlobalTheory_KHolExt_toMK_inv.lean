-- Prove2me | solution 1 for GlobalTheory.KHolExt.toMK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:59:25.182757+00:00
-- url     : https://prove2.me/submissions/5966323f-01c3-4aba-bb40-714ea78bab0c

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.KHolExt
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.KHolExt
theorem _root_.solution (k : KG ε) : toMK k⁻¹ = star (toMK k) := by
  have hu : toMK k * star (toMK k) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 ((mem_KG ε (k : UJ ε)).1 k.2).1
  have hl : toMK k⁻¹ * toMK k = 1 := Units.inv_mul ((k : UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  calc toMK k⁻¹ = toMK k⁻¹ * (toMK k * star (toMK k)) := by rw [hu, mul_one]
    _ = star (toMK k) := by rw [← mul_assoc, hl, one_mul]
end GlobalTheory.KHolExt
