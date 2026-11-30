-- Prove2me | solution 1 for GlobalTheory.GLm.MirStep.exists_psi_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:47:18.62296+00:00
-- url     : https://prove2.me/submissions/5037f985-86e5-4ed3-83bc-457b73f06b77

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace GlobalTheory.GLm.MirStep
theorem _root_.solution {ψ : AddChar (ZMod g) ℂ} (hψ : ψ ≠ 1) {u : Fin m → ZMod g} (hu : u ≠ 0) :
    ∃ r, ψ (u ⬝ᵥ r) ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  refine ⟨Pi.single i (a / u i), ?_⟩
  rwa [dotProduct_single, mul_div_cancel₀ _ hi]
end GlobalTheory.GLm.MirStep
