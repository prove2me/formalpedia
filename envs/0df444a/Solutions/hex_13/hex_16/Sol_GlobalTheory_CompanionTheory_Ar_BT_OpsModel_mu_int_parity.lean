-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mu_int_parity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:44.105557+00:00
-- url     : https://prove2.me/submissions/c0256562-3be8-48a3-8e2d-6ebc8760fc2d

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution (f : T → ℤ) (hf : f ∈ muOrder ℤ T) (s t : T) : f s % 2 = f t % 2 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨χ, rfl⟩ := hx
    rcases Int.units_eq_one_or (χ s) with h | h <;> rcases Int.units_eq_one_or (χ t) with h' | h' <;>
      simp [h, h']
  | algebraMap r => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply]; omega
  | mul x y _ _ hx hy => simp only [Pi.mul_apply]; rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
