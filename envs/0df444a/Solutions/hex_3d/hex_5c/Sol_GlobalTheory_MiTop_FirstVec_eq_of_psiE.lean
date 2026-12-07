-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.eq_of_psiE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:55:33.029476+00:00
-- url     : https://prove2.me/submissions/92e5b0b6-7ffe-4001-9a69-6aac7feb3226

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (hψ : ∃ s, psiE ψ s ≠ 1) {x y : AE D} (hx : x ∈ (incA D).range) (hy : y ∈ (incA D).range)
    (h : ∀ s, psiE ψ (s * x) = psiE ψ (s * y)) : x = y := by
  obtain ⟨t, ht⟩ := sub_mem hx hy
  by_contra hne
  have ht0 : t ≠ 0 := fun e => hne (by rw [← sub_eq_zero, ← ht, e, map_zero])
  obtain ⟨s, hs⟩ := hψ
  have hadd : ∀ a b, psiE ψ (a + b) = psiE ψ a * psiE ψ b := fun a b => by
    unfold psiE; rw [map_add, AddChar.map_add_eq_mul]
  have h0 : psiE ψ (0 : AE D) = 1 := by unfold psiE; rw [map_zero, AddChar.map_zero_eq_one]
  apply hs
  have e1 : s * incA D t⁻¹ * x = s + s * incA D t⁻¹ * y := by
    have : x = incA D t + y := by rw [ht]; ring
    rw [this, mul_add, mul_assoc s _ (incA D t), ← map_mul, inv_mul_cancel₀ ht0, map_one, mul_one]
  have e2 := h (s * incA D t⁻¹)
  rw [e1, hadd] at e2
  have e3 := hadd (s * incA D t⁻¹ * y) (-(s * incA D t⁻¹ * y))
  rw [add_neg_cancel, h0] at e3
  exact (mul_eq_right₀ (left_ne_zero_of_mul_eq_one e3.symm)).1 e2
end GlobalTheory.MiTop.FirstVec
