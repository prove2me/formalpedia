-- Prove2me | solution 1 for GlobalTheory.KZ.BettiB.Add.kum_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:31.105451+00:00
-- url     : https://prove2.me/submissions/7f79b40e-71f3-40ca-b077-9354a86afa8e

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
import Theorems.hex_f0.hex_23.Thm_GlobalTheory_KZ_BettiB_Add_mem_gamma_of_dvd
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_KZ_BettiB_Add_exp_val_add
import Theorems.hex_67.hex_6f.Thm_GlobalTheory_KZ_BettiB_Add_germ_mul_ne_zero
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_KZ_BettiB_Add_cls_mul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB GlobalTheory.KZ.BettiB.Add
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.BettiB.Add
theorem _root_.solution (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ) {x x' : X.Khat l} {χ χ' : SL(2, ℤ) → ZMod (l ^ n)}
    (h : H3.Kum X l n x χ) (h' : H3.Kum X l n x' χ') : H3.Kum X l n (x + x') (χ + χ') := by
  obtain ⟨f, a, b, M, hM, hx, ⟨ha, hb, hb0, hr⟩, hδ⟩ := h
  obtain ⟨f', a', b', M', hM', hx', ⟨ha', hb', hb0', hr'⟩, hδ'⟩ := h'
  refine ⟨f * f', a * a', b * b', M * M', Nat.mul_pos hM hM', ?_,
    ⟨ha.mul ha', hb.mul hb', germ_mul_ne_zero hb hb' hb0 hb0', ?_⟩, ?_⟩
  · rw [map_add, hx, hx', cls_mul]
  · rw [Units.val_mul, map_mul, Filter.Germ.coe_mul, Filter.Germ.coe_mul, mul_pow, mul_pow, ← hr, ← hr']
    ring
  · intro δ hδM z hz
    have e1 := hδ δ (mem_gamma_of_dvd (dvd_mul_right M M') hδM) z hz
    have e2 := hδ' δ (mem_gamma_of_dvd (dvd_mul_left M' M) hδM) z hz
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [exp_val_add]
    linear_combination (a' (mob (ofSL δ) z) * b' z) * e1 +
      (Complex.exp (2 * Real.pi * Complex.I * (((χ δ).val : ℕ) : ℂ) / ((l : ℂ) ^ n)) *
        (a z * b (mob (ofSL δ) z))) * e2
end GlobalTheory.KZ.BettiB.Add
