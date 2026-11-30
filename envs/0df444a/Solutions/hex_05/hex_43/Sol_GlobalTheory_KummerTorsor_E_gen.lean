-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.E_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:02.038488+00:00
-- url     : https://prove2.me/submissions/a4ada3d7-7c5b-41fa-9108-fdb8cf2ae5e7

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_KummerTorsor_T_zero
import Theorems.hex_88.hex_2c.Thm_GlobalTheory_KummerTorsor_T_top
import Theorems.hex_8d.hex_a9.Thm_GlobalTheory_KummerTorsor_T_shift
import Theorems.hex_f8.hex_e4.Thm_P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d
import Theorems.hex_0e.hex_b9.Thm_GlobalTheory_KummerTorsor_shift_sum
import Theorems.hex_bf.hex_48.Thm_GlobalTheory_KummerTorsor_tw_neg_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
namespace GlobalTheory.KummerTorsor
theorem _root_.solution
    (hsw : ∀ e ℓ : L, (gen φ e ⊗ₜ[B] gen φ ℓ : Alg φ ⊗[B] Alg φ) = gen φ ℓ ⊗ₜ gen φ e)
    (c : L →₀ B) (hc : (c.sum fun f a => a • φ fun _ => f) = 1) (s : B)
    (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) (ℓ : L) :
    E φ c s (tw ζ (-g.toAdd)) * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ) =
      E φ c s (tw ζ (-g.toAdd)) * (act φ ζ hζ g (gen φ ℓ) ⊗ₜ[B] (1 : Alg φ)) := by
  have hvw : tw ζ (-g.toAdd) * tw ζ g.toAdd = 1 := by
    rw [tw_neg_mul ζ hζ, sub_self, tw_zero]
  rw [act_gen', ← TensorProduct.smul_tmul', E, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
  have h1 : ∀ j ∈ Finset.range (n + 1), (tw ζ (-g.toAdd) ^ j • T φ c j) * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ)
      = tw ζ (-g.toAdd) ^ j • (T φ c (j + 1) * (gen φ ℓ ⊗ₜ[B] (1 : Alg φ))) := by
    intro j hj
    rw [smul_mul_assoc, T_shift φ hsw c ℓ j (by simp at hj; omega)]
  rw [Finset.sum_congr rfl h1, shift_sum (tw ζ g.toAdd) (tw ζ (-g.toAdd)) hvw (tw_pow hζ _)
    (fun j => T φ c j * (gen φ ℓ ⊗ₜ[B] (1 : Alg φ))) (by simp only [T_top φ c hc, T_zero φ c hc])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_smul, mul_comm]
end GlobalTheory.KummerTorsor
