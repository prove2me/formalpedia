-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.kummerTensorEvalAction_powerRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:39.972407+00:00
-- url     : https://prove2.me/submissions/9e4ed541-cdd3-434b-acec-af48836e6e6d

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_23.hex_94.Thm_GlobalTheory_KummerTorsor_gen_pow
import Theorems.hex_4e.hex_dc.Thm_GlobalTheory_KummerTorsor_ev_tmul
import Theorems.hex_f8.hex_e4.Thm_P2M_GlobalTheory_KummerTorsor_act_gen__85736e1f555d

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
theorem _root_.solution (c : L →₀ B) (hc : (c.sum fun f a => a • φ fun _ => f) = 1)
    (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) (j : ℕ) (hj : j ≤ n + 1) :
    ev φ ζ hζ g (T φ c j) = algebraMap B (Alg φ) (tw ζ g.toAdd ^ j) := by
  rw [T, map_finsuppSum]
  calc (c.sum fun f a => ev φ ζ hζ g (a • ((gen φ f ^ (n + 1 - j)) ⊗ₜ[B] (gen φ f ^ j))))
      = c.sum (fun f a => algebraMap B (Alg φ) (tw ζ g.toAdd ^ j * (a • φ fun _ => f))) := by
        refine Finsupp.sum_congr fun f _ => ?_
        rw [map_smul, ev_tmul, map_pow, act_gen', smul_pow, mul_smul_comm, ← pow_add,
          Nat.sub_add_cancel hj, gen_pow, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
          Algebra.smul_def, mul_left_comm]
    _ = algebraMap B (Alg φ) (tw ζ g.toAdd ^ j * c.sum fun f a => a • φ fun _ => f) := by
        rw [Finsupp.mul_sum, map_finsuppSum]
    _ = _ := by rw [hc, mul_one]
end GlobalTheory.KummerTorsor
