-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.ev_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:44.820561+00:00
-- url     : https://prove2.me/submissions/113bad47-a9bc-47ee-adaf-b0a9426d07d4

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_2c.hex_5e.Thm_GlobalTheory_KummerTorsor_kummerTensorEvalAction_powerRatio
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_KummerTorsor_geom_zero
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
theorem _root_.solution (c : L →₀ B) (hc : (c.sum fun f a => a • φ fun _ => f) = 1) (s : B)
    (hs : s * ((n + 1 : ℕ) : B) = 1) (ζ : B) (hζ : ζ ^ (n + 1) = 1)
    (hk : ∀ k : ℕ, 0 < k → k < n + 1 → IsUnit (1 - ζ ^ k))
    (g h : Multiplicative (ZMod (n + 1))) :
    ev φ ζ hζ g (E φ c s (tw ζ (-h.toAdd))) = if g = h then 1 else 0 := by
  have h1 : ev φ ζ hζ g (E φ c s (tw ζ (-h.toAdd))) = algebraMap B (Alg φ)
      (s * ∑ j ∈ Finset.range (n + 1), tw ζ (g.toAdd - h.toAdd) ^ j) := by
    rw [E, map_smul, map_sum, Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, kummerTensorEvalAction_powerRatio φ c hc ζ hζ g j (by simp at hj; omega), ← tw_neg_mul ζ hζ, mul_pow,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
  rw [h1]
  split_ifs with hgh
  · subst hgh
    simp only [sub_self, tw_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [hs, map_one]
  · have hne : g.toAdd - h.toAdd ≠ 0 := by
      intro h0; exact hgh (Multiplicative.toAdd.injective (sub_eq_zero.1 h0))
    rw [geom_zero (tw ζ (g.toAdd - h.toAdd)) (tw_pow hζ _)
      (hk _ ((ZMod.val_pos).2 hne) (ZMod.val_lt _)), mul_zero, map_zero]
end GlobalTheory.KummerTorsor
