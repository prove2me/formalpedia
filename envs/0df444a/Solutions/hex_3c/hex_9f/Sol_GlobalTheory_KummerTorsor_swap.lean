-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:34.343437+00:00
-- url     : https://prove2.me/submissions/211c9fc7-8d20-4c61-909b-b1be8cca31b6

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_KummerTorsor_smul_gen
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_KummerTorsor_one_mem_span_pow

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
theorem _root_.solution (hφ : ∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) (e ℓ : L) :
    (gen φ e ⊗ₜ[B] gen φ ℓ : Alg φ ⊗[B] Alg φ) = gen φ ℓ ⊗ₜ gen φ e := by
  have key : ∀ f a b : L, ((φ fun _ => f) ^ 2) • (gen φ a ⊗ₜ[B] gen φ b : Alg φ ⊗[B] Alg φ) =
      (φ (Fin.cons a (fun _ => f) : Fin (n + 1) → L) *
        φ (Fin.cons b (fun _ => f) : Fin (n + 1) → L)) • (gen φ f ⊗ₜ[B] gen φ f) := by
    intro f a b
    rw [pow_two, ← TensorProduct.smul_tmul_smul, smul_gen φ a f, smul_gen φ b f,
      TensorProduct.smul_tmul_smul]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (one_mem_span_pow φ hφ 2)
  rw [← sub_eq_zero, ← one_smul B (_ - _), ← hc, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [smul_assoc, smul_sub, key, key, mul_comm (φ _), sub_self, smul_zero]
end GlobalTheory.KummerTorsor
