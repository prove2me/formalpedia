-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.bijective_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:58:38.268832+00:00
-- url     : https://prove2.me/submissions/fdc818e7-be11-47bd-9650-30319910f457

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_KummerTorsor_one_mem_span_pow
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_KummerTorsor_swap
import Theorems.hex_4e.hex_dc.Thm_GlobalTheory_KummerTorsor_ev_tmul
import Theorems.hex_c0.hex_3b.Thm_GlobalTheory_KummerTorsor_ext_gen
import Theorems.hex_05.hex_43.Thm_GlobalTheory_KummerTorsor_E_gen
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_KummerTorsor_sum_E
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_KummerTorsor_ev_E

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
theorem _root_.solution (hq : IsUnit ((n + 1 : ℕ) : B))
    (hφ : ∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) (ζ : B) (hζ : ζ ^ (n + 1) = 1)
    (hk : ∀ k : ℕ, 0 < k → k < n + 1 → IsUnit (1 - ζ ^ k)) :
    Function.Bijective (Algebra.TensorProduct.productMap
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ) (fun _ => AlgHom.id B (Alg φ)))
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ)
        (fun g => (act φ ζ hζ g).toAlgHom))) := by
  set Φ := Algebra.TensorProduct.productMap
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ) (fun _ => AlgHom.id B (Alg φ)))
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ)
        (fun g => (act φ ζ hζ g).toAlgHom)) with hΦ
  have hΦev : ∀ t g, Φ t g = ev φ ζ hζ g t := by
    intro t g
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (one_mem_span_pow φ hφ 1)
  simp only [pow_one] at hc
  have hsw := swap φ hφ
  set s : B := ((hq.unit⁻¹ : Bˣ) : B) with hs_def
  have hs : s * ((n + 1 : ℕ) : B) = 1 := hq.val_inv_mul
  set Eh : Multiplicative (ZMod (n + 1)) → Alg φ ⊗[B] Alg φ :=
    fun h => E φ c s (tw ζ (-h.toAdd)) with hEh
  have hsum : ∑ h, Eh h = 1 := sum_E φ c hc s hs ζ hζ hk
  have hEb : ∀ h b, Eh h * ((1 : Alg φ) ⊗ₜ[B] b) = Eh h * (act φ ζ hζ h b ⊗ₜ[B] (1 : Alg φ)) :=
    fun h b => ext_gen φ ζ hζ h (Eh h) (E_gen φ hsw c hc s ζ hζ h) b
  let ψ : (Multiplicative (ZMod (n + 1)) → Alg φ) → Alg φ ⊗[B] Alg φ :=
    fun d => ∑ h, Eh h * (d h ⊗ₜ[B] (1 : Alg φ))
  have hψadd : ∀ d d', ψ (d + d') = ψ d + ψ d' := by
    intro d d'
    simp only [ψ, Pi.add_apply, TensorProduct.add_tmul, mul_add, Finset.sum_add_distrib]
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [ψ]
    | tmul a b =>
      have hab : ∀ h, Φ (a ⊗ₜ b) h = a * act φ ζ hζ h b := fun h => rfl
      calc ψ (Φ (a ⊗ₜ b)) = ∑ h, Eh h * ((a * act φ ζ hζ h b) ⊗ₜ[B] (1 : Alg φ)) := by
            simp only [ψ, hab]
        _ = ∑ h, (a ⊗ₜ[B] (1 : Alg φ)) * (Eh h * (act φ ζ hζ h b ⊗ₜ[B] (1 : Alg φ))) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← mul_one (1 : Alg φ), ← Algebra.TensorProduct.tmul_mul_tmul]; ring_nf
        _ = ∑ h, (a ⊗ₜ[B] (1 : Alg φ)) * (Eh h * ((1 : Alg φ) ⊗ₜ[B] b)) := by
            simp only [hEb]
        _ = (a ⊗ₜ[B] (1 : Alg φ)) * ((1 : Alg φ) ⊗ₜ[B] b) * ∑ h, Eh h := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_; ring
        _ = a ⊗ₜ b := by rw [hsum, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, hψadd, hx, hy]
  · intro d
    funext g
    rw [hΦev]
    simp only [ψ, map_sum, map_mul, ev_tmul, map_one, mul_one, hEh,
      ev_E φ c hc s hs ζ hζ hk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
end GlobalTheory.KummerTorsor
