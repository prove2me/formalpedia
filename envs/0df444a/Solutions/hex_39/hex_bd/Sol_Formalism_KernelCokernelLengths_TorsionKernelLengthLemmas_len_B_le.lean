-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_B_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:27:40.052163+00:00
-- url     : https://prove2.me/submissions/b709b240-d5b6-45e4-adf5-963d8bafbc51

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
import Theorems.hex_97.hex_f8.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_psi_apply
import Theorems.hex_57.hex_50.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_mk_eq_psi
import Theorems.hex_ec.hex_64.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_smul_pow_k

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)
namespace Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
theorem _root_.solution :
    Module.length O (PowerSeries O ⧸ J ℓ n k) ≤
      Module.length O (Fin n → O ⧸ Ideal.span {ℓ ^ k}) := by
  let e : Fin n → (PowerSeries O ⧸ J ℓ n k) := fun j => (Ideal.Quotient.mk (J ℓ n k) X) ^ (j : ℕ)
  have hker : ∀ j, Ideal.span {ℓ ^ k} ≤ LinearMap.ker (LinearMap.toSpanSingleton O _ (e j)) := by
    intro j
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact smul_pow_k ℓ n k _
  let Φ : (Fin n → O ⧸ Ideal.span {ℓ ^ k}) →ₗ[O] (PowerSeries O ⧸ J ℓ n k) :=
    ∑ j : Fin n, (Submodule.liftQ _ (LinearMap.toSpanSingleton O _ (e j)) (hker j)).comp
      (LinearMap.proj j)
  have hΦ : Function.Surjective Φ := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨fun j => Ideal.Quotient.mk _ (coeff (j : ℕ) p), ?_⟩
    rw [mk_eq_psi, psi_apply, eval₂_trunc_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    simp only [Φ]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show (Submodule.liftQ _ (LinearMap.toSpanSingleton O _ (e j)) (hker j))
      (Submodule.Quotient.mk (coeff (j : ℕ) p)) = _
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
  exact Module.length_le_of_surjective Φ hΦ
end Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
