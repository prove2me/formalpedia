-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.one_mem_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:29.454893+00:00
-- url     : https://prove2.me/submissions/0caf6d69-04d9-4945-bd27-3f46bdf0dbf6

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective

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
theorem _root_.solution (hφ : ∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) (k : ℕ) :
    (1 : B) ∈ Submodule.span B (Set.range fun f : L => (φ fun _ => f) ^ k) := by
  have : Ideal.span (Set.range fun f : L => (φ fun _ => f) ^ k) = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf⟩ := hφ p hp.isPrime
    exact hf (hp.isPrime.mem_of_pow_mem _ (hle (Ideal.subset_span ⟨f, rfl⟩)))
  change (1 : B) ∈ Ideal.span _
  rw [this]; exact Submodule.mem_top
end GlobalTheory.KummerTorsor
