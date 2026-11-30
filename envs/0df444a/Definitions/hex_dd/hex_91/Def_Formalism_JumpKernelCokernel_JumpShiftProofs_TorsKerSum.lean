-- Prove2me | Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- name    : Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:11:57.443733+00:00
-- url     : https://prove2.me/theorems/dd9169e9-9e66-4e33-bd2b-4a4ea1c2b74a
-- title:
--   Tors Ker Sum
-- statement:
--   Definitions and structural lemmas for Tors Ker Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]
abbrev J (ℓ : O) (n k : ℕ) : Ideal (PowerSeries O) :=
  Ideal.span {(X : PowerSeries O) ^ n, C (ℓ ^ k)}
theorem coeff_dvd_of_mem (ℓ : O) (n k : ℕ) {r : PowerSeries O} (hr : r ∈ J ℓ n k) :
    ∀ i < n, ℓ ^ k ∣ coeff i r := by
  intro i hi
  obtain ⟨a, c, rfl⟩ := Ideal.mem_span_pair.mp hr
  rw [map_add, coeff_mul_X_pow', if_neg (by omega), zero_add, coeff_mul_C]
  exact dvd_mul_left _ _
def lift (ℓ : O) (n k : ℕ) : (PowerSeries O ⧸ J ℓ n k) → PowerSeries O :=
  Function.surjInv Ideal.Quotient.mk_surjective
theorem mk_lift (ℓ : O) (n k : ℕ) (b : PowerSeries O ⧸ J ℓ n k) :
    Ideal.Quotient.mk (J ℓ n k) (lift ℓ n k b) = b := Function.surjInv_eq Ideal.Quotient.mk_surjective b
def topFun (ℓ : O) (n k : ℕ) (b : PowerSeries O ⧸ J ℓ n k) : O ⧸ Ideal.span {ℓ ^ k} :=
  Ideal.Quotient.mk _ (coeff (n - 1) (lift ℓ n k b))
theorem topFun_mk (ℓ : O) (n k : ℕ) (hn : 0 < n) (p : PowerSeries O) :
    topFun ℓ n k (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (coeff (n - 1) p) := by
  unfold Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.topFun
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have h := Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.mk_lift ℓ n k (Ideal.Quotient.mk _ p)
  rw [Ideal.Quotient.eq] at h
  have h2 := Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_dvd_of_mem ℓ n k h (n - 1) (by omega)
  rwa [map_sub] at h2
def topMap (ℓ : O) (n k : ℕ) (hn : 0 < n) :
    (PowerSeries O ⧸ J ℓ n k) →ₗ[O] O ⧸ Ideal.span {ℓ ^ k} where
  toFun := topFun ℓ n k
  map_add' a b := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, topFun_mk ℓ n k hn, topFun_mk ℓ n k hn, topFun_mk ℓ n k hn, map_add, map_add]
  map_smul' c a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
      topFun_mk ℓ n k hn, topFun_mk ℓ n k hn, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_C_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
end Formalism.KernelCokernelLengths.TorsionKernelSumLemmas


