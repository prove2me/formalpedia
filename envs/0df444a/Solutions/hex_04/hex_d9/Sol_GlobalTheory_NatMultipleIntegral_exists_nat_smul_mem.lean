-- Prove2me | solution 1 for GlobalTheory.NatMultipleIntegral.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:46.521706+00:00
-- url     : https://prove2.me/submissions/54b740f9-37bd-419a-8290-60e5206c1066

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral
import Theorems.hex_de.hex_62.Thm_GlobalTheory_NatMultipleIntegral_exists_nat_mul_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMultipleIntegral
open NumberField
namespace GlobalTheory.NatMultipleIntegral
theorem _root_.solution (E : Type) [inst : Field E] [NumberField E] (r : ℕ)
    (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E))
    (hΛ : Submodule.span E (↑Λ : Set (Fin r → E)) = ⊤) (v : Fin r → E) :
    ∃ (q : ℕ), (0 : ℕ) < q ∧ (↑q : E) • v ∈ Λ := by
  have hv : v ∈ Submodule.span E (↑Λ : Set (Fin r → E)) := hΛ ▸ Submodule.mem_top
  have key : ∀ (a : E), IsIntegral ℤ a → ∀ x ∈ Λ, a • x ∈ Λ := by
    intro a ha x hx
    exact Λ.smul_mem (⟨a, ha⟩ : NumberField.RingOfIntegers E) hx
  have keyn : ∀ (n : ℕ), ∀ x ∈ Λ, (n : E) • x ∈ Λ := by
    intro n x hx
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx n
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    refine ⟨p * q, Nat.mul_pos hp hq, ?_⟩
    have e : ((p * q : ℕ) : E) • (x + y) = (q : E) • ((p : E) • x) + (p : E) • ((q : E) • y) := by
      rw [smul_add, smul_smul, smul_smul, Nat.cast_mul, mul_comm (q : E) (p : E)]
    rw [e]
    exact Λ.add_mem (keyn q _ hpx) (keyn p _ hqy)
  | smul c x _ hx =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨n, hn, hint⟩ := exists_nat_mul_isIntegral E c
    refine ⟨n * p, Nat.mul_pos hn hp, ?_⟩
    have e : ((n * p : ℕ) : E) • (c • x) = ((n : E) * c) • ((p : E) • x) := by
      rw [smul_smul, smul_smul, Nat.cast_mul]
      congr 1
      ring
    rw [e]
    exact key _ hint _ hpx
end GlobalTheory.NatMultipleIntegral
