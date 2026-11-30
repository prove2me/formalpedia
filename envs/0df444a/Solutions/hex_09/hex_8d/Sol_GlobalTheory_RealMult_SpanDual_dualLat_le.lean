-- Prove2me | solution 1 for GlobalTheory.RealMult.SpanDual.dualLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:25.271132+00:00
-- url     : https://prove2.me/submissions/99e7571a-1ff2-4bc3-854c-51de831e2f46

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual
namespace GlobalTheory.RealMult.SpanDual
theorem _root_.solution {F : Type} [Field F] [NumberField F] (𝔠 : FracId F) (c : 𝔠.elt) (hc0 : (c : F) ≠ 0)
    (N : Submodule (𝓞 F) F) (hN0 : N ≠ ⊥) (hN : N ≤ dualLat 𝔠)
    (H : ∀ t : F, (∀ y ∈ N, ∃ m : ℤ, Algebra.trace ℚ F ((c : F) * t * y) = m) →
      ∀ a : 𝓞 F, (∀ d : 𝔠.elt, ∃ b : 𝓞 F, a • d = b • c) → IsIntegral ℤ ((a : F) * t)) :
    (dualLat 𝔠 : Submodule (𝓞 F) F) ≤ N := by
  set C : FractionalIdeal (𝓞 F)⁰ F := (𝔠 : FractionalIdeal (𝓞 F)⁰ F) with hCdef
  have hC : C ≠ 0 := 𝔠.ne_zero
  have hcC : (c : F) ∈ C := c.2
  let Nf : FractionalIdeal (𝓞 F)⁰ F := ⟨N, FractionalIdeal.isFractional_of_le hN⟩
  have hNf : Nf ≠ 0 := by
    intro h0
    apply hN0
    have := congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (I : Submodule (𝓞 F) F)) h0
    simpa [Nf] using this
  set cs := FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F)
  have hcs : cs ≠ 0 := by simpa [cs, FractionalIdeal.spanSingleton_eq_zero_iff] using hc0
  have key : FractionalIdeal.dual ℤ ℚ (cs * Nf) * (cs * C⁻¹) ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro t ht u hu
    obtain ⟨v, hv, rfl⟩ := (FractionalIdeal.mem_singleton_mul).mp hu
    have hcv : (c : F) * v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := FractionalIdeal.mul_mem_mul hcC hv
      rwa [mul_inv_cancel₀ hC] at this
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp hcv
    have hint : IsIntegral ℤ ((a : F) * t) := by
      refine H t (fun y hy ↦ ?_) a (fun d ↦ ?_)
      · have hy' : (c : F) * y ∈ cs * Nf :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy
        obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (mul_ne_zero hcs hNf)).mp ht _ hy'
        refine ⟨m, ?_⟩
        rw [Algebra.traceForm_apply] at hm
        rw [show (c : F) * t * y = t * ((c : F) * y) by ring, ← hm]; simp
      · have hvd : v * d ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have := FractionalIdeal.mul_mem_mul hv d.2
          rwa [inv_mul_cancel₀ hC] at this
        obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp hvd
        refine ⟨b, Subtype.ext ?_⟩
        simp only [Submodule.coe_smul, Algebra.smul_def]
        change (a : F) * d = (b : F) * c
        change algebraMap (𝓞 F) F a = _ at ha
        change algebraMap (𝓞 F) F b = _ at hb
        change algebraMap (𝓞 F) F a * d = algebraMap (𝓞 F) F b * c
        rw [ha, hb]; ring
    rw [mul_comm, ← ha]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, hint⟩, rfl⟩
  rw [FractionalIdeal.dual_eq_mul_inv, mul_inv] at key
  have key2 : FractionalIdeal.dual ℤ ℚ 1 * C⁻¹ * Nf⁻¹ ≤ 1 := by
    convert key using 1
    calc FractionalIdeal.dual ℤ ℚ 1 * C⁻¹ * Nf⁻¹
        = FractionalIdeal.dual ℤ ℚ 1 * C⁻¹ * Nf⁻¹ * (cs⁻¹ * cs) := by rw [inv_mul_cancel₀ hcs, mul_one]
      _ = _ := by ring
  have key3 : FractionalIdeal.dual ℤ ℚ 1 * C⁻¹ * Nf⁻¹ * Nf ≤ 1 * Nf :=
    FractionalIdeal.mul_le.mpr fun i hi j hj ↦ FractionalIdeal.mul_mem_mul (key2 hi) hj
  simp only [mul_assoc, inv_mul_cancel₀ hNf, mul_one, one_mul] at key3
  have : dualLat 𝔠 ≤ Nf := by
    unfold dualLat
    rw [FractionalIdeal.dual_eq_mul_inv]
    exact key3
  exact (FractionalIdeal.coe_le_coe.mpr this)
end GlobalTheory.RealMult.SpanDual
