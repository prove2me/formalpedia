-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt.FreeOn.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:59.12313+00:00
-- url     : https://prove2.me/submissions/146f91e8-efdc-4559-83eb-f81e62a7a7dd

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Theorems.hex_23.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_sum_mem_loc
import Theorems.hex_06.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_FreeOn_basis_mem
import Theorems.hex_98.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_exists_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω]
variable {E : Type*} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt
namespace FreeOn
theorem _root_.solution {R : Subalgebra o Ω} {f g : Ω} (hf : f ∈ R) (hg : g ∈ R) {L : AddSubgroup E}
    (hL : ∀ a ∈ R, ∀ e ∈ L, a • e ∈ L) {r : ℕ} {b : Fin r → E}
    (h : FreeOn R f L b) : FreeOn R (f * g) L b := by
  refine ⟨h.1, h.2.1, fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn⟩
    by_cases hg0 : g = 0
    · obtain ⟨a, ha⟩ := exists_coord h.2.1 e
      exact ⟨a, fun q => ⟨1, by simp [hg0]⟩, ha⟩
    · rw [mul_pow, mul_smul] at hn
      obtain ⟨a, ha, he⟩ := (h.2.2 _).1 ⟨n, hn⟩
      refine ⟨fun q => (g ^ n)⁻¹ * a q, fun q => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := ha q
        refine ⟨n + m, ?_⟩
        have h1 := R.mul_mem (R.mul_mem (R.pow_mem hf n) (R.pow_mem hg m)) hm
        convert h1 using 1
        have : g ^ n ≠ 0 := pow_ne_zero _ hg0
        field_simp
        ring
      · simp only [mul_smul]
        rw [← Finset.smul_sum, ← he, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hg0), one_smul]
  · rintro ⟨a, ha, rfl⟩
    refine sum_mem_loc (R.mul_mem hf hg) hL a b ha fun q => ?_
    obtain ⟨n, hn⟩ := h.basis_mem q
    refine ⟨n, ?_⟩
    rw [mul_pow, mul_comm, mul_smul]
    exact hL _ (R.pow_mem hg _) _ hn
end FreeOn
end GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt
