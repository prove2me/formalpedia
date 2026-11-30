-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.spanPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:54.900395+00:00
-- url     : https://prove2.me/submissions/82a36503-9ea7-4662-ab54-3b9f168c2ab3

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Matrix nonZeroDivisors
open FractionalIdeal
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
theorem _root_.solution {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) (S : Set K)
    (hIS : (I : Submodule R K) = Submodule.span R S) (k : ℕ) :
    (I : Submodule R K) ^ k ≤ Submodule.span R ((fun s => s ^ k) '' S) := by
  have mmR : ∀ A B C : FractionalIdeal R⁰ K, A ≤ B → A * C ≤ B * C := by
    intro A B C h
    rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_mul]
    exact Submodule.mul_le.2 fun x hx y hy =>
      Submodule.mul_mem_mul (FractionalIdeal.coe_le_coe.2 h hx) hy
  have hJle : Submodule.span R ((fun s => s ^ k) '' S) ≤
      ((I ^ k : FractionalIdeal R⁰ K) : Submodule R K) := by
    rw [FractionalIdeal.coe_pow, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ (I : Submodule R K) := by
      rw [hIS]
      exact Submodule.subset_span hs
    first
    | exact Submodule.pow_mem_pow hsI k
    | exact Submodule.pow_mem_pow _ hsI k
  let J : FractionalIdeal R⁰ K := ⟨_, FractionalIdeal.isFractional_of_le hJle⟩
  have hJ : (J : Submodule R K) = Submodule.span R ((fun s => s ^ k) '' S) := rfl
  rw [← hJ, ← FractionalIdeal.coe_pow, FractionalIdeal.coe_le_coe]
  have hIk : I ^ k ≠ 0 := pow_ne_zero _ hI
  have hJIk : J ≤ I ^ k := hJle
  have hC1 : J * (I ^ k)⁻¹ ≤ 1 := by
    calc J * (I ^ k)⁻¹ ≤ I ^ k * (I ^ k)⁻¹ := mmR _ _ _ hJIk
      _ = 1 := mul_inv_cancel₀ hIk
  by_cases h1 : J * (I ^ k)⁻¹ = 1
  · refine le_of_eq ?_
    calc I ^ k = J * (I ^ k)⁻¹ * I ^ k := by rw [h1, one_mul]
      _ = J := by rw [mul_assoc, inv_mul_cancel₀ hIk, mul_one]
  · exfalso
    obtain ⟨𝔠, h𝔠⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hC1
    have h𝔠top : 𝔠 ≠ ⊤ := by
      rintro rfl
      apply h1
      rw [← h𝔠, FractionalIdeal.coeIdeal_top]
    obtain ⟨P, hPmax, hcP⟩ := Ideal.exists_le_maximal 𝔠 h𝔠top
    haveI := hPmax.isPrime
    have key : ∀ s ∈ S, FractionalIdeal.spanSingleton R⁰ s ≤ (P : FractionalIdeal R⁰ K) * I := by
      intro s hs
      have hsI : FractionalIdeal.spanSingleton R⁰ s ≤ I := by
        rw [FractionalIdeal.spanSingleton_le_iff_mem, ← FractionalIdeal.mem_coe, hIS]
        exact Submodule.subset_span hs
      have hA1 : FractionalIdeal.spanSingleton R⁰ s * I⁻¹ ≤ 1 := by
        calc FractionalIdeal.spanSingleton R⁰ s * I⁻¹ ≤ I * I⁻¹ := mmR _ _ _ hsI
          _ = 1 := mul_inv_cancel₀ hI
      obtain ⟨a, ha⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hA1
      have hak : a ^ k ≤ P := by
        have h2 : ((a ^ k : Ideal R) : FractionalIdeal R⁰ K) ≤ (𝔠 : FractionalIdeal R⁰ K) := by
          rw [FractionalIdeal.coeIdeal_pow, ha, h𝔠, mul_pow, FractionalIdeal.spanSingleton_pow,
            inv_pow]
          refine mmR _ _ _ ?_
          rw [FractionalIdeal.spanSingleton_le_iff_mem, ← FractionalIdeal.mem_coe]
          exact Submodule.subset_span ⟨s, hs, rfl⟩
        exact le_trans ((FractionalIdeal.coeIdeal_le_coeIdeal K).1 h2) hcP
      have haP : a ≤ P := by
        first
        | exact Ideal.IsPrime.le_of_pow_le hak
        | exact hPmax.isPrime.le_of_pow_le hak
      calc FractionalIdeal.spanSingleton R⁰ s
            = FractionalIdeal.spanSingleton R⁰ s * I⁻¹ * I := by
              rw [mul_assoc, inv_mul_cancel₀ hI, mul_one]
        _ = (a : FractionalIdeal R⁰ K) * I := by rw [ha]
        _ ≤ (P : FractionalIdeal R⁰ K) * I :=
            mmR _ _ _ ((FractionalIdeal.coeIdeal_le_coeIdeal K).2 haP)
    have hIle : I ≤ (P : FractionalIdeal R⁰ K) * I := by
      rw [← FractionalIdeal.coe_le_coe, hIS, Submodule.span_le]
      intro s hs
      exact FractionalIdeal.spanSingleton_le_iff_mem.1 (key s hs)
    have hPI : (P : FractionalIdeal R⁰ K) * I ≤ I := by
      calc (P : FractionalIdeal R⁰ K) * I ≤ 1 * I := mmR _ _ _ FractionalIdeal.coeIdeal_le_one
        _ = I := one_mul _
    have heq : (P : FractionalIdeal R⁰ K) * I = 1 * I := by
      rw [one_mul]
      exact le_antisymm hPI hIle
    have hP1 : (P : FractionalIdeal R⁰ K) = 1 := mul_right_cancel₀ hI heq
    rw [FractionalIdeal.coeIdeal_eq_one] at hP1
    exact hPmax.ne_top (hP1.trans Ideal.one_eq_top)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
