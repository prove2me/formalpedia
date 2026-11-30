-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.sum_jacobiSym_eq_sum_residueClass
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:39:46.97509+00:00
-- url     : https://prove2.me/submissions/2537fade-ff2d-41a8-985d-c93958e77332

import Mathlib
import Definitions.hex_86.hex_b4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqCount
import Definitions.hex_8a.hex_9d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqOrth
import Definitions.hex_f3.hex_4f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqTwistA
import Theorems.hex_9f.hex_d0.Thm_Formalism_HermitianLattices_Ext_LogarithmicIntegralBounds_jacobi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2
namespace Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
theorem _root_.solution (m₀ s a₀ : ℕ) (X : ℝ) (hm : 0 < m₀) (hs : 0 < s) :
    ∑ q ∈ PPset m₀ a₀ X, (jacobiSym (q : ℤ) s : ℝ) =
      ∑ b ∈ clsB m₀ s a₀, (jacobiSym (b : ℤ) s : ℝ) *
        (((PPset m₀ a₀ X).filter (fun q => q % (m₀ * s) = b)).card : ℝ) := by
  have hM : 0 < m₀ * s := Nat.mul_pos hm hs
  have : NeZero s := ⟨hs.ne'⟩
  have hcongr : ∀ q : ℕ, (jacobiSym (q : ℤ) s : ℝ) = (jacobiSym ((q % (m₀ * s) : ℕ) : ℤ) s : ℝ) := by
    intro q
    have h : q ≡ q % (m₀ * s) [MOD s] :=
      Nat.ModEq.of_dvd (dvd_mul_left s m₀) (Nat.mod_modEq q (m₀ * s)).symm
    rw [jacobi_congr h]
  have hzero : ∀ q ∈ PPset m₀ a₀ X, q % (m₀ * s) ∉ clsB m₀ s a₀ →
      (jacobiSym (q : ℤ) s : ℝ) = 0 := by
    intro q hq hnot
    have hqm : q % m₀ = a₀ % m₀ := (Finset.mem_filter.mp hq).2.2.1
    have hnc : ¬ q.Coprime s := by
      intro hc
      apply hnot
      simp only [clsB, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hM, by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m₀ s), hqm], ?_⟩
      have hg := (Nat.ModEq.of_dvd (dvd_mul_left s m₀) (Nat.mod_modEq q (m₀ * s))).gcd_eq
      rw [Nat.Coprime, hg]
      exact hc
    have h0 : jacobiSym (q : ℤ) s = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact hnc
    rw [h0]
    simp
  symm
  calc ∑ b ∈ clsB m₀ s a₀, (jacobiSym (b : ℤ) s : ℝ) *
        (((PPset m₀ a₀ X).filter (fun q => q % (m₀ * s) = b)).card : ℝ)
      = ∑ b ∈ clsB m₀ s a₀, ∑ q ∈ PPset m₀ a₀ X,
          if q % (m₀ * s) = b then (jacobiSym (q : ℤ) s : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have hqb := (Finset.mem_filter.mp hq).2
        rw [hcongr q, hqb]
        simp
    _ = ∑ q ∈ PPset m₀ a₀ X, ∑ b ∈ clsB m₀ s a₀,
          if q % (m₀ * s) = b then (jacobiSym (q : ℤ) s : ℝ) else 0 := Finset.sum_comm
    _ = ∑ q ∈ PPset m₀ a₀ X, (jacobiSym (q : ℤ) s : ℝ) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Finset.sum_ite_eq]
        by_cases h : q % (m₀ * s) ∈ clsB m₀ s a₀
        · rw [if_pos h]
        · rw [if_neg h, hzero q hq h]
end Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
