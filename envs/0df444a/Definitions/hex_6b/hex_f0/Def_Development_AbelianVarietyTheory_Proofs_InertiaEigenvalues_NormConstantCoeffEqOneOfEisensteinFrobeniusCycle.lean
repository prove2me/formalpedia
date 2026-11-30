-- Prove2me | Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:39.070739+00:00
-- url     : https://prove2.me/theorems/6bf00839-84b8-5f51-a095-0b9adaeef1bd
-- title:
--   Norm Constant Coeff Eq One Of Eisenstein Frobenius Cycle
-- statement:
--   Definitions and structural lemmas for Norm Constant Coeff Eq One Of Eisenstein Frobenius Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def DomTerm (ρ : ℝ) (f : K⟦X⟧) (i : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ‖coeff i f‖ * ρ ^ i = c ∧ (∀ n, ‖coeff n f‖ * ρ ^ n ≤ c) ∧
    ∀ n < i, ‖coeff n f‖ * ρ ^ n < c
omit [IsUltrametricDist K] in
theorem DomTerm.frob (l : ℕ) [Fact l.Prime] {f : K⟦X⟧} {i : ℕ} (h : DomTerm 1 f i 1) :
    DomTerm 1 (frob K l f) (l * i) 1 := by
  obtain ⟨-, hi, hle, hlt⟩ := h
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hco : ∀ n, coeff n (GlobalTheory.BK.frob K l f) = if l ∣ n then coeff (n / l) f else 0 := fun n => by
    rw [GlobalTheory.BK.frob, coeff_expand]
  refine ⟨one_pos, ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [hco, if_pos (dvd_mul_right l i), Nat.mul_div_cancel_left i hl0, one_pow, mul_one]
    rw [one_pow, mul_one] at hi
    exact hi
  · rw [hco, one_pow, mul_one]
    split_ifs
    · have hx := hle (n / l)
      rwa [one_pow, mul_one] at hx
    · rw [norm_zero]
      exact zero_le_one
  · rw [hco, one_pow, mul_one]
    split_ifs with hdv
    · obtain ⟨q, rfl⟩ := hdv
      rw [Nat.mul_div_cancel_left q hl0]
      have hq : q < i := by
        by_contra hq
        push Not at hq
        exact absurd hn (not_lt.mpr (Nat.mul_le_mul le_rfl hq))
      have hx := hlt q hq
      rwa [one_pow, mul_one] at hx
    · rw [norm_zero]
      exact zero_lt_one
end GlobalTheory.BK.Cycle


