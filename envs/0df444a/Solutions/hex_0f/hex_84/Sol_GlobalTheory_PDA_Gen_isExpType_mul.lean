-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.isExpType_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:36.711352+00:00
-- url     : https://prove2.me/submissions/17bb0a5f-59bd-46a5-a6c8-dfa72379aaa4

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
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
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
namespace GlobalTheory.PDA.Gen
theorem _root_.solution {f g : PowerSeries B} (hf : IsExpType f) (hg : IsExpType g) :
    IsExpType (f * g) := by
  intro m n
  simp only [coeff_mul, Finset.sum_mul_sum]
  have hV : ((m + n).choose m : B) * ∑ z ∈ Finset.HasAntidiagonal.antidiagonal (m + n), coeff z.1 f * coeff z.2 g
      = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal (m + n),
          ((z.1.choose x.1 * z.2.choose x.2 : ℕ) : B) * (coeff z.1 f * coeff z.2 g) := by
    rw [Finset.mul_sum, Finset.sum_comm' (t' := Finset.HasAntidiagonal.antidiagonal (m + n)) (s' := fun _ ↦ Finset.HasAntidiagonal.antidiagonal m)
      (fun _ _ ↦ Iff.rfl)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← hz, Nat.add_choose_eq]
  rw [hV]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 f * coeff x.2 g * (coeff y.1 f * coeff y.2 g) =
      (((x.1 + y.1).choose x.1 * (x.2 + y.2).choose x.2 : ℕ) : B) *
        (coeff (x.1 + y.1) f * coeff (x.2 + y.2) g) := by
    intro y _
    calc coeff x.1 f * coeff x.2 g * (coeff y.1 f * coeff y.2 g)
        = (coeff x.1 f * coeff y.1 f) * (coeff x.2 g * coeff y.2 g) := by ring
      _ = _ := by rw [hf, hg]; push_cast; ring
  refine Finset.sum_bij_ne_zero (fun y _ _ ↦ (x.1 + y.1, x.2 + y.2)) ?_ ?_ ?_ ?_
  · intro y hy _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    omega
  · intro y₁ hy₁ _ y₂ hy₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro z hz hz0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    have h1 : x.1 ≤ z.1 := by
      by_contra h
      apply hz0
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have h2 : x.2 ≤ z.2 := by
      by_contra h
      apply hz0
      rw [Nat.choose_eq_zero_of_lt (n := z.2) (by omega)]
      simp
    have hy : (z.1 - x.1, z.2 - x.2) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    have he : (x.1 + (z.1 - x.1), x.2 + (z.2 - x.2)) = z := Prod.ext (by simp; omega) (by simp; omega)
    refine ⟨(z.1 - x.1, z.2 - x.2), hy, ?_, he⟩
    rw [key _ hy, Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2]
    exact hz0
  · intro y hy _
    exact key y hy
end GlobalTheory.PDA.Gen
