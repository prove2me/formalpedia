-- Prove2me | solution 1 for GlobalTheory.T.uniformiser_product_type_primes
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:18:47.999942+00:00
-- url     : https://prove2.me/submissions/09d40e66-e8d0-4417-8d80-0b5c08550aa6

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_e7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformiserProductTypePrimes
import Definitions.hex_46.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformiserProductTypePrimesStatement
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (gp : Fin 2 → ℕ), (∀ i, (gp i).Prime) → gp 0 ≠ gp 1 → ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal → IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((gp i : ℕ) : v.adicCompletionIntegers F)} → IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((gp 0 * gp 1 : ℕ) : v.adicCompletionIntegers F)} ∧ ((gp 0 * gp 1 : ℕ) : 𝓞 F) ∈ v.asIdeal ∧ ∃ q : ℕ, 0 < q ∧ gp 0 * gp 1 = gp i * q  := by
  intro F _ _ gp hp hne i v hmem hmax
  have key : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b →
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((a : ℕ) : v.adicCompletionIntegers F)} →
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {((a * b : ℕ) : v.adicCompletionIntegers F)} := by
    intro a b ha hb hab hm
    have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).2 hab
    have hbez : (1 : v.adicCompletionIntegers F) = ((Nat.gcdA a b : ℤ) : v.adicCompletionIntegers F) * (a : v.adicCompletionIntegers F) + ((Nat.gcdB a b : ℤ) : v.adicCompletionIntegers F) * (b : v.adicCompletionIntegers F) := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at h
      have h' := congrArg (fun z : ℤ => (z : v.adicCompletionIntegers F)) h
      push_cast at h'
      linear_combination h'
    have hunit : IsUnit ((b : ℕ) : v.adicCompletionIntegers F) := by
      by_contra hnu
      have hbm : ((b : ℕ) : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
        (IsLocalRing.mem_maximalIdeal _).2 hnu
      have ham : ((a : ℕ) : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
        rw [hm]; exact Ideal.subset_span rfl
      have h1 : (1 : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
        rw [hbez]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ham) (Ideal.mul_mem_left _ _ hbm)
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    rw [hm, Nat.cast_mul, Ideal.span_singleton_mul_right_unit hunit]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · refine ⟨key _ _ (hp 0) (hp 1) hne hmax, ?_, gp 1, (hp 1).pos, rfl⟩
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hmem
  · refine ⟨?_, ?_, gp 0, (hp 0).pos, Nat.mul_comm _ _⟩
    · rw [Nat.mul_comm (gp 0) (gp 1)]
      exact key _ _ (hp 1) (hp 0) hne.symm hmax
    · rw [Nat.cast_mul]
      exact Ideal.mul_mem_left _ _ hmem

