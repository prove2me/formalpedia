-- Prove2me | solution 1 for Formalism.NOK.scaledPowMemSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:50:24.733595+00:00
-- url     : https://prove2.me/submissions/e96e89bd-9e16-4f42-86a1-d203deda362a

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Theorems.hex_fe.hex_52.Thm_Formalism_NOK_powMemSpanPow
import Theorems.hex_34.hex_27.Thm_Formalism_NOK_powMemSpanOfLe
import Theorems.hex_d8.hex_3f.Thm_Formalism_NOK_truncationExponentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.NOK
private theorem prime_sub_one_mul_padicValNat_factorial_le (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    ((ℓ : ℝ) - 1) * (padicValNat ℓ r.factorial : ℝ) ≤ r := by
  have h2 : (ℓ - 1) * padicValNat ℓ r.factorial ≤ r := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  have h3 : (((ℓ - 1) * padicValNat ℓ r.factorial : ℕ) : ℝ) ≤ r := by exact_mod_cast h2
  push_cast [Nat.cast_sub h1] at h3
  exact h3
end Formalism.NOK
end

set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : RelCoeff := by
  intro A _ ℓ _ hℓ X u p E M j hj hp r
  set σ := sigNOK ℓ E M j with hσ
  set v := padicValNat ℓ r.factorial with hv
  set J := Ideal.span {(ℓ : A) ^ (r + v), X ^ M * ∏ s ∈ Finset.range j, p s ^ E} with hJ
  have hmem1 : (ℓ : A) ^ (r + v) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hmem2 : X ^ M * ∏ s ∈ Finset.range j, p s ^ E ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  by_cases hA : r + v ≤ σ
  · rw [← Nat.sub_add_cancel hA, pow_add]
    exact J.mul_mem_right _ (J.mul_mem_left _ hmem1)
  rw [not_le] at hA
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL0 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < (ℓ : ℝ) ^ (j - 1) := by positivity
  have hM0 : (0 : ℝ) ≤ (M : ℝ) / (ℓ : ℝ) ^ (j - 1) := by positivity
  have hleg := prime_sub_one_mul_padicValNat_factorial_le ℓ r
  have hB := (truncationExponentBounds ℓ hℓ E M j r hj).2
  have h1 : (r : ℝ) + v ≤ r * ℓ / ((ℓ : ℝ) - 1) := by
    rw [le_div_iff₀ hL0]
    nlinarith [hleg]
  have hσr : (σ : ℝ) < r + v := by exact_mod_cast hA
  have hmx : max 0 (((ℓ : ℝ) - 1) * r - E - (M : ℝ) / (ℓ : ℝ) ^ (j - 1)) =
      ((ℓ : ℝ) - 1) * r - E - (M : ℝ) / (ℓ : ℝ) ^ (j - 1) := by
    apply max_eq_right
    by_contra hneg
    rw [not_le] at hneg
    rw [max_eq_left hneg.le] at hB
    linarith
  rw [hmx] at hB
  have hc : ((r + v - σ : ℕ) : ℝ) ≤ ((ℓ : ℝ) - 1) * r - E - (M : ℝ) / (ℓ : ℝ) ^ (j - 1) := by
    rw [Nat.cast_sub hA.le]
    push_cast
    linarith
  have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hE : E ≤ (ℓ - 1) * r := by
    have h0 : (0 : ℝ) ≤ ((r + v - σ : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (E : ℝ) ≤ ((ℓ - 1) * r : ℕ) := by
      push_cast [hsub]
      linarith
    exact_mod_cast this
  by_cases hMr : M ≤ r
  · have hv' := powMemSpanOfLe A ℓ X u p E M j r hMr hE
    have hle : Ideal.span {X ^ M * ∏ s ∈ Finset.range j, p s ^ E} ≤ J :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2)
    exact J.mul_mem_left _ (hle hv')
  rw [not_le] at hMr
  obtain ⟨c, hcd⟩ : ∃ c, c = r + v - σ := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = (ℓ - 1) * r - E := ⟨_, rfl⟩
  rw [← hcd] at hc
  have hzr : (z : ℝ) = ((ℓ : ℝ) - 1) * r - E := by
    rw [hzd, Nat.cast_sub hE]
    push_cast [hsub]
    ring
  have hN1 : 1 ≤ ℓ ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
  have hcz : c ≤ z := by
    have : (c : ℝ) ≤ z := by rw [hzr]; linarith
    exact_mod_cast this
  have hMN : M - r ≤ (z - c) * ℓ ^ (j - 1) := by
    have hreal : ((M - r : ℕ) : ℝ) ≤ ((z - c : ℕ) : ℝ) * ((ℓ ^ (j - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMr.le, Nat.cast_sub hcz]
      push_cast
      have hdiv : (M : ℝ) / (ℓ : ℝ) ^ (j - 1) ≤ z - c := by rw [hzr]; linarith
      rw [div_le_iff₀ hN0] at hdiv
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    exact_mod_cast hreal
  have hz : c + (M - r + ℓ ^ (j - 1) - 1) / ℓ ^ (j - 1) ≤ z + 1 := by
    have hlt : (M - r + ℓ ^ (j - 1) - 1) / ℓ ^ (j - 1) < z - c + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), add_mul, one_mul]
      generalize (z - c) * ℓ ^ (j - 1) = w at hMN ⊢
      omega
    omega
  have hpz := powMemSpanPow A (ℓ : A) X (p (j - 1)) (ℓ ^ (j - 1)) (M - r) z c hN1 hp hz
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hpz
  have hprod : ∏ s ∈ Finset.range j, (p s ^ (ℓ - 1)) ^ r = (∏ s ∈ Finset.range j, p s ^ E) *
      (p (j - 1) ^ z * ∏ s ∈ (Finset.range j).erase (j - 1), p s ^ z) := by
    rw [Finset.mul_prod_erase (Finset.range j) (fun s => p s ^ z) (Finset.mem_range.mpr (by omega)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← pow_mul, ← pow_add, hzd, Nat.add_sub_cancel' hE]
  have hX : X ^ M = X ^ r * X ^ (M - r) := by rw [← pow_add, Nat.add_sub_cancel' hMr.le]
  have hl : (ℓ : A) ^ (r + v) = (ℓ : A) ^ σ * (ℓ : A) ^ c := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, mul_pow, ← Finset.prod_pow, hprod, ← hαβ]
  convert J.add_mem (J.mul_mem_left (α * u ^ r * (∏ s ∈ (Finset.range j).erase (j - 1), p s ^ z) * X ^ r *
      ∏ s ∈ Finset.range j, p s ^ E) hmem1)
    (J.mul_mem_left (β * u ^ r * (∏ s ∈ (Finset.range j).erase (j - 1), p s ^ z) * (ℓ : A) ^ σ) hmem2) using 1
  rw [hX, hl]
  ring
end Formalism.NOK
