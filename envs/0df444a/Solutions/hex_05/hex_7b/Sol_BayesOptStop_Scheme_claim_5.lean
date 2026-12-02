-- Prove2me | solution 1 for BayesOptStop.Scheme.claim_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:45.889429+00:00
-- url     : https://prove2.me/submissions/3afd7d17-d78f-4f01-ab89-7a3304c71883

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement

section
namespace BayesOptStop.Scheme.Dev.C5

lemma alpha_succ (a : ℝ) (j : ℕ) : alphaSeq a (j + 1) = 1 / (1 + Real.log (1 / alphaSeq a j)) := rfl

lemma alpha_shift (a : ℝ) (q : ℕ) : alphaSeq a (q + 1) = alphaSeq (alphaSeq a 1) q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [alpha_succ, ih, alpha_succ (alphaSeq a 1) q]

lemma alpha_mem (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (q : ℕ) : 0 < alphaSeq a q ∧ alphaSeq a q ≤ 1 := by
  induction q with
  | zero => exact ⟨h0, h1⟩
  | succ q ih =>
    obtain ⟨p0, p1⟩ := ih
    rw [alpha_succ]
    have : 0 ≤ Real.log (1 / alphaSeq a q) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

lemma sq_le (x : ℝ) (hx : 1 ≤ x) : (1 + Real.log x) ^ 2 ≤ 4 * x := by
  -- ln x ≤ 2√x - 1 style: use log x ≤ 2 (√x - 1)
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := by
    rw [Real.log_sqrt (by linarith)]
  have h3 : 1 + Real.log x ≤ 2 * Real.sqrt x := by linarith
  have h4 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have := Real.sq_sqrt (show (0:ℝ) ≤ x by linarith)
  nlinarith [Real.sqrt_nonneg x]

lemma prod_bound (k : ℕ) : ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∏ q ∈ Finset.range k, 1 / alphaSeq a (q + 1) ≤ 4 ^ k / a := by
  induction k with
  | zero => intro a h0 h1; simp; exact one_le_inv_iff₀.2 ⟨h0, h1⟩
  | succ k ih =>
    intro a h0 h1
    rw [Finset.prod_range_succ']
    have hb := alpha_mem a h0 h1 1
    have hb0 := hb.1
    have hb1 := hb.2
    have e : ∏ q ∈ Finset.range k, 1 / alphaSeq a (q + 1 + 1) =
        ∏ q ∈ Finset.range k, 1 / alphaSeq (alphaSeq a 1) (q + 1) := by
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [alpha_shift a (q + 1)]
    rw [e]
    have h2 := ih (alphaSeq a 1) hb0 hb1
    have hy : 1 / alphaSeq a 1 = 1 + Real.log (1 / a) := by
      rw [alpha_succ]; simp [alphaSeq]
    have hy1 : 1 ≤ 1 / a := by rw [le_div_iff₀ h0]; linarith
    have hsq := sq_le (1 / a) hy1
    have hy0 : 0 ≤ 1 / alphaSeq a 1 := by positivity
    calc (∏ q ∈ Finset.range k, 1 / alphaSeq (alphaSeq a 1) (q + 1)) * (1 / alphaSeq a 1)
        ≤ (4 ^ k / alphaSeq a 1) * (1 / alphaSeq a 1) := by gcongr
      _ = 4 ^ k * (1 / alphaSeq a 1) ^ 2 := by field_simp
      _ ≤ 4 ^ k * (4 * (1 / a)) := by rw [hy]; gcongr
      _ = 4 ^ (k + 1) / a := by rw [pow_succ]; field_simp

lemma one_div_G (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (k : ℕ) :
    1 / Gprod a (k + 1) ≤ 4 ^ k / a ^ 2 := by
  have : Gprod a (k + 1) = (∏ q ∈ Finset.range k, alphaSeq a (q + 1)) * a := by
    unfold Gprod; rw [Finset.prod_range_succ']; rfl
  rw [this, one_div, mul_inv, ← Finset.prod_inv_distrib]
  have h := prod_bound k a h0 h1
  simp only [one_div] at h
  calc (∏ q ∈ Finset.range k, (alphaSeq a (q + 1))⁻¹) * a⁻¹ ≤ (4 ^ k / a) * a⁻¹ := by gcongr
    _ = 4 ^ k / a ^ 2 := by field_simp

lemma prod_reindex (j : ℕ) (g : ℕ → ℝ) :
    ∏ ℓ ∈ Finset.Icc 1 j, g ℓ = ∏ k ∈ Finset.range j, g (k + 1) := by
  refine Finset.prod_nbij' (fun ℓ => ℓ - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; omega
  · intro k hk; omega
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; congr 1; omega

end BayesOptStop.Scheme.Dev.C5

namespace BayesOptStop.Scheme

theorem chk_claim_5 (α₀ : ℝ) (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) :
    (∀ ℓ : ℕ, 1 ≤ ℓ → 1 / Gprod α₀ ℓ ≤ (4 : ℝ) ^ (ℓ - 1) / α₀ ^ 2) ∧
      ∀ j : ℕ, 1 ≤ j →
        ∏ ℓ ∈ Finset.Icc 1 j, 1 / Gprod α₀ ℓ ≤ (4 : ℝ) ^ (j * (j - 1) / 2) / α₀ ^ (2 * j) := by
  have h1 : ∀ ℓ : ℕ, 1 ≤ ℓ → 1 / Gprod α₀ ℓ ≤ (4 : ℝ) ^ (ℓ - 1) / α₀ ^ 2 := by
    intro ℓ hℓ
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simpa using Dev.C5.one_div_G α₀ hα0 hα1 k
  refine ⟨h1, fun j _ => ?_⟩
  rw [Dev.C5.prod_reindex j (fun ℓ => 1 / Gprod α₀ ℓ)]
  calc ∏ k ∈ Finset.range j, 1 / Gprod α₀ (k + 1) ≤ ∏ k ∈ Finset.range j, (4 : ℝ) ^ k / α₀ ^ 2 := by
        refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
        · have : 0 < Gprod α₀ (k + 1) := Finset.prod_pos fun q _ => (Dev.C5.alpha_mem α₀ hα0 hα1 q).1
          positivity
        · exact Dev.C5.one_div_G α₀ hα0 hα1 k
    _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
          Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_claim_5 := @BayesOptStop.Scheme.chk_claim_5
