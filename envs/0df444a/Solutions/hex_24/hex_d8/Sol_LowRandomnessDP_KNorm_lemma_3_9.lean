-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:55:55.778901+00:00
-- url     : https://prove2.me/submissions/dbaa6ce7-4079-4acd-b47c-b4e206a63664

import Theorems.hex_14.hex_7c.Thm_LowRandomnessDP_KNorm_lemma_2_2
import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_S39

theorem net_card {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (γ : ℝ) (hγ : 1 ≤ γ) :
    ∃ A : Finset (Vec d), (A.card : ℝ) ≤ (3 * γ) ^ d ∧
      ∀ x, kNorm K x ≤ γ → ∃ a ∈ A, kNorm K (x - a) ≤ 1 := by
  obtain ⟨-, -, -, hsmul, hzero, -, -, -, -, ⟨n, hn⟩, -, -⟩ := Aux.kNorm_basic K hK
  have hγpos : 0 < γ := by linarith
  let n₁ : Seminorm ℝ (Vec d) := n.comp ((γ⁻¹ : ℝ) • LinearMap.id)
  have hn₁ : ∀ x, n₁ x = γ⁻¹ * kNorm K x := by
    intro x
    simp only [n₁, Seminorm.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hn, hsmul]
    rw [abs_of_pos (inv_pos.mpr hγpos)]
  have h1 : ∀ x, n₁ x = 0 → x = 0 := by
    intro x hx
    rw [hn₁] at hx
    exact hzero x ((mul_eq_zero.mp hx).resolve_left (inv_ne_zero hγpos.ne'))
  have h2 : ∀ x, n x = 0 → x = 0 := by
    intro x hx; rw [hn] at hx; exact hzero x hx
  have hincl : {x | n x ≤ 1} ⊆ {x | n₁ x ≤ 1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hn₁]; rw [hn] at hx
    have h0 : 0 ≤ kNorm K x := by rw [← hn]; exact apply_nonneg n x
    have : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ
    nlinarith
  obtain ⟨-, -, hV0, hVt, A, -, hcov, hcard⟩ := lemma_2_2 d n₁ n h1 h2 hincl 1 one_pos
  have hset : {x | n₁ x ≤ 1} = γ • {x | n x ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨γ⁻¹ • x, ?_, ?_⟩
      · rw [hn, hsmul, abs_of_pos (inv_pos.mpr hγpos), ← hn₁]; exact hx
      · rw [smul_smul, mul_inv_cancel₀ hγpos.ne', one_smul]
    · rintro ⟨z, hz, rfl⟩
      rw [hn₁, hsmul, abs_of_pos hγpos, ← mul_assoc, inv_mul_cancel₀ hγpos.ne', one_mul, ← hn]
      exact hz
  have hvol : volume {x | n₁ x ≤ 1} = ENNReal.ofReal (γ ^ d) * volume {x | n x ≤ 1} := by
    rw [hset, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hγpos d)]
  rw [hvol, ← mul_assoc, ENNReal.mul_div_cancel_right hV0.ne' hVt.ne,
    ← ENNReal.ofReal_mul (by positivity)] at hcard
  refine ⟨A, ?_, ?_⟩
  · have := (ENNReal.toReal_le_toReal (by simp) ENNReal.ofReal_ne_top).mpr hcard
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    simp only [ENNReal.toReal_natCast] at this
    calc (A.card : ℝ) ≤ (1 + 2 / 1) ^ d * γ ^ d := this
      _ = (3 * γ) ^ d := by rw [mul_pow]; norm_num
  · intro x hx
    have : n₁ x ≤ 1 := by
      rw [hn₁]
      calc γ⁻¹ * kNorm K x ≤ γ⁻¹ * γ := by gcongr
        _ = 1 := inv_mul_cancel₀ hγpos.ne'
    obtain ⟨a, ha, hxa⟩ := hcov x this
    exact ⟨a, ha, by rw [← hn]; exact hxa⟩

end LRDP_S39

theorem solution {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (y : Vec d) (γ : ℝ) (hγ : 1 ≤ γ) :
    CountLe (nearCells K P ρ γ y) ((k 1 : ℝ) * (3 * γ) ^ d) := by
  classical
  obtain ⟨hd, hρ, hsec⟩ := hP
  obtain ⟨-, hS⟩ := hsec 1 le_rfl hd
  obtain ⟨-, -, hcount⟩ := hS
  obtain ⟨-, -, hneg, hsmul, -, -, -, -, -, -, -, -⟩ := Aux.kNorm_basic K hK
  obtain ⟨A, hAcard, hAcov⟩ := LRDP_S39.net_card K hK γ hγ
  intro t ht
  -- each cell of t lies in some fibre
  have hsub : t ⊆ A.biUnion (fun a => t.filter
      (fun c => c ∈ intersectingCells K P (y + ρ • a) ((1 / ((1 : ℕ) : ℝ)) * ρ))) := by
    intro c hc
    have hnear := ht c hc
    simp only [nearCells, Set.mem_ofPred_eq, cellDistance] at hnear
    obtain ⟨x0, hx0⟩ := P.nonempty c.val c.property
    have hne : ((fun x => kNorm K (y - x)) '' c.val).Nonempty := ⟨_, x0, hx0, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hnear
    have hz : kNorm K (ρ⁻¹ • (x - y)) ≤ γ := by
      rw [hsmul, abs_of_pos (inv_pos.mpr hρ), ← neg_sub, hneg]
      rw [inv_mul_le_iff₀ hρ]
      linarith
    obtain ⟨a, ha, hza⟩ := hAcov _ hz
    rw [Finset.mem_biUnion]
    refine ⟨a, ha, Finset.mem_filter.mpr ⟨hc, x, hx, ?_⟩⟩
    have : x - (y + ρ • a) = ρ • (ρ⁻¹ • (x - y) - a) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
    rw [this, hsmul, abs_of_pos hρ]
    simp only [Nat.cast_one, div_one, one_mul]
    nlinarith
  have hcard := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := A) (t := fun a => t.filter
      (fun c => c ∈ intersectingCells K P (y + ρ • a) ((1 / ((1 : ℕ) : ℝ)) * ρ)))
  have hfib : ∀ a ∈ A, ((t.filter (fun c => c ∈ intersectingCells K P (y + ρ • a)
      ((1 / ((1 : ℕ) : ℝ)) * ρ))).card : ℝ) ≤ k 1 := by
    intro a _
    apply hcount
    intro c hc
    exact (Finset.mem_filter.mp hc).2
  have hsum : (t.card : ℝ) ≤ ∑ a ∈ A, ((t.filter (fun c => c ∈ intersectingCells K P (y + ρ • a)
      ((1 / ((1 : ℕ) : ℝ)) * ρ))).card : ℝ) := by
    exact_mod_cast hcard.trans hbu
  calc (t.card : ℝ) ≤ ∑ a ∈ A, ((t.filter (fun c => c ∈ intersectingCells K P (y + ρ • a)
      ((1 / ((1 : ℕ) : ℝ)) * ρ))).card : ℝ) := hsum
    _ ≤ ∑ _a ∈ A, (k 1 : ℝ) := Finset.sum_le_sum hfib
    _ = A.card * (k 1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * γ) ^ d * (k 1 : ℝ) := by gcongr
    _ = (k 1 : ℝ) * (3 * γ) ^ d := mul_comm _ _
