-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.Supplement.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:50.311849+00:00
-- url     : https://prove2.me/submissions/9eace82e-6279-41a9-ab89-a4c7c37ae91a

import Mathlib
import Definitions.hex_57.hex_0f.Def_MuonLastIterate110_Stochastic_Supplement_FixedStep

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.Supplement

private lemma tracking_bound {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (x y : ℝ) :
    (β * (x + y)) ^ 2 ≤
      (1 + β) / 2 * x ^ 2 + β * (1 + β) / (1 - β) * y ^ 2 := by
  rw [div_mul_eq_mul_div _ _ (y ^ 2), ← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hβ1)]
  linarith only [mul_nonneg hβ (sq_nonneg ((1 - β) * x - β * y)),
    sq_nonneg ((1 - β) * x), mul_nonneg hβ (sq_nonneg y)]

theorem solution {m n : ℕ} (S : Muon m n) (L Finf β θ η : ℝ)
    (hF : Assumption31 S.F L Finf) (hfixed : FixedStep S L β θ η) (t : ℕ) (ht : 1 ≤ t) :
    ‖S.e (fun _ => 0) (t + 1)‖ ^ 2 ≤
      (1 + β) / 2 * ‖S.e (fun _ => 0) t‖ ^ 2 +
        β * (1 + β) * L ^ 2 * η ^ 2 / (1 - β) * ‖S.D (fun _ => 0) t‖ ^ 2 := by
  rcases hfixed with ⟨_, _, hβ, hβ1, _, _, hη, _, hs⟩
  let ζ : ℕ → Mat m n := fun _ => 0
  have hw : S.W ζ (t + 1) = S.W ζ t - η • S.D ζ t := by
    rw [← (hs t ht).2.2]
    cases t with
    | zero => omega
    | succ k => rfl
  have hm : S.M ζ (t + 1) = β • S.M ζ t + (1 - β) • S.g ζ (t + 1) := by
    rw [← (hs (t + 1) (by omega)).1]
    change S.β (t + 1) • S.M ζ t + (1 - S.β (t + 1)) • (S.g ζ (t + 1) + 0) = _
    rw [add_zero]
  have he : S.e ζ (t + 1) = β • (S.e ζ t + (S.g ζ t - S.g ζ (t + 1))) := by
    unfold Muon.e
    rw [hm, sub_add_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hg : ‖S.g ζ t - S.g ζ (t + 1)‖ ≤ L * (η * ‖S.D ζ t‖) := by
    apply (hF.2.2.2 (S.W ζ t) (S.W ζ (t + 1))).trans
    rw [hw, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  calc
    ‖S.e ζ (t + 1)‖ ^ 2 ≤ (β * (‖S.e ζ t‖ + L * (η * ‖S.D ζ t‖))) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hg)) hβ
    _ ≤ (1 + β) / 2 * ‖S.e ζ t‖ ^ 2 +
        β * (1 + β) / (1 - β) * (L * (η * ‖S.D ζ t‖)) ^ 2 :=
      tracking_bound hβ hβ1 _ _
    _ = _ := by ring
