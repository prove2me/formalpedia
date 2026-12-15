-- Prove2me | Definitions.hex_48.hex_8f.Def_RNotes_P2M_PartI_theorem_13_5_1_analytic_r3
-- name    : RNotes_P2M_PartI_theorem_13_5_1_analytic_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:01:06.532891+00:00
-- url     : https://prove2.me/theorems/488fbdec-b845-5376-830f-681e6755e7e0
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_5_1_analytic
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_5_1_analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_5_1_analytic of the rnote repository at 4d5ddaa8.

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_28.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_y1_r3
import Definitions.hex_53.hex_62.Def_RNotes_P2M_PartI_theorem_13_4_1_odd_r3
import Definitions.hex_bd.hex_f6.Def_RNotes_Upstream_RRThetaForms
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_5_1_analytic`

Title: Analyticity of each recursive coefficient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The theta series `theta_(1,1)` is the cube of the Euler function, hence
-- nonzero on the open unit disk.
private lemma ch13Theta_one_one_zero_ne (q : ℂ) (hq : ‖q‖ < 1) :
    ch13ThetaScaled 1 1 0 q ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [c1361y1_weighted q hq2]
  exact pow_ne_zero 3 (RNotes.Upstream.eulerFunction_ne_zero (q ^ 2) hq2)

-- The finite q-Pochhammer symbol `(q; q)_n` is nonzero on the open unit disk.
lemma qPoch_self_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch q q n ≠ 0 := by
  unfold qPoch
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : q * q ^ k = q ^ (k + 1) := by rw [pow_succ']
  rw [h]
  apply sub_ne_zero.mpr
  intro hzero
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [← hzero] at hlt
  simp at hlt

-- The recursion numerator is analytic in `q` whenever the coefficient vector is.
private lemma ch13Rec_analytic (y : ℕ → ℂ → ℂ) (N : ℕ)
    (hy : ∀ j, AnalyticOnNhd ℂ (y j) (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (fun q => ch13Rec q (fun j => y j q) N) (Metric.ball 0 1) := by
  unfold ch13Rec
  have h₁ : (fun q => ∑ j ∈ Finset.range (N + 1),
      ∑ t ∈ ch13Partitions j,
        (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
          ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
            ((N - j) * (N - j + 1) / 2) q /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) =
      (∑ j ∈ Finset.range (N + 1), fun q =>
        ∑ t ∈ ch13Partitions j,
          (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
            (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
            ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
              ((N - j) * (N - j + 1) / 2) q /
            (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) := by
    funext q
    simp only [Finset.sum_apply]
  rw [h₁]
  apply Finset.analyticOnNhd_sum
  intro j hj
  have h₂ : (fun q => ∑ t ∈ ch13Partitions j,
      (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
        ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
          ((N - j) * (N - j + 1) / 2) q /
        (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) =
      (∑ t ∈ ch13Partitions j, fun q =>
        (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
          ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
            ((N - j) * (N - j + 1) / 2) q /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) := by
    funext q
    simp only [Finset.sum_apply]
  rw [h₂]
  apply Finset.analyticOnNhd_sum
  intro t ht
  have hf₁ : AnalyticOnNhd ℂ
      (fun q => ∏ i : Fin j, y (i.val + 1) q ^ (t i).val) (Metric.ball 0 1) := by
    apply Finset.analyticOnNhd_fun_prod
    intro i hi
    exact (hy (i.val + 1)).pow (t i).val
  have hf₂ : AnalyticOnNhd ℂ
      (fun q => ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
        ((N - j) * (N - j + 1) / 2) q) (Metric.ball 0 1) :=
    c1341_analyticOnNhd _ _ _
  have hf₃ : AnalyticOnNhd ℂ (fun q : ℂ => qPoch q q (N - j)) (Metric.ball 0 1) := by
    unfold qPoch
    apply Finset.analyticOnNhd_fun_prod
    intro k hk
    have h : (fun q : ℂ => 1 - q * q ^ k) = (fun q : ℂ => 1 - q ^ (k + 1)) := by
      funext q
      rw [pow_succ]
      ring
    rw [h]
    exact analyticOnNhd_const.sub (analyticOnNhd_id.pow (k + 1))
  have hconst₁ : AnalyticOnNhd ℂ
      (fun _ : ℂ => (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val)) (Metric.ball 0 1) :=
    analyticOnNhd_const
  have hconst₂ : AnalyticOnNhd ℂ
      (fun _ : ℂ => ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ)) (Metric.ball 0 1) :=
    analyticOnNhd_const
  have hnum : AnalyticOnNhd ℂ
      (fun q => (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
        ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
          ((N - j) * (N - j + 1) / 2) q) (Metric.ball 0 1) :=
    (hconst₁.mul hf₁).mul hf₂
  have hden : AnalyticOnNhd ℂ
      (fun q => qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))
      (Metric.ball 0 1) :=
    hf₃.mul hconst₂
  have hden_ne : ∀ q ∈ Metric.ball 0 1,
      qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ) ≠ 0 := by
    intro q hq
    apply mul_ne_zero
    · exact qPoch_self_ne q (by simpa [Metric.mem_ball, dist_zero_right] using hq) (N - j)
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact_mod_cast Nat.factorial_ne_zero (t i).val
  exact hnum.div hden hden_ne

-- The triangular recursion preserves analyticity, coefficient by coefficient.
private lemma ch13YVec_analytic (M : ℕ) :
    ∀ i, AnalyticOnNhd ℂ (fun q => ch13YVec q M i) (Metric.ball 0 1) := by
  induction M with
  | zero =>
      intro i
      simp only [ch13YVec]
      exact analyticOnNhd_const
  | succ M ih =>
      intro i
      by_cases hi : i = M + 1
      · subst i
        simp only [ch13YVec, if_true]
        apply AnalyticOnNhd.div
        · exact ch13Rec_analytic (fun j q => ch13YVec q M j) (M + 1) ih
        · exact c1341_analyticOnNhd 1 1 0
        · intro q hq
          exact ch13Theta_one_one_zero_ne q
            (by simpa [Metric.mem_ball, dist_zero_right] using hq)
      · simp only [ch13YVec, hi, if_false]
        exact ih i

theorem theorem_13_5_1_analytic (i : ℕ) (hi : 0 < i) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13Y q i) (Metric.ball 0 1) := by
  simpa [ch13Y] using ch13YVec_analytic i i

end
end RamanujanLostNotebook.PartI


