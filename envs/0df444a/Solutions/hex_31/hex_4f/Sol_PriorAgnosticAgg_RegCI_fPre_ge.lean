-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_fPre_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:43:11.842414+00:00
-- url     : https://prove2.me/submissions/34e7a76e-2d55-4bad-9ed2-a93c8213b881

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg
namespace FPreCI

lemma fPre_diag (a : ℝ) (h0 : 0 < a) (h1 : a < 1) : fPre a a = a := by
  unfold fPre
  rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_pos (by norm_num)]
  have hp : 0 < precision a := by unfold precision; apply div_pos one_pos; nlinarith
  field_simp

lemma sq0 : Real.sqrt (precision (289/2053)) = 2053/714 := by
  rw [show precision (289/2053) = (2053/714 : ℝ) ^ 2 by norm_num [precision]]
  exact Real.sqrt_sq (by norm_num)

lemma sq1 : Real.sqrt (precision (169/233)) = 233/104 := by
  rw [show precision (169/233) = (233/104 : ℝ) ^ 2 by norm_num [precision]]
  exact Real.sqrt_sq (by norm_num)

lemma fPre_lh : fPre (289/2053) (169/233) =
    (2053/714 * (289/2053) + 233/104 * (169/233)) / (2053/714 + 233/104) := by
  unfold fPre
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num [abs_le]),
    sq0, sq1]

lemma fPre_hl : fPre (169/233) (289/2053) =
    (233/104 * (169/233) + 2053/714 * (289/2053)) / (233/104 + 2053/714) := by
  unfold fPre
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num [abs_le]),
    sq0, sq1]

lemma bin_fpre :
    (2946/100000 : ℝ) ≤ binRegret fPre (289/2053) 1 (3/8) (98544/349525) 1 (98544/349525) 1 := by
  have d0 := fPre_diag (289/2053) (by norm_num) (by norm_num)
  have d1 := fPre_diag (169/233) (by norm_num) (by norm_num)
  norm_num [binRegret, Fintype.sum_bool, lik, wavg]
  rw [d0, d1, fPre_lh, fPre_hl]
  norm_num

lemma fPre_known : fPre (321/500) (121/500) =
    (precision (321/500) * (321/500) + precision (121/500) * (121/500)) /
      (precision (321/500) + precision (121/500)) := by
  unfold fPre
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num [abs_le])]

lemma fPre_zero_left (x : ℝ) (hx : x < 1) : fPre 0 x = 0 := by
  unfold fPre
  rw [if_neg (by rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith), if_pos (Or.inl le_rfl)]

lemma fPre_zero_right (x : ℝ) (hx : x < 1) : fPre x 0 = 0 := by
  unfold fPre
  rw [if_neg (by rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith), if_pos (Or.inr le_rfl)]

lemma bin_fpre_known : (2335/100000 : ℝ) ≤
    binRegret fPre 0 1 (31/200) (5549/54249) 1 (11749/20449) 1 := by
  norm_num [binRegret, Fintype.sum_bool, lik, wavg, fPre_zero_left, fPre_zero_right]
  rw [fPre_known]
  norm_num [precision]

lemma reg_mono (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop) (h : ∀ I, P I → Q I) :
    Reg.{u} f P ≤ Reg.{u} f Q := by
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : Q J) =>
    ((regret f J : ℝ) : EReal)) I (h I hI)

theorem RegCI_fPre_ge :
    ((2946/100000 : ℝ) : EReal) ≤ RegCI.{u} fPre ∧
    ((2335/100000 : ℝ) : EReal) ≤ Reg.{u} fPre (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  constructor
  · have h := binRegret_le_Reg_two.{u} fPre (289/2053) 1 (by norm_num [IsStatePair]) (3/8)
      (98544/349525) 1 (98544/349525) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine le_trans (EReal.coe_le_coe_iff.mpr bin_fpre) (le_trans h ?_)
    exact reg_mono _ _ _ fun I hI => hI.1
  · have h := binRegret_le_Reg_two.{u} fPre 0 1 (by norm_num [IsStatePair]) (31/200)
      (5549/54249) 1 (11749/20449) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine le_trans (EReal.coe_le_coe_iff.mpr bin_fpre_known) (le_trans h ?_)
    exact reg_mono _ _ _ fun I hI => ⟨hI.1, hI.2.1, hI.2.2.1⟩

end FPreCI
end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ((2946 / 100000 : ℝ) : EReal) ≤ RegCI.{u} fPre ∧
    ((2335 / 100000 : ℝ) : EReal) ≤ Reg.{u} fPre (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  FPreCI.RegCI_fPre_ge
