-- Prove2me | solution 1 for TSTutorial.InfoRatio.sum_condMutualInfo_le_entropy
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T11:39:52.480402+00:00
-- url     : https://prove2.me/submissions/c41455bd-590e-4a51-962c-49e875168326

import Mathlib
import Definitions.hex_f1.hex_15.Def_TSTutorial_InfoRatio_Setting

open MeasureTheory Finset TSTutorial.InfoRatio
noncomputable section
namespace Chain98
variable {X Y Θ : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace Θ] (M : Model X Y Θ) (π : Policy X Y) (hπ : IsPolicy π)
    {s : ℕ}

def ext (h : Hist X Y s) (z : X × Y) : Hist X Y (s+1) :=
  Fin.snoc (α:=fun _ => X × Y) h z

omit [DecidableEq X] in
lemma nextLik (h : Hist X Y s) (z : X × Y) (θ : Θ) :
    lik M π (s+1) θ (ext h z) = lik M π s θ h * (π s h z.1 * M.q θ z.1 z.2) := by
  have hh (k : ℕ) (hk : k ≤ s) :
      histPrefix (ext h z) k (by omega) = histPrefix h k hk := by
    funext i
    exact Fin.snoc_castSucc (α:=fun _ => X × Y) z h (Fin.castLE hk i)
  have hl : histPrefix (ext h z) s (by omega) = h := hh s le_rfl
  unfold lik
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,hl]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [hh _ i.isLt.le]
    simp [ext]
  · simp [ext]

omit [DecidableEq X] in
lemma likMeas (h : Hist X Y s) : Measurable (fun θ => lik M π s θ h) :=
  Finset.measurable_prod _ fun _ _ => measurable_const.mul (M.q_measurable _ _)

include hπ
omit [DecidableEq X] in
lemma bounds (h : Hist X Y s) (θ : Θ) :
    0 ≤ lik M π s θ h ∧ lik M π s θ h ≤ 1 := by
  have hp (i : Fin s) (_ : i ∈ univ) :
      0 ≤ π i.val (histPrefix h i.val i.isLt.le) (h i).1 * M.q θ (h i).1 (h i).2 :=
    mul_nonneg (hπ.1 _ _ _) (M.q_nonneg _ _ _)
  refine ⟨prod_nonneg hp,prod_le_one hp ?_⟩
  intro i _
  exact (mul_le_of_le_one_right (hπ.1 _ _ _) ((single_le_sum
    (fun y _ => M.q_nonneg θ (h i).1 y) (mem_univ (h i).2)).trans_eq (M.q_sum_one _ _))).trans
    ((single_le_sum (fun a _ => hπ.1 i.val (histPrefix h i.val i.isLt.le) a)
      (mem_univ (h i).1)).trans_eq (hπ.2 _ _))

def joint (h : Hist X Y s) (a : X) (θ : Θ) :=
  (if M.xStar θ = a then (1:ℝ) else 0) * lik M π s θ h

lemma jb (h : Hist X Y s) (a : X) (θ : Θ) :
    0 ≤ joint M π h a θ ∧ joint M π h a θ ≤ lik M π s θ h := by
  have hh := (bounds M π hπ h θ).1
  unfold joint
  split <;> simp [hh]

lemma ints (h : Hist X Y s) (a : X) : Integrable (joint M π h a) M.P := by
  let _ := M.P_prob
  have hm : Measurable (fun θ => if M.xStar θ = a then (1:ℝ) else 0) :=
    Measurable.ite (M.xStar_measurable a) measurable_const measurable_const
  apply Integrable.of_bound (hm.mul (likMeas M π h)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun θ => by
    change ‖joint M π h a θ‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (jb M π hπ h a θ).1]
    exact (jb M π hπ h a θ).2.trans (bounds M π hπ h θ).2

lemma jBounds (h : Hist X Y s) (a : X) :
    0 ≤ jointProb M π s a h ∧ jointProb M π s a h ≤ histProb M π s h := by
  let _ := M.P_prob
  refine ⟨integral_nonneg (fun θ => (jb M π hπ h a θ).1),
    integral_mono (ints M π hπ h a) ?_ (fun θ => (jb M π hπ h a θ).2)⟩
  apply Integrable.of_bound (likMeas M π h).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds M π hπ h θ).1]
    exact (bounds M π hπ h θ).2

lemma marginal (h : Hist X Y s) (a : X) :
    ∑ z, jointProb M π (s+1) a (ext h z) = jointProb M π s a h := by
  change (∑ z, ∫ θ, joint M π (ext h z) a θ ∂M.P) = ∫ θ, joint M π h a θ ∂M.P
  rw [← integral_finsetSum _ (fun z _ => ints M π hπ (ext h z) a)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  simp only [joint,nextLik,Fintype.sum_prod_type,← mul_sum,M.q_sum_one,hπ.2,mul_one]

def term (h : Hist X Y s) (a : X) : ℝ :=
  jointProb M π s a h * (Real.log (histProb M π s h) - Real.log (jointProb M π s a h))
def pot (s : ℕ) := ∑ h : Hist X Y s, ∑ a, term M π h a

lemma pos (s : ℕ) : 0 ≤ pot M π s := by
  refine sum_nonneg fun h _ => sum_nonneg fun a _ => ?_
  obtain ⟨hl,hu⟩ := jBounds M π hπ h a
  unfold term
  rcases hl.eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_nonneg hl (sub_nonneg.mpr (Real.log_le_log e hu))

omit hπ in
lemma init : pot M π 0 = entropyStar M := by
  let _ := M.P_prob
  unfold pot entropyStar
  rw [Fintype.sum_unique]
  apply sum_congr rfl
  intro a _
  have e : jointProb M π 0 a default = starProb M a := by
    rw [jointProb,starProb,← measureReal_def,← integral_indicator_one (M.xStar_measurable a)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    simp [lik,Set.indicator]
  have h : histProb M π 0 default = 1 := by simp [histProb,lik]
  rw [term,e,h,Real.log_one,Real.negMulLog_eq_neg]
  ring

lemma row (h : Hist X Y s) (a : X) :
    ∑ z, jointProb M π (s+1) a (ext h z) *
      Real.log (jointProb M π (s+1) a (ext h z) * histProb M π s h /
        (jointProb M π s a h * histProb M π (s+1) (ext h z))) =
    term M π h a - ∑ z, term M π (ext h z) a := by
  conv_rhs =>
    lhs
    unfold term
    lhs
    rw [← marginal M π hπ h a]
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have hj := jBounds M π hπ (ext h z) a
  unfold term
  rcases hj.1.eq_or_lt with e|e
  · rw [← e]; ring
  have hx := e.trans_le hj.2
  have hy := e.trans_le ((single_le_sum (fun w _ => (jBounds M π hπ (ext h w) a).1)
    (mem_univ z)).trans_eq (marginal M π hπ h a))
  have hz := hy.trans_le (jBounds M π hπ h a).2
  rw [Real.log_div (mul_pos e hz).ne' (mul_pos hy hx).ne',
    Real.log_mul e.ne' hz.ne',Real.log_mul hy.ne' hx.ne']
  ring

lemma step (s : ℕ) : condMutualInfo M π s = pot M π s - pot M π (s+1) := by
  unfold condMutualInfo
  simp_rw [show ∀ (h : Hist X Y s) (z : X × Y),
    Fin.snoc (α:=fun _ => X × Y) h z = ext h z from fun _ _ => rfl,row M π hπ]
  simp_rw [sum_sub_distrib]
  unfold pot
  congr 1
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s+1) => X × Y)),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  <;> rfl

end Chain98
open Chain98

theorem solution {X Y Θ : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace Θ] (M : Model X Y Θ) (π : Policy X Y) (hπ : IsPolicy π) (T : ℕ) :
    ∑ s : Fin T, condMutualInfo M π s ≤ entropyStar M := by
  simp_rw [step M π hπ]
  rw [Fin.sum_univ_eq_sum_range (fun i => pot M π i - pot M π (i+1)),sum_range_sub',init]
  exact sub_le_self _ (pos M π hπ T)

end
