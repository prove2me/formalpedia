-- Prove2me | solution 1 for AsymTradingProphets.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:19:21.63542+00:00
-- url     : https://prove2.me/submissions/9cf35175-b11b-4d03-92f7-d53b9d350cab

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace AsymTradingProphets
namespace NoInit

/-- buying price `1` -/
noncomputable def b1 : WithTop ℝ := ((1 : ℝ) : WithTop ℝ)
@[simp] lemma b1_ne_top : b1 ≠ ⊤ := WithTop.coe_ne_top
@[simp] lemma untopD_b1 : b1.untopD 0 = 1 := rfl

/-- request 1: buy at price 1 (selling earns 0) -/
noncomputable def c0 : PriceTuple := (b1, 0)
/-- a dead request: no buying, selling earns 0 -/
noncomputable def u0 : PriceTuple := (⊤, 0)
/-- no buying, selling earns 2 -/
noncomputable def u2 : PriceTuple := (⊤, 2)

lemma u2_ne_u0 : u2 ≠ u0 := by simp [u2, u0]

noncomputable def muX : Measure PriceTuple :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac u0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac u2

instance : IsProbabilityMeasure muX :=
  ⟨by simp [muX, ENNReal.inv_two_add_inv_two]⟩

noncomputable def DtM (n : ℕ) (t : Fin (n + 2)) : Measure PriceTuple :=
  if t.val = 0 then Measure.dirac c0 else if t.val = 1 then muX else Measure.dirac u0

instance (n : ℕ) (t : Fin (n + 2)) : IsProbabilityMeasure (DtM n t) := by
  unfold DtM; split_ifs <;> infer_instance

noncomputable def Dt (n : ℕ) (t : Fin (n + 2)) : ProbabilityMeasure PriceTuple :=
  ⟨DtM n t, inferInstance⟩

noncomputable abbrev inst (n : ℕ) : Instance where
  T := n + 2
  B := n + 1
  B0 := 0
  D := Dt n
  one_le_B := by omega
  B0_le_B := by omega

instance (n : ℕ) : IsProbabilityMeasure (inst n).law := by
  unfold Instance.law; infer_instance

/-- the support property -/
def Q (n : ℕ) (t : Fin (n + 2)) (p : PriceTuple) : Prop :=
  (t.val = 0 → p = c0) ∧ (t.val = 1 → p = u0 ∨ p = u2) ∧ (2 ≤ t.val → p = u0)

lemma Dt_coe (n : ℕ) (t : Fin (n + 2)) : (Dt n t : Measure PriceTuple) =
    if t.val = 0 then Measure.dirac c0 else if t.val = 1 then muX else Measure.dirac u0 := by
  rfl

lemma ae_Dt (n : ℕ) (t : Fin (n + 2)) : ∀ᵐ p ∂(Dt n t : Measure PriceTuple), Q n t p := by
  rw [Dt_coe]
  unfold Q
  split_ifs with h0 h1
  · rw [ae_dirac_eq]; simp [h0]
  · rw [muX, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure; rw [ae_dirac_eq]; simp [h1]
    · apply Measure.ae_smul_measure; rw [ae_dirac_eq]; simp [h1]
  · rw [ae_dirac_eq]; simp [h0, h1]

lemma ae_law (n : ℕ) : ∀ᵐ x ∂(inst n).law, ∀ t : Fin (n + 2), Q n t (x t) := by
  rw [ae_all_iff]
  intro t
  have hmp := measurePreserving_eval (fun t : Fin (n + 2) => (Dt n t : Measure PriceTuple)) t
  refine ae_of_ae_map (p := fun y : PriceTuple => Q n t y)
    (measurable_pi_apply (X := fun _ : Fin (n + 2) => PriceTuple) t).aemeasurable ?_
  rw [show Measure.map (fun x : Fin (n + 2) → PriceTuple => x t)
    (inst n).law = (Dt n t : Measure PriceTuple) from hmp.map_eq]
  exact ae_Dt n t

lemma D1 (n : ℕ) : (Dt n 1 : Measure PriceTuple) = muX := by
  rw [Dt_coe]; simp

lemma integral_muX (f : PriceTuple → ℝ) : ∫ p, f p ∂muX = (1/2) * f u0 + (1/2) * f u2 := by
  rw [muX, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integral_coord1 (n : ℕ) (g : PriceTuple → ℝ) (hg : Measurable g) :
    ∫ x, g (x 1) ∂(inst n).law = (1/2) * g u0 + (1/2) * g u2 := by
  have hmp := measurePreserving_eval (fun t : Fin (n + 2) => (Dt n t : Measure PriceTuple)) 1
  have : ∫ x, g (x 1) ∂(inst n).law = ∫ p, g p ∂(Dt n 1 : Measure PriceTuple) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [this, D1, integral_muX]

/-- the remaining dead requests do not change the profit -/
lemma rest_profit (B : ℕ) (π : Policy) (l : List PriceTuple) (hl : ∀ p ∈ l, p = u0) :
    ∀ st : RunState, (l.foldl (step B π) st).profit = st.profit := by
  induction l with
  | nil => intro st; rfl
  | cons p l ih =>
    intro st
    have hp : p = u0 := hl p (by simp)
    rw [List.foldl_cons, ih (fun q hq => hl q (by simp [hq]))]
    subst hp
    simp only [step]
    cases π (st.hist ++ [u0]) st.inv <;> simp [applyAction, u0] <;> split_ifs <;> rfl

lemma run_eq (n : ℕ) (π : Policy) (x : Fin (n + 2) → PriceTuple)
    (hx : ∀ t, Q n t (x t)) :
    (runFrom (n + 1) π 0 (List.ofFn x)).profit =
      (step (n + 1) π (step (n + 1) π ⟨[], 0, 0⟩ (x 0)) (x 1)).profit := by
  have hl : List.ofFn x = x 0 :: x 1 :: List.ofFn (fun i : Fin n => x i.succ.succ) := by
    simp [List.ofFn_succ]
  rw [hl]
  unfold runFrom
  rw [List.foldl_cons, List.foldl_cons]
  apply rest_profit
  intro p hp
  rw [List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  exact (hx i.succ.succ).2.2 (by simp)

lemma two_step (n : ℕ) (a1 a2 : Action) (q : PriceTuple) (hq : q = u0 ∨ q = u2) :
    (applyAction (n + 1) q a2 (applyAction (n + 1) c0 a1 0 0).1
      (applyAction (n + 1) c0 a1 0 0).2).2 ≤
      (if a1 = .buy then (1:ℝ) else 0) * (q.2 - 1) := by
  rcases hq with rfl | rfl <;> cases a1 <;> cases a2 <;> simp [applyAction, c0, u0, u2] <;> norm_num

lemma profit_bound (n : ℕ) (π : Policy) (x : Fin (n + 2) → PriceTuple)
    (hx : ∀ t, Q n t (x t)) :
    (runFrom (n + 1) π 0 (List.ofFn x)).profit ≤
      (if π [c0] 0 = .buy then (1:ℝ) else 0) * ((x 1).2 - 1) := by
  rw [run_eq n π x hx]
  have h0 : x 0 = c0 := (hx 0).1 rfl
  have h1 : x 1 = u0 ∨ x 1 = u2 := (hx 1).2.1 (by simp)
  simp only [step, List.nil_append, h0]
  exact two_step n _ _ _ h1

lemma opt_eq (n : ℕ) (x : Fin (n + 2) → PriceTuple) (hx : ∀ t, Q n t (x t)) :
    (inst n).OPT x = max ((x 1).2 - 1) 0 := by
  have h0 : x 0 = c0 := (hx 0).1 rfl
  have h1 : x 1 = u0 ∨ x 1 = u2 := (hx 1).2.1 (by simp)
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    have := profit_bound n (openLoop a) x hx
    refine this.trans ?_
    split_ifs
    · simp
    · simp
  · apply max_le
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ
        (fun t : Fin (n + 2) => if t.val = 0 then Action.buy else if t.val = 1 then Action.sell
          else Action.skip)))
      simp only [Instance.offlineProfit]
      rw [run_eq n _ x hx]
      simp only [step, List.nil_append, openLoop, h0]
      rcases h1 with h1 | h1 <;> simp [applyAction, h1, c0, u0, u2] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (fun _ => Action.skip)))
      simp only [Instance.offlineProfit]
      rw [run_eq n _ x hx]
      simp [step, openLoop, applyAction]

lemma opt_ae (n : ℕ) : (inst n).OPT =ᵐ[(inst n).law] fun x => max ((x 1).2 - 1) 0 := by
  filter_upwards [ae_law n] with x hx using opt_eq n x hx

lemma integrable_H (n : ℕ) :
    Integrable (fun x : Fin (n + 2) → PriceTuple => max ((x 1).2 - 1) 0) (inst n).law := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact (((measurable_snd.comp (measurable_pi_apply 1)).sub_const 1).max
      measurable_const).aestronglyMeasurable
  · filter_upwards [ae_law n] with x hx
    rcases (hx 1).2.1 (by simp) with h | h <;> simp [h, u0, u2] <;> norm_num

lemma integrable_opt (n : ℕ) : Integrable (inst n).OPT (inst n).law :=
  (integrable_H n).congr (opt_ae n).symm

lemma expectedOPT_eq (n : ℕ) : (inst n).expectedOPT = 1 / 2 := by
  rw [Instance.expectedOPT, integral_congr_ae (opt_ae n)]
  rw [integral_coord1 n (fun p => max (p.2 - 1) 0)
    ((measurable_snd.sub_const 1).max measurable_const)]
  simp [u0, u2]
  norm_num

lemma alg_nonpos (n : ℕ) (A : OnlineAlgorithm) : A.expectedProfit (inst n) ≤ 0 := by
  unfold OnlineAlgorithm.expectedProfit OnlineAlgorithm.expectedProfitFrom
  by_cases hi : Integrable (A.profitFrom (inst n) (inst n).B0) (A.jointLaw (inst n))
  · rw [OnlineAlgorithm.jointLaw] at hi ⊢
    rw [integral_prod _ hi]
    apply integral_nonpos_of_ae
    filter_upwards [hi.prod_right_ae] with ω hω
    set β : ℝ := if A.act ω [c0] 0 = .buy then 1 else 0
    let G : (Fin (n + 2) → PriceTuple) → ℝ := fun x => β * ((x 1).2 - 1)
    have hG : Integrable G (inst n).law := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (measurable_const.mul ((measurable_snd.comp (measurable_pi_apply 1)).sub_const
          1)).aestronglyMeasurable
      · filter_upwards [ae_law n] with x hx
        simp only [G, β]
        rcases (hx 1).2.1 (by simp) with h | h <;> split_ifs <;> simp [h, u0, u2] <;> norm_num
    have hle : ∫ x, A.profitFrom (inst n) (inst n).B0 (ω, x) ∂(inst n).law ≤
        ∫ x, G x ∂(inst n).law := by
      apply integral_mono_ae hω hG
      filter_upwards [ae_law n] with x hx
      exact profit_bound n (A.act ω) x hx
    refine hle.trans (le_of_eq ?_)
    simp only [G]
    rw [integral_coord1 n (fun p => β * (p.2 - 1))
      (measurable_const.mul (measurable_snd.sub_const 1))]
    simp [u0, u2]
    ring
  · rw [integral_undef hi]

end NoInit
end AsymTradingProphets

open AsymTradingProphets in
theorem solution (B : ℕ) (hB : 1 ≤ B) :
    ∃ I : Instance, I.B = B ∧ I.B0 = 0 ∧ I.B0 ≤ I.T ∧ I.B ≤ I.B0 + I.T ∧
      Integrable I.OPT I.law ∧ 0 < I.expectedOPT ∧
      ∀ A : OnlineAlgorithm, A.expectedProfit I ≤ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨NoInit.inst n, rfl, rfl, by simp, by simp, NoInit.integrable_opt n, ?_,
    fun A => NoInit.alg_nonpos n A⟩
  rw [NoInit.expectedOPT_eq]
  norm_num
