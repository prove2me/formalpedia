-- Prove2me | solution 1 for IndependentInfoPricing.Main.conditional_smaller_side
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:52.455005+00:00
-- url     : https://prove2.me/submissions/8ea9e6ad-3046-49ca-b4ad-8724b725af85

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma valid_activation {p : Values ι} (hp : ∀ i, 0 ≤ p i) : ValidMenu (activation p) := by
  classical
  refine ⟨by simp [HasFree, activation], ?_⟩
  intro e he
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · exact ⟨Finset.sum_nonneg fun i _ => hp i, fun i => by by_cases hi : i ∈ T <;> simp [hi]⟩
  · simp
  · simp

private lemma deact_free (p : Values ι) : HasFree (deactivation p) := by
  classical
  simp [HasFree, deactivation]

private lemma rev_entry (p : Values ι) (e : Values ι × ℝ) :
    e ∈ activation p ↔ (1 - e.1, e.2) ∈ deactivation p := by
  classical
  have rev (T : Finset ι) : 1 - (fun i => if i ∈ T then (1:ℝ) else 0) =
      (fun i => if i ∈ (Finset.univ \ T) then (1:ℝ) else 0) := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  constructor
  · intro he
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩)
      simp only [rev, ← Finset.compl_eq_univ_sdiff, compl_compl]
    · simpa using (deact_free p).2
    · simpa using (deact_free p).1
  · have back (z : Values ι × ℝ) (hz : z ∈ deactivation p) : (1-z.1,z.2) ∈ activation p := by
      rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨T,_,rfl⟩ | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
          (Finset.subset_univ _), ?_⟩)
        simp only [rev]
      · simpa using hf.2
      · simpa using hf.1
    intro he
    simpa using back _ he

private lemma dot_rev (v x : Values ι) : dot v (1-x) = (∑ i, v i) + dot (-v) x := by
  rw [dot, dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma deact_payment (p v : Values ι) :
    menuPayment false (activation p) (-v) = menuPayment false (deactivation p) v := by
  classical
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  obtain ⟨x,hx,_,px,hmax⟩ := winner false ⟨_, hf.1⟩ (-v)
  have hx' := (rev_entry p x).mp hx
  have hh (e : Values ι × ℝ) (he : e ∈ deactivation p) : prefers false v e (1-x.1,x.2) := by
    have he' : (1-e.1,e.2) ∈ activation p := (rev_entry p _).mpr (by simpa using he)
    have hy := hmax _ he'
    have h1 := dot_rev v (1-e.1)
    rw [sub_sub_cancel] at h1
    simp only [prefers, payoff, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rw [dot_rev v x.1]
    exact ⟨by linarith [hy.1], fun eh => hy.2 (by linarith)⟩
  exact px.symm.trans (best_spec hx' hh).2.symm

variable [DecidableEq ι]

private def wt (a : ι → ℝ) (S : Finset ι) := ∏ i, if i ∈ S then a i else 1-a i

private lemma wt_nonneg {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) :
    0 ≤ wt a S := Finset.prod_nonneg fun i _ => by
  split
  · exact (ha i).1
  · exact sub_nonneg.mpr (ha i).2

private lemma cube_eq (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a F = ∑ S, wt a S * F S := by
  rw [cubeExpectation, Finset.powerset_univ]; rfl

private lemma cube_one (a : ι → ℝ) : cubeExpectation a (fun _ => 1) = 1 := by
  have h : (∏ i, (a i + (1-a i))) = 1 := by simp
  rw [Finset.prod_add] at h
  rw [cubeExpectation]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_one, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1, h2]

private lemma split_cube (a : ι → ℝ) (F : Finset ι → ℝ) (i : ι) :
    cubeExpectation a F = ∑ S : Finset ι with i ∉ S,
      (∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j) *
        (a i * F (insert i S) + (1 - a i) * F S) := by
  rw [cube_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun S => i ∈ S)]
  have eq : (∑ S : Finset ι with i ∈ S, wt a S * F S) =
      ∑ S : Finset ι with i ∉ S, wt a (insert i S) * F (insert i S) := by
    refine Finset.sum_bij' (fun S _ => S.erase i) (fun S _ => insert i S)
      (by simp) (by simp) ?_ ?_ ?_
    · exact fun S hS => Finset.insert_erase (Finset.mem_filter.mp hS).2
    · exact fun S hS => Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  rw [eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnot := (Finset.mem_filter.mp hS).2
  unfold wt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => if j ∈ S then a j else 1 - a j)
      (Finset.mem_univ i), if_pos (Finset.mem_insert_self _ _), if_neg hnot]
  have he : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i S then a j else 1 - a j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

private lemma complement_cube (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation (fun i => 1 - a i) (fun S => F Sᶜ) = cubeExpectation a F := by
  rw [cube_eq, cube_eq]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro S _
  congr 1
  unfold wt
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

private lemma cube_mono (a b : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (F : Finset ι → ℝ) (hm : Monotone F) : cubeExpectation a F ≤ cubeExpectation b F := by
  let p (U : Finset ι) (i : ι) := if i ∈ U then b i else a i
  have h (U : Finset ι) : cubeExpectation a F ≤ cubeExpectation (p U) F := by
    induction U using Finset.induction_on with
    | empty => simp [p]
    | @insert i U hi ih =>
      refine ih.trans ?_
      rw [split_cube _ _ i, split_cube (p (insert i U)) _ i]
      refine Finset.sum_le_sum fun S _ => ?_
      have he : (∏ j ∈ Finset.univ.erase i, if j ∈ S then p (insert i U) j else 1-p (insert i U) j) =
          ∏ j ∈ Finset.univ.erase i, if j ∈ S then p U j else 1-p U j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [p, (Finset.mem_erase.mp hj).1]
      rw [he]
      apply mul_le_mul_of_nonneg_left
      · simp only [p, Finset.mem_insert_self, ↓reduceIte, if_neg hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hab i))
          (sub_nonneg.mpr (hm (Finset.subset_insert i S)))]
      · refine Finset.prod_nonneg fun j _ => ?_
        have hp : p U j ∈ Set.Icc (0 : ℝ) 1 := by unfold p; split; exact hb j; exact ha j
        split
        · exact hp.1
        · exact sub_nonneg.mpr hp.2
  simpa [p] using h Finset.univ

private lemma fair_shield (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, 1 / 2 ≤ a i) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    1 / 2 ≤ cubeExpectation a (fun S => if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0) := by
  let b (_ : ι) : ℝ := 1 / 2
  let F (S : Finset ι) : ℝ := if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0
  have hm : Monotone F := by
    intro S T hst
    unfold F
    have hsum : (∑ i ∈ S, r i) ≤ ∑ i ∈ T, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => hr i
    split_ifs with h h' <;> norm_num
    exact h' (h.trans hsum)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [b]
  refine le_trans ?_ (cube_mono b a hb ha hf F hm)
  have hc : cubeExpectation b (fun S => F Sᶜ) = cubeExpectation b F := by
    simpa only [b, show (1:ℝ)-1/2 = 1/2 by norm_num] using complement_cube b F
  have hpair (S : Finset ι) : 1 ≤ F S + F Sᶜ := by
    have h : (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i ∨ (∑ i, r i) / 2 ≤ ∑ i ∈ Sᶜ, r i := by
      rcases le_total (∑ i ∈ S, r i) (∑ i ∈ Sᶜ, r i) with h | h
      · right
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add h le_rfl)
      · left
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add le_rfl h)
    unfold F
    rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
  have hp : cubeExpectation b (fun _ => 1) ≤ cubeExpectation b F + cubeExpectation b (fun S => F Sᶜ) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair S) (wt_nonneg hb S)
  rw [hc, cube_one] at hp
  linarith

private lemma covariance (a w : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => countPositive w S * F S) =
      (∑ i, w i * a i) * cubeExpectation a F +
      cubeExpectation a (fun S => ∑ i ∈ S, w i * (1-a i) * (F S - F (S.erase i))) := by
  have expand (G : Finset ι → ι → ℝ) :
      cubeExpectation a (fun S => ∑ i ∈ S, G S i) =
        ∑ i, cubeExpectation a (fun S => if i ∈ S then G S i else 0) := by
    simp only [cube_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Finset ι)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [countPositive, Finset.sum_mul]
  rw [expand (fun S i => w i * F S), expand (fun S i => w i * (1-a i) * (F S - F (S.erase i))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_cube _ _ i, split_cube a F i, split_cube _ _ i, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := (Finset.mem_filter.mp hS).2
  simp only [Finset.mem_insert_self, ↓reduceIte, if_neg h, Finset.erase_insert h]
  ring

private def earned (S : Finset ι) (r : ι → ℝ) (U : Finset ι) : ℝ :=
  (∑ i ∈ U, if i ∈ S then r i / 2 else 0) *
    (if (∑ i, if i ∈ S then 0 else r i) / 2 ≤ ∑ i ∈ U, if i ∈ S then 0 else r i then 1 else 0)

private lemma half_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by linarith

private lemma earned_nonneg (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (U : Finset ι) :
    0 ≤ earned S r U := by
  apply mul_nonneg (Finset.sum_nonneg fun i _ => by split; exact half_nonneg (hr _); exact le_rfl)
  split <;> norm_num

private lemma earned_mean (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hf : ∀ i, 1/2 ≤ a i) :
    (∑ i ∈ S, r i) ≤ 8 * cubeExpectation a (earned S r) := by
  let b (i : ι) := if i ∈ S then 0 else r i
  let w (i : ι) := if i ∈ S then r i / 2 else 0
  let G (U : Finset ι) : ℝ := if (∑ i, b i) / 2 ≤ ∑ i ∈ U, b i then 1 else 0
  have hb (i : ι) : 0 ≤ b i := by unfold b; split; exact le_rfl; exact hr i
  have heg : 1/2 ≤ cubeExpectation a G := fair_shield a ha hf b hb
  have err (U : Finset ι) : (∑ i ∈ U, w i * (1 - a i) * (G U - G (U.erase i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h : i ∈ S
    · have he : ∑ j ∈ U.erase i, b j = ∑ j ∈ U, b j := by
        simpa [show b i = 0 by simp [b,h]] using Finset.sum_erase_add U b hi
      simp [G, he]
    · simp [w,h]
  have hw : (∑ i ∈ S, r i) / 4 ≤ ∑ i, w i * a i := by
    have h1 : (∑ i ∈ S, r i) / 4 = ∑ i, w i * (1/2) := by
      rw [← Finset.sum_mul, show (∑ i, w i) = (∑ i ∈ S, r i) / 2 by
        simp [w, Finset.sum_ite_mem, Finset.sum_div]]
      ring
    rw [h1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i)
      (by unfold w; split; exact half_nonneg (hr _); exact le_rfl)
  have eq : cubeExpectation a (earned S r) = (∑ i, w i * a i) * cubeExpectation a G := by
    change cubeExpectation a (fun U => countPositive w U * G U) = _
    rw [covariance]
    simp only [err]
    simp [cubeExpectation]
  have hn : 0 ≤ ∑ i ∈ S, r i := Finset.sum_nonneg fun i _ => hr i
  rw [eq]
  linarith [mul_le_mul hw heg (by norm_num) (by linarith)]

private lemma sum_off (S : Finset ι) (r : ι → ℝ) :
    (∑ i, if i ∈ S then 0 else r i) = ∑ i ∈ Finset.univ \ S, r i := by
  have h : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [← h, Finset.sum_filter]; simp

private lemma collect_payment (S U : Finset ι) (r p v : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) (hpS : ∀ i ∈ S, p i = r i / 2)
    (hs : (∑ i ∈ S, r i) ≤ ∑ i ∈ Finset.univ \ S, r i)
    (hv : ∀ i ∉ S, v i ≤ 0)
    (hu : ∀ i ∈ U, if i ∈ S then r i ≤ v i else r i ≤ -v i) :
    earned S r U ≤ menuPayment false (activation p) v := by
  classical
  obtain ⟨e,he,ue,pe,be⟩ := winner false ⟨_, (valid_activation hp).1.1⟩ v
  have hn := (valid_activation hp).2 _ he |>.1
  unfold earned
  split_ifs with hw
  case neg => rw [mul_zero, ← pe]; exact hn
  rw [mul_one]
  let T := Finset.univ.filter fun i => p i ≤ v i
  let a : Values ι := fun i => if i ∈ T then 1 else 0
  let q := ∑ i ∈ T, p i
  have hentry : (a,q) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), by
      apply Prod.ext
      · funext i; by_cases hi : i ∈ T <;> simp [a,hi]
      · rfl⟩)
  have util (R : Finset ι) : payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) =
      ∑ i, if i ∈ R then v i - p i else 0 := by
    simp [payoff, dot, mul_ite, Finset.sum_ite_mem, Finset.sum_sub_distrib]
  have ha : payoff false v (a,q) = ∑ i, max (v i-p i) 0 := by
    rw [show payoff false v (a,q) = _ from util T]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i ≤ v i
    · simp [T,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [T,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have h0 : 0 ≤ payoff false v (a,q) := by
    rw [ha]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h1 : (∑ i, v i) ≤ payoff false v (a,q) := by
    rw [ha]
    have hsum : (∑ i, v i) ≤ (∑ i, max (v i-p i) 0) +
        (∑ i ∈ S, r i) / 2 - (∑ i ∈ U, if i ∈ S then 0 else r i) := by
      rw [Finset.sum_div, ← show (∑ i, if i ∈ S then r i/2 else 0) = ∑ i ∈ S, r i/2 by
        rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← show (∑ i, if i ∈ U then (if i ∈ S then 0 else r i) else 0) =
          ∑ i ∈ U, if i ∈ S then 0 else r i by rw [Finset.sum_ite_mem, Finset.univ_inter],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [if_pos hi, ite_self, sub_zero]
        linarith [le_max_left (v i - p i) (0:ℝ), hpS i hi]
      by_cases hj : i ∈ U
      · have h := hu i hj
        rw [if_neg hi] at h
        rw [if_neg hi, if_pos hj, if_neg hi]
        linarith [le_max_right (v i - p i) (0:ℝ)]
      rw [if_neg hi, if_neg hj]
      linarith [hv i hi, le_max_right (v i - p i) (0:ℝ)]
    rw [sum_off] at hw
    linarith
  have hbest : payoff false v e ≤ payoff false v (a,q) := by
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨R,_,rfl⟩ | rfl | rfl
    · rw [ha]
      convert (show payoff false v ((fun i => if i ∈ R then (1:ℝ) else 0), ∑ i ∈ R,p i) ≤
          ∑ i, max (v i-p i) 0 from ?_) using 1
      · congr 2; funext i; by_cases hi : i ∈ R <;> simp [hi]
      rw [util R]
      exact Finset.sum_le_sum fun i _ => by split; exact le_max_left _ _; exact le_max_right _ _
    · simpa [payoff,dot] using h0
    · simpa [payoff,dot] using h1
  rw [← pe]
  refine le_trans ?_ ((be _ hentry).2 (le_antisymm (be _ hentry).1 hbest))
  change _ ≤ ∑ i ∈ T, p i
  rw [Finset.sum_ite_mem]
  have hsub : U ∩ S ⊆ T := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
    have h := hu i h1
    rw [if_pos h2] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hpS i h2, hr i]⟩
  exact le_trans (Finset.sum_le_sum (fun i hi => (hpS i (Finset.mem_inter.mp hi).2).ge))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp i)

private lemma rectangle_bound (F : Marginals ι) (hF : ProbabilityMarginals F)
    (L H : ι → Set ℝ) (hL : ∀ i, MeasurableSet (L i)) (hH : ∀ i, MeasurableSet (H i))
    (hpos : ∀ i, F i (L i) ≠ 0)
    (hh : ∀ i, 1 / 2 ≤ (F i).real (L i ∩ H i) / (F i).real (L i))
    (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (G : Values ι → ℝ≥0∞)
    (hG : ∀ (v : Values ι) (U : Finset ι), (∀ i, v i ∈ L i) → (∀ i ∈ U, v i ∈ H i) →
      ENNReal.ofReal (earned S r U) ≤ G v) :
    (∏ i, F i (L i)) * ENNReal.ofReal (∑ i ∈ S, r i) ≤ 8 * ∫⁻ v in Set.univ.pi L, G v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let a (i : ι) := (F i).real (L i ∩ H i) / (F i).real (L i)
  have hl (i : ι) : 0 < (F i).real (L i) := ENNReal.toReal_pos (hpos i) (measure_ne_top _ _)
  have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_trans (by norm_num) (hh i), (div_le_one (hl i)).mpr (measureReal_mono Set.inter_subset_left)⟩
  let C (U : Finset ι) (i : ι) := if i ∈ U then L i ∩ H i else L i \ H i
  let B (U : Finset ι) := Set.univ.pi (C U)
  have hm (U : Finset ι) : MeasurableSet (B U) := by
    refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
    unfold C; split; exact (hL i).inter (hH i); exact (hL i).diff (hH i)
  have hb {U : Finset ι} {v : Values ι} (h : v ∈ B U) (i : ι) :
      v i ∈ L i ∧ (i ∈ U ↔ v i ∈ H i) := by
    have hv := h i (Set.mem_univ i)
    by_cases hi : i ∈ U <;> simp [C,hi] at hv ⊢ <;> exact hv
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint B := by
    intro U _ V _ hne
    exact Set.disjoint_left.mpr fun v hu hv => hne (Finset.ext fun i =>
      (hb hu i).2.trans (hb hv i).2.symm)
  have hsub : (⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U) ⊆ Set.univ.pi L := by
    intro v hv i _
    obtain ⟨U,_,h⟩ := Set.mem_iUnion₂.mp hv
    exact (hb h i).1
  have hprob (U : Finset ι) : Measure.pi F (B U) = (∏ i, F i (L i)) * ENNReal.ofReal (wt a U) := by
    have he : (Measure.pi F).real (B U) = (∏ i, (F i).real (L i)) * wt a U := by
      unfold B
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hposi := hl i
      by_cases h : i ∈ U
      · simp only [C,if_pos h, ← measureReal_def, a]
        field_simp
      · simp only [C,if_neg h, ← measureReal_def,a,mul_sub,mul_one]
        have eq : (F i).real (L i) * ((F i).real (L i ∩ H i) / (F i).real (L i)) =
            (F i).real (L i ∩ H i) := by field_simp
        rw [eq]
        linarith [measureReal_inter_add_diff (μ := F i) (s := L i) (hH i)]
    have hp : (∏ i, (F i).real (L i)) = (∏ i, F i (L i)).toReal :=
      (ENNReal.toReal_prod _ _).symm
    rw [hp] at he
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi F) (B U)), ← measureReal_def, he,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by rw [← Measure.pi_pi]; exact measure_ne_top _ _)]
  have he := earned_mean S r hr a ha hh
  let A := ∏ i, F i (L i)
  calc
    _ ≤ A * ENNReal.ofReal (8 * cubeExpectation a (earned S r)) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
    _ = 8 * ∑ U, ENNReal.ofReal (earned S r U) * Measure.pi F (B U) := by
      rw [cube_eq, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
        ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (wt_nonneg ha U) (earned_nonneg S r hr U))]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [hprob, ENNReal.ofReal_mul (wt_nonneg ha U)]
      unfold A
      ac_rfl
    _ ≤ 8 * ∫⁻ v in ⋃ U ∈ (Finset.univ : Finset (Finset ι)), B U, G v ∂Measure.pi F := by
      rw [lintegral_biUnion_finset hd (fun U _ => hm U) G]
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun U _ => ?_
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hm U)] with v hv
      exact hG v U (fun i => (hb hv i).1) fun i hi => (hb hv i).2.mp hi
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) _

private def sideSet (S : Finset ι) (i : ι) : Set ℝ := if i ∈ S then Set.Ioi 0 else Set.Iio 0

private lemma sideMeas (S : Finset ι) (i : ι) : MeasurableSet (sideSet S i) := by
  unfold sideSet; split; exact measurableSet_Ioi; exact measurableSet_Iio

private lemma sign_eq (F : Marginals ι) (S : Finset ι) :
    signWeight F S = ∏ i, F i (sideSet S i) := by
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [sideSet,h]

private lemma sign_mem {v : Values ι} {S : Finset ι} (h : ∀ i, v i ∈ sideSet S i) (i : ι) :
    (i ∈ S → 0 < v i) ∧ (i ∉ S → v i < 0) := by
  constructor <;> intro hi <;> simpa [sideSet,hi] using h i

private lemma tail_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L H : Set ℝ}
    (hl : D L ≠ 0) (hh : MeasurableSet H)
    (h : (1/2 : ℝ≥0∞) ≤ conditionalLaw D L H) : 1/2 ≤ D.real (L ∩ H) / D.real L := by
  rw [conditionalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hh, Set.inter_comm] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hl) (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div] at ht
  norm_num at ht
  rw [measureReal_def, measureReal_def]
  simpa [div_eq_mul_inv, mul_comm] using ht

private lemma branch_finite {D : Measure ℝ} [IsProbabilityMeasure D] (h : FiniteMonopolyPrice D) :
    scalarRevenue D ≠ ∞ := by
  obtain ⟨p,_,he⟩ := h
  rw [he]; finiteness

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

private def posPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) true).toReal / 2
private def negPrice (F : Marginals ι) (i : ι) := (branchRevenue (F i) false).toReal / 2
private def earnPos (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (activation (posPrice F)) v)
private def earnNeg (F : Marginals ι) (v : Values ι) :=
  ENNReal.ofReal (menuPayment false (deactivation (negPrice F)) v)

private lemma side_pay (F : Marginals ι) (hf : ProbabilityMarginals F) (S : Finset ι)
    (hs : signWeight F S ≠ 0)
    (hp : ∀ i ∈ S, FiniteMonopolyPrice (positiveBranch (F i)) ∧ HalfTail (positiveBranch (F i)))
    (hn : ∀ i ∉ S, FiniteMonopolyPrice (negativeBranch (F i)) ∧ HalfTail (negativeBranch (F i))) :
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnPos F v ∂Measure.pi F ∨
    signWeight F S * phi F S ≤ 8 * ∫⁻ v in Set.univ.pi (sideSet S), earnNeg F v ∂Measure.pi F := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  have hL (i : ι) : F i (sideSet S i) ≠ 0 := by
    rw [sign_eq] at hs
    exact Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
  let R (i : ι) := if i ∈ S then branchRevenue (F i) true else branchRevenue (F i) false
  let r (i : ι) := (R i).toReal
  have hr (i : ι) : 0 ≤ r i := ENNReal.toReal_nonneg
  let mag (i : ι) (x : ℝ) := if i ∈ S then x else -x
  let H (i : ι) := {x | R i ≤ ENNReal.ofReal (mag i x)}
  have hm (i : ι) : MeasurableSet (H i) := by
    have hmag : Measurable (mag i) := by unfold mag; split_ifs <;> fun_prop
    exact measurableSet_le measurable_const hmag.ennreal_ofReal
  have ht (i : ι) : R i ≠ ∞ ∧ 1 / 2 ≤ (F i).real (sideSet S i ∩ H i) / (F i).real (sideSet S i) := by
    constructor
    · by_cases hi : i ∈ S
      · have : IsProbabilityMeasure (positiveBranch (F i)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        simpa [R,hi,branchRevenue] using branch_finite (hp i hi).1
      · have : IsProbabilityMeasure (conditionalLaw (F i) (Set.Iio 0)) := probability_cond
          (by simpa [sideSet,hi] using hL i)
        have : IsProbabilityMeasure (negativeBranch (F i)) := Measure.isProbabilityMeasure_map (by fun_prop)
        simpa [R,hi,branchRevenue] using branch_finite (hn i hi).1
    · apply tail_cond (hL i) (hm i)
      by_cases hi : i ∈ S
      · simpa [sideSet, H, R, mag, hi, branchRevenue, HalfTail, positiveBranch] using (hp i hi).2
      · have hb := (hn i hi).2
        unfold HalfTail at hb
        have hmeas : MeasurableSet {x | scalarRevenue (negativeBranch (F i)) ≤ ENNReal.ofReal x} :=
          measurableSet_le measurable_const measurable_id.ennreal_ofReal
        rw [show negativeBranch (F i) = Measure.map (fun x : ℝ => -x) (conditionalLaw (F i) (Set.Iio 0)) from rfl,
          Measure.map_apply (f := fun x : ℝ => -x) (by fun_prop)
            (show MeasurableSet {x | scalarRevenue (Measure.map (fun y : ℝ => -y) (conditionalLaw (F i) (Set.Iio 0))) ≤ ENNReal.ofReal x} from hmeas)] at hb
        simpa [sideSet,H,R,mag,hi,branchRevenue,negativeBranch,Set.preimage] using hb
  have hu (v : Values ι) (U : Finset ι) (hv : ∀ i, v i ∈ sideSet S i) (hu : ∀ i ∈ U, v i ∈ H i)
      (i : ι) (hi : i ∈ U) : r i ≤ mag i (v i) := by
    have hnn : 0 ≤ mag i (v i) := by
      unfold mag; split_ifs with h
      · exact ((sign_mem hv i).1 h).le
      · exact neg_nonneg.mpr ((sign_mem hv i).2 h).le
    exact ENNReal.toReal_le_of_le_ofReal hnn (hu i hi)
  have ha : aBar F S = ENNReal.ofReal (∑ i ∈ S, r i) := by
    rw [aBar, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,hi]
  have hb : bBar F S = ENNReal.ofReal (∑ i ∈ Sᶜ, r i) := by
    rw [bBar, Finset.compl_eq_univ_sdiff, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => by unfold r; rw [ENNReal.ofReal_toReal (ht i).1]; simp [R,(Finset.mem_sdiff.mp hi).2]
  rcases le_total (∑ i ∈ S,r i) (∑ i ∈ Sᶜ,r i) with h | h
  · left
    rw [phi, ha, hb, min_eq_left (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    refine ENNReal.ofReal_le_ofReal (collect_payment S U r (posPrice F) v hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg) (fun i hi => by simp [posPrice,r,R,hi])
      (by simpa [Finset.compl_eq_univ_sdiff] using h) (fun i hi => ((sign_mem hv i).2 hi).le) ?_)
    intro i hi
    by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi
  · right
    rw [phi, ha, hb, min_eq_right (ENNReal.ofReal_le_ofReal h), sign_eq]
    refine rectangle_bound F hf _ H (sideMeas _) hm hL (fun i => (ht i).2) _ r hr _ ?_
    intro v U hv hU
    rw [earnNeg, ← deact_payment]
    refine ENNReal.ofReal_le_ofReal (collect_payment Sᶜ U r (negPrice F) (-v) hr
      (fun _ => half_nonneg ENNReal.toReal_nonneg)
      (fun i hi => by simp [negPrice,r,R,Finset.mem_compl.mp hi])
      (by rw [← Finset.compl_eq_univ_sdiff, compl_compl]; exact h) ?_ ?_)
    · intro i hi
      exact neg_nonpos.mpr ((sign_mem hv i).1 (by simpa using hi)).le
    · intro i hi
      by_cases he : i ∈ S <;> simpa [he,mag] using hu v U hv hU i hi

private lemma earnPos_le (F : Marginals ι) :
    (∫⁻ v, earnPos F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_left (le_iSup_of_le (posPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma earnNeg_le (F : Marginals ι) :
    (∫⁻ v, earnNeg F v ∂Measure.pi F) ≤ sRevBoth (productLaw F) :=
  le_max_of_le_right (le_iSup_of_le (negPrice F)
    (le_iSup_of_le (fun _ => half_nonneg ENNReal.toReal_nonneg) le_rfl))

private lemma sign_sum_le (F : Marginals ι) (G : Values ι → ℝ≥0∞) :
    (∑ S : Finset ι, ∫⁻ v in Set.univ.pi (sideSet S), G v ∂Measure.pi F) ≤ ∫⁻ v, G v ∂Measure.pi F := by
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      (fun S => Set.univ.pi (sideSet S)) := by
    intro S _ T _ hne
    apply Set.disjoint_left.mpr
    intro v hs ht
    apply hne
    ext i
    have hx := sign_mem (v:=v) (S:=S) (fun i => hs i (Set.mem_univ _)) i
    have hy := sign_mem (v:=v) (S:=T) (fun i => ht i (Set.mem_univ _)) i
    exact ⟨fun hi => Classical.byContradiction fun he => (hx.1 hi).not_ge (hy.2 he).le,
      fun hi => Classical.byContradiction fun he => (hy.1 hi).not_ge (hx.2 he).le⟩
  rw [← lintegral_biUnion_finset hd (fun S _ => MeasurableSet.pi (Set.to_countable _)
    (fun i _ => sideMeas S i)) G]
  exact (lintegral_mono_set (Set.subset_univ _)).trans (by rw [Measure.restrict_univ])

theorem solution {Q : ℕ} (F : Marginals (Fin Q))
    (hF : BranchScope F) (hhalf : BranchHalfTail F) :
    signExpectation F (phi F) ≤ 16 * benchmark (productLaw F) := by
  rw [signExpectation, Finset.powerset_univ]
  calc
    _ ≤ ∑ S : Finset (Fin Q),
        ((8 * ∫⁻ v in Set.univ.pi (sideSet S), earnPos F v ∂Measure.pi F) +
        (8 * ∫⁻ v in Set.univ.pi (sideSet S), earnNeg F v ∂Measure.pi F)) := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hs : signWeight F S = 0
      · rw [hs, zero_mul]; exact bot_le
      have hl (i : Fin Q) : F i (sideSet S i) ≠ 0 := by
        rw [sign_eq] at hs
        exact Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
      have hp (i : Fin Q) (hi : i ∈ S) := (show F i (Set.Ioi 0) ≠ 0 by simpa [sideSet,hi] using hl i)
      have hn (i : Fin Q) (hi : i ∉ S) := (show F i (Set.Iio 0) ≠ 0 by simpa [sideSet,hi] using hl i)
      rcases side_pay F hF.1 S hs
        (fun i hi => ⟨(hF.2.2 i).1 (hp i hi), (hhalf i).1 (hp i hi)⟩)
        (fun i hi => ⟨(hF.2.2 i).2 (hn i hi), (hhalf i).2 (hn i hi)⟩) with h | h
      · exact le_add_right h
      · exact le_add_left h
    _ ≤ 8 * benchmark (productLaw F) + 8 * benchmark (productLaw F) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_right ((sign_sum_le F _).trans
        ((earnPos_le F).trans (le_max_left _ _))) _) (mul_le_mul_right ((sign_sum_le F _).trans
        ((earnNeg_le F).trans (le_max_left _ _))) _)
    _ = _ := by rw [← add_mul]; norm_num
