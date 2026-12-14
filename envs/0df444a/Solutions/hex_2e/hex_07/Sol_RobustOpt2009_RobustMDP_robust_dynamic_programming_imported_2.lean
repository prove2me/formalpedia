-- Prove2me | solution 2 for RobustOpt2009.RobustMDP.robust_dynamic_programming_imported
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T09:09:23.555485+00:00
-- url     : https://prove2.me/submissions/d43be31e-91d3-4fa4-915e-beb19071137d

import Mathlib
import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

set_option autoImplicit false

namespace RobustOpt2009.RobustMDP
open Robust


namespace Work
open Robust

variable {n m N : ℕ}

/-- one forward step at stage `t` -/
noncomputable def step (u : Control n m N) (P : Transition n m N) (t : Fin N) (q : Fin n → ℝ) :
    Fin n → ℝ := fun j => ∑ i, q i * P t i (u t i) j

lemma dist_zero (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) :
    dist u P s q 0 = q := by simp [Robust.dist]

lemma dist_succ (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) (t : ℕ) :
    dist u P s q (t + 1) = if h : t < N then
      (if s ≤ t then step u P ⟨t, h⟩ (dist u P s q t) else q) else dist u P s q t := by
  rw [Robust.dist]; rfl

lemma dist_le (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) :
    ∀ t, t ≤ s → dist u P s q t = q := by
  intro t
  induction t with
  | zero => intro _; exact dist_zero u P s q
  | succ t ih =>
    intro ht
    rw [dist_succ]
    have : ¬ s ≤ t := by omega
    split_ifs <;> first | rfl | exact ih (by omega)

lemma dist_shift (u : Control n m N) (P : Transition n m N) (s : ℕ) (hs : s < N)
    (q : Fin n → ℝ) : ∀ t, s + 1 ≤ t →
      dist u P s q t = dist u P (s + 1) (step u P ⟨s, hs⟩ q) t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with h | h
    · -- t + 1 = s + 1
      have hts : t = s := by omega
      subst hts
      rw [dist_succ, dif_pos hs, if_pos le_rfl, dist_le u P t q t le_rfl,
        dist_le u P (t + 1) _ (t + 1) le_rfl]
    · rw [dist_succ, dist_succ, ih (by omega)]
      split_ifs with h1 h2 h3 <;> first | rfl | omega

lemma dist_linear (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) :
    ∀ t j, dist u P s q t j = ∑ i, q i * dist u P s (pointMass i) t j := by
  intro t
  induction t with
  | zero => intro j; simp [dist_zero, pointMass]
  | succ t ih =>
    intro j
    rw [dist_succ]
    simp_rw [dist_succ]
    split_ifs with h1 h2
    · simp only [step]
      simp_rw [ih, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · simp [pointMass]
    · exact ih j

/-- cost-to-go vector -/
noncomputable def J (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (i : Fin n) : ℝ := costFrom D u P s (pointMass i)

lemma ite_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (p : Prop) [Decidable p]
    (g : ι → κ → ℝ) :
    (if p then ∑ k, ∑ i, g i k else 0) = ∑ i, (if p then ∑ k, g i k else 0) := by
  split_ifs <;> simp [Finset.sum_comm (f := g)]

lemma cost_linear (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (q : Fin n → ℝ) : costFrom D u P s q = ∑ i, q i * J D u P s i := by
  unfold J costFrom
  simp_rw [dist_linear u P s q, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun k i => q i * (dist u P s (pointMass i) N k * D.terminal k))]
  simp_rw [ite_sum_swap]
  rw [Finset.sum_comm (f := fun (t : Fin N) i => if s ≤ t.val then
    ∑ k, q i * (dist u P s (pointMass i) t.val k * D.cost t k (u t k)) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Finset.mul_sum]

lemma cost_step (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (hs : s < N) (q : Fin n → ℝ) :
    costFrom D u P s q = (∑ k, q k * D.cost ⟨s, hs⟩ k (u ⟨s, hs⟩ k)) +
      costFrom D u P (s + 1) (step u P ⟨s, hs⟩ q) := by
  unfold costFrom
  rw [dist_shift u P s hs q N (by omega)]
  have hterm : ∀ t : Fin N,
      (if s ≤ t.val then ∑ k, dist u P s q t.val k * D.cost t k (u t k) else 0) =
        (if t = ⟨s, hs⟩ then ∑ k, q k * D.cost t k (u t k) else 0) +
        (if s + 1 ≤ t.val then
          ∑ k, dist u P (s + 1) (step u P ⟨s, hs⟩ q) t.val k * D.cost t k (u t k) else 0) := by
    intro t
    by_cases h1 : t = ⟨s, hs⟩
    · subst h1; simp [dist_le u P s q s le_rfl]
    · have hne : t.val ≠ s := fun e => h1 (Fin.ext e)
      by_cases h2 : s + 1 ≤ t.val
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add, dist_shift u P s hs q t.val h2]
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; simp
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

lemma J_succ (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (hs : s < N) (i : Fin n) :
    J D u P s i = D.cost ⟨s, hs⟩ i (u ⟨s, hs⟩ i) +
      ∑ j, P ⟨s, hs⟩ i (u ⟨s, hs⟩ i) j * J D u P (s + 1) j := by
  rw [J, cost_step D u P s hs, cost_linear D u P (s + 1)]
  congr 1
  · simp [pointMass]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [step, pointMass]

lemma J_ge (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (hs : N ≤ s) (i : Fin n) : J D u P s i = D.terminal i := by
  unfold J costFrom
  rw [Finset.sum_eq_zero (fun t _ => if_neg (by omega)), dist_le u P s _ N hs]
  simp [pointMass]

lemma rows_compact (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m) :
    IsCompact (M.rows t i a) :=
  (isCompact_stdSimplex (𝕜 := ℝ) (Fin n)).of_isClosed_subset (M.rows_closed t i a) (M.rows_simplex t i a)

lemma row_nonneg (M : Model n m N) {t : Fin N} {i : Fin n} {a : Fin m} {p : Fin n → ℝ}
    (hp : p ∈ M.rows t i a) (j : Fin n) : 0 ≤ p j :=
  (M.rows_simplex t i a hp).1 j

lemma lin_cont (v : Fin n → ℝ) : Continuous fun p : Fin n → ℝ => ∑ j, p j * v j := by
  fun_prop

lemma av_ge (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ)
    {p : Fin n → ℝ} (hp : p ∈ M.rows t i a) :
    M.cost t i a + ∑ j, p j * v j ≤ actionValue M t i a v := by
  unfold actionValue
  have hb := (rows_compact M t i a).bddAbove_image (lin_cont v).continuousOn
  linarith [le_csSup hb (Set.mem_image_of_mem _ hp)]

lemma av_attain (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ) :
    ∃ p ∈ M.rows t i a,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M.rows t i a) (∑ j, p j * v j) := by
  obtain ⟨p, hp, hmax⟩ := (rows_compact M t i a).exists_isMaxOn (M.rows_nonempty t i a)
    (lin_cont v).continuousOn
  refine ⟨p, hp, Set.mem_image_of_mem _ hp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmax hx

lemma av_eq_of_greatest (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ)
    {p : Fin n → ℝ}
    (hg : IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M.rows t i a) (∑ j, p j * v j)) :
    actionValue M t i a v = M.cost t i a + ∑ j, p j * v j := by
  unfold actionValue; rw [hg.csSup_eq]

lemma av_mono (M : Model n m N) (t : Fin N) (i : Fin n) (a : Fin m) {v w : Fin n → ℝ}
    (hvw : ∀ j, v j ≤ w j) : actionValue M t i a v ≤ actionValue M t i a w := by
  obtain ⟨p, hp, hg⟩ := av_attain M t i a v
  rw [av_eq_of_greatest M t i a v hg]
  refine le_trans ?_ (av_ge M t i a w hp)
  have : ∑ j, p j * v j ≤ ∑ j, p j * w j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvw j) (row_nonneg M hp j)
  linarith

lemma down_ind {Q : ℕ → Prop} (hN : ∀ t, N ≤ t → Q t) (hs : ∀ t, t < N → Q (t + 1) → Q t) :
    ∀ t, Q t := by
  intro t
  induction h : N - t generalizing t with
  | zero => exact hN t (by omega)
  | succ k ih => exact hs t (by omega) (ih (t + 1) (by omega))

lemma pv_lt (M : Model n m N) (u : Control n m N) (t : ℕ) (h : t < N) (i : Fin n) :
    policyValue M u t i = actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (policyValue M u (t + 1)) := by
  rw [policyValue, dif_pos h]

lemma pv_ge (M : Model n m N) (u : Control n m N) (t : ℕ) (h : N ≤ t) :
    policyValue M u t = M.terminal := by
  rw [policyValue, dif_neg (by omega)]

lemma rv_lt (M : Model n m N) (t : ℕ) (h : t < N) (i : Fin n) :
    robustValue M t i = ⨅ a : Fin m, actionValue M ⟨t, h⟩ i a (robustValue M (t + 1)) := by
  rw [robustValue, dif_pos h]

lemma rv_ge (M : Model n m N) (t : ℕ) (h : N ≤ t) : robustValue M t = M.terminal := by
  rw [robustValue, dif_neg (by omega)]

/-- F1: every nature choice costs at most the policy recursion -/
lemma J_le_pv (M : Model n m N) (u : Control n m N) (P : Nature M) :
    ∀ t i, J M.toData u P.val t i ≤ policyValue M u t i := by
  refine down_ind (N := N) (Q := fun t => ∀ i, J M.toData u P.val t i ≤ policyValue M u t i) ?_ ?_
  · intro t ht i; rw [J_ge _ _ _ t ht, pv_ge M u t ht]
  · intro t ht ih i
    rw [J_succ _ _ _ t ht, pv_lt M u t ht]
    refine le_trans ?_ (av_ge M _ i _ _ (P.2 ⟨t, ht⟩ i (u ⟨t, ht⟩ i)))
    have : ∑ j, P.val ⟨t, ht⟩ i (u ⟨t, ht⟩ i) j * J M.toData u P.val (t + 1) j ≤
        ∑ j, P.val ⟨t, ht⟩ i (u ⟨t, ht⟩ i) j * policyValue M u (t + 1) j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j)
        (row_nonneg M (P.2 ⟨t, ht⟩ i (u ⟨t, ht⟩ i)) j)
    exact add_le_add_right this _

/-- worst rows for a given continuation vector family -/
noncomputable def worstNature (M : Model n m N) (V : ℕ → Fin n → ℝ) : Nature M :=
  ⟨fun t i a => Classical.choose (av_attain M t i a (V (t.val + 1))),
   fun t i a => (Classical.choose_spec (av_attain M t i a (V (t.val + 1)))).1⟩

lemma worstNature_greatest (M : Model n m N) (V : ℕ → Fin n → ℝ) (t : Fin N) (i : Fin n)
    (a : Fin m) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * V (t.val + 1) j) '' M.rows t i a)
      (∑ j, (worstNature M V).val t i a j * V (t.val + 1) j) :=
  (Classical.choose_spec (av_attain M t i a (V (t.val + 1)))).2

/-- if nature plays rows greatest against `V`, and `V` satisfies the policy recursion, cost = V -/
lemma J_eq_of_worst (M : Model n m N) (u : Control n m N) (P : Nature M) (V : ℕ → Fin n → ℝ)
    (hV : ∀ t, N ≤ t → V t = M.terminal)
    (hVs : ∀ t (h : t < N) i, V t i = actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (V (t + 1)))
    (hP : ∀ (t : Fin N) i, IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * V (t.val + 1) j) ''
      M.rows t i (u t i)) (∑ j, P.val t i (u t i) j * V (t.val + 1) j)) :
    ∀ t i, J M.toData u P.val t i = V t i := by
  refine down_ind (N := N) (Q := fun t => ∀ i, J M.toData u P.val t i = V t i) ?_ ?_
  · intro t ht i; rw [J_ge _ _ _ t ht, hV t ht]
  · intro t ht ih i
    rw [J_succ _ _ _ t ht, hVs t ht i, av_eq_of_greatest M _ i _ _ (hP ⟨t, ht⟩ i)]
    simp only [ih]

/-- F2: the policy recursion is attained by one nature choice -/
lemma pv_attained (M : Model n m N) (u : Control n m N) :
    ∀ t i, J M.toData u (worstNature M (policyValue M u)).val t i = policyValue M u t i :=
  J_eq_of_worst M u _ _ (fun t ht => pv_ge M u t ht) (fun t h i => pv_lt M u t h i)
    (fun t i => worstNature_greatest M _ t i _)

/-- F3: the robust value is below every policy value -/
lemma rv_le_pv (M : Model n m N) (u : Control n m N) :
    ∀ t i, robustValue M t i ≤ policyValue M u t i := by
  refine down_ind (N := N) (Q := fun t => ∀ i, robustValue M t i ≤ policyValue M u t i) ?_ ?_
  · intro t ht i; rw [rv_ge M t ht, pv_ge M u t ht]
  · intro t ht ih i
    rw [rv_lt M t ht, pv_lt M u t ht]
    exact le_trans (ciInf_le (Finite.bddBelow_range _) (u ⟨t, ht⟩ i)) (av_mono M _ i _ ih)

/-- F4: a greedy control exists -/
lemma greedy_exists [Nonempty (Fin m)] (M : Model n m N) : ∃ u : Control n m N, Greedy M u := by
  refine ⟨fun t i => Classical.choose (exists_eq_ciInf_of_finite
    (f := fun a => actionValue M t i a (robustValue M (t.val + 1)))), ?_⟩
  intro t i a
  rw [Classical.choose_spec (exists_eq_ciInf_of_finite
    (f := fun a => actionValue M t i a (robustValue M (t.val + 1))))]
  exact ciInf_le (Finite.bddBelow_range _) a

lemma greedy_av [Nonempty (Fin m)] (M : Model n m N) (u : Control n m N) (hu : Greedy M u)
    (t : ℕ) (ht : t < N) (i : Fin n) :
    robustValue M t i = actionValue M ⟨t, ht⟩ i (u ⟨t, ht⟩ i) (robustValue M (t + 1)) := by
  rw [rv_lt M t ht]
  exact le_antisymm (ciInf_le (Finite.bddBelow_range _) _) (le_ciInf fun a => hu ⟨t, ht⟩ i a)

/-- F5: a greedy control has policy value equal to the robust value -/
lemma greedy_pv [Nonempty (Fin m)] (M : Model n m N) (u : Control n m N) (hu : Greedy M u) :
    ∀ t i, policyValue M u t i = robustValue M t i := by
  refine down_ind (N := N) (Q := fun t => ∀ i, policyValue M u t i = robustValue M t i) ?_ ?_
  · intro t ht i; rw [rv_ge M t ht, pv_ge M u t ht]
  · intro t ht ih i
    rw [pv_lt M u t ht, greedy_av M u hu t ht, funext ih]

lemma great_pm (M : Model n m N) (u : Control n m N) (t : ℕ) (i : Fin n) :
    IsGreatest (Set.range fun P : Nature M => costFrom M.toData u P.val t (pointMass i))
      (policyValue M u t i) := by
  refine ⟨⟨worstNature M (policyValue M u), pv_attained M u t i⟩, ?_⟩
  rintro _ ⟨P, rfl⟩
  exact J_le_pv M u P t i

lemma great_q (M : Model n m N) (u : Control n m N) (q : Fin n → ℝ)
    (hq : q ∈ stdSimplex ℝ (Fin n)) :
    IsGreatest (Set.range fun P : Nature M => costFrom M.toData u P.val 0 q)
      (∑ i, q i * policyValue M u 0 i) := by
  refine ⟨⟨worstNature M (policyValue M u), ?_⟩, ?_⟩
  · simp only [cost_linear, pv_attained M u 0]
  · rintro _ ⟨P, rfl⟩
    simp only [cost_linear]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (J_le_pv M u P 0 i) (hq.1 i)

lemma wc_pm (M : Model n m N) (u : Control n m N) (t : ℕ) (i : Fin n) :
    worstCost M u t (pointMass i) = policyValue M u t i :=
  (great_pm M u t i).csSup_eq

lemma wc_q (M : Model n m N) (u : Control n m N) (q : Fin n → ℝ)
    (hq : q ∈ stdSimplex ℝ (Fin n)) :
    worstCost M u 0 q = ∑ i, q i * policyValue M u 0 i :=
  (great_q M u q hq).csSup_eq

end Work

end RobustOpt2009.RobustMDP

open RobustOpt2009.RobustMDP RobustOpt2009.RobustMDP.Work

theorem solution {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (M : Robust.Model n m N) (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
      IsLeast (Set.range fun u : Robust.Control n m N =>
        Robust.worstCost M u t (Robust.pointMass i)) (Robust.robustValue M t i)) ∧
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q)
      (∑ i, q i * Robust.robustValue M 0 i) ∧
    (∃ u : Robust.Control n m N, Robust.Greedy M u) ∧
    (∃ P : Robust.Nature M, Robust.WorstRows M P) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        Robust.worstCost M u t (Robust.pointMass i) = Robust.robustValue M t i) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.robustValue M 0 i)) ∧
    (∀ (u : Robust.Control n m N) (P : Robust.Nature M),
      Robust.Greedy M u → Robust.WorstRows M P →
      Robust.costFrom M.toData u P.val 0 q = ∑ i, q i * Robust.robustValue M 0 i) ∧
    (∀ u : Robust.Control n m N,
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        IsGreatest (Set.range fun P : Robust.Nature M =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i)) (Robust.policyValue M u t i)) ∧
      IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val 0 q)
        (∑ i, q i * Robust.policyValue M u 0 i)) := by
  obtain ⟨ug, hug⟩ := greedy_exists M
  have hpg := greedy_pv M ug hug
  refine ⟨?_, ?_, ⟨ug, hug⟩, ⟨worstNature M (Robust.robustValue M), ?_⟩, ?_, ?_, ?_⟩
  · intro t _ i
    refine ⟨⟨ug, by simp only [wc_pm, hpg]⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [wc_pm]
    exact rv_le_pv M u t i
  · refine ⟨⟨ug, by simp only [wc_q M ug q hq, hpg]⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [wc_q M u q hq]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rv_le_pv M u 0 i) (hq.1 i)
  · intro t i a
    exact worstNature_greatest M (Robust.robustValue M) t i a
  · intro u hu
    refine ⟨fun t _ i => by rw [wc_pm, greedy_pv M u hu], ?_⟩
    have := great_q M u q hq
    simp only [greedy_pv M u hu] at this
    exact this
  · intro u P hu hP
    rw [cost_linear]
    have := J_eq_of_worst M u P (Robust.robustValue M) (fun t ht => rv_ge M t ht)
      (fun t h i => greedy_av M u hu t h i) (fun t i => hP t i (u t i))
    simp only [this]
  · intro u
    exact ⟨fun t _ i => great_pm M u t i, great_q M u q hq⟩
