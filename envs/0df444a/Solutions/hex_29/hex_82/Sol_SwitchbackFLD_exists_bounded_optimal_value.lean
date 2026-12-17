-- Prove2me | solution 1 for SwitchbackFLD.exists_bounded_optimal_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:55:06.690177+00:00
-- url     : https://prove2.me/submissions/8919a7c8-4974-47cd-916a-94cb399b5370

import Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel
open SwitchbackFLD MeasureTheory ProbabilityTheory Filter Topology

private abbrev Val := (n : ℕ) → Hist n → ℝ
private theorem snoc_meas {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Hist n} {g : α → Entry} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Fin.snoc (α := fun _ => Entry) (f x) (g x)) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hg
  | cast j => simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp hf

private theorem ongoing_meas {n : ℕ} : MeasurableSet {h : Hist n | Ongoing h} := by
  have eq : {h : Hist n | Ongoing h} = ⋂ j, {h : Hist n | (h j).2 = false} := by ext; simp [Ongoing]
  rw [eq]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply j)) measurable_const

private theorem cont_meas {K n : ℕ} (S q : Fin (K+1) → ℝ) (δ γ : ℝ) (b : PostBelief)
    {J : Val} (hm : ∀ n, Measurable (J n)) :
    Measurable (fun h : Hist n => contValue S q δ γ b J h) := by
  letI := b.isMarkov n
  unfold contValue
  apply Measurable.const_mul
  apply Measurable.ite ongoing_meas
  · apply Measurable.add
    · apply Measurable.const_mul
      exact Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ((hm _).comp (snoc_meas measurable_id measurable_const)) _
    · apply Measurable.const_mul
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_kernel_prod_right
      apply Measurable.stronglyMeasurable
      exact (hm _).comp (snoc_meas measurable_fst ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  · apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_kernel_prod_right
    exact ((hm _).comp (snoc_meas measurable_fst measurable_snd)).stronglyMeasurable

private theorem snoc_int {n : ℕ} (h : Hist n) {μ : Measure Entry} [IsProbabilityMeasure μ]
    {f : Hist (n+1) → ℝ} {v : ℝ} (hm : Measurable f) (hb : ∀ z, |f z| ≤ v)
    {u : Entry → Entry} (hu : Measurable u) :
    Integrable (fun x => f (Fin.snoc (α := fun _ => Entry) h (u x))) μ :=
  (integrable_const v).mono' ((hm.comp (snoc_meas measurable_const hu)).aestronglyMeasurable)
    (ae_of_all _ fun x => hb _)

section
variable {K : ℕ} (S q : Fin (K+1) → ℝ) (δ γ : ℝ) (b : PostBelief)
private theorem cont_mono (hq : ∀ i, 0 ≤ q i) (hδ : δ ∈ Set.Icc 0 1) (hγ : 0 ≤ γ)
    {J L : Val} (hm : ∀ n, Measurable (J n)) (hl : ∀ n, Measurable (L n))
    {v w : ℝ} (hb : ∀ n h, |J n h| ≤ v) (hw : ∀ n h, |L n h| ≤ w)
    (hJL : ∀ n h, J n h ≤ L n h) {n : ℕ} (h : Hist n) :
    contValue S q δ γ b J h ≤ contValue S q δ γ b L h := by
  letI := b.isMarkov n
  have hi {u : Entry → Entry} (hu : Measurable u) :
      ∫ x, J _ (Fin.snoc (α := fun _ => Entry) h (u x)) ∂(b.κ n h) ≤
      ∫ x, L _ (Fin.snoc (α := fun _ => Entry) h (u x)) ∂(b.κ n h) :=
    integral_mono (snoc_int h (hm _) (hb _) hu) (snoc_int h (hl _) (hw _) hu) (fun _ => hJL _ _)
  unfold contValue
  apply mul_le_mul_of_nonneg_left _ hγ
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hJL _ _) (hq i)) (sub_nonneg.mpr hδ.2))
      (mul_le_mul_of_nonneg_left (hi (measurable_fst.prodMk measurable_const)) hδ.1)
  · exact hi measurable_id

private theorem cont_const (hs : ∑ i, q i = 1) (c : ℝ) {n : ℕ} (h : Hist n) :
    contValue S q δ γ b (fun _ _ => c) h = γ * c := by
  letI := b.isMarkov n
  simp [contValue, ← Finset.sum_mul, hs]
  intro _
  left
  ring

private noncomputable def step (v : ℝ) (J : Val) : Val
  | 0, _ => 0
  | n+1,h => max (v - ((h (Fin.last n)).1 : ℝ)) (contValue S q δ γ b J h)

private theorem step_meas (v : ℝ) {J : Val} (hm : ∀ n, Measurable (J n)) :
    ∀ n, Measurable (step S q δ γ b v J n)
  | 0 => measurable_const
  | n+1 => (measurable_const.sub (NNReal.continuous_coe.measurable.comp (measurable_fst.comp (measurable_pi_apply _)))).max
      (cont_meas S q δ γ b hm)

end

theorem solution {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (δ v γ : ℝ) (hδ : δ ∈ Set.Icc 0 1) (hv : 0 ≤ v) (hγ : γ ∈ Set.Icc 0 1) (b : PostBelief) :
    ∃ J, IsOptimalValue S q δ v γ b J ∧ ∀ n h, J n h ∈ Set.Icc 0 v := by
  let F := step S q δ γ b v
  let U (k : ℕ) : Val := F^[k] (fun _ _ => 0)
  have recU (k : ℕ) : U (k+1) = F (U k) := Function.iterate_succ_apply' .. 
  have hm (k : ℕ) : ∀ n, Measurable (U k n) := by
    induction k with
    | zero => exact fun _ => measurable_const
    | succ k ih => rw [recU]; exact step_meas S q δ γ b v ih
  have hb (k : ℕ) : ∀ n h, U k n h ∈ Set.Icc 0 v := by
    induction k with
    | zero => exact fun _ _ => ⟨le_rfl,hv⟩
    | succ k ih =>
      rw [recU]
      intro n h
      cases n with
      | zero => exact ⟨le_rfl,hv⟩
      | succ n =>
        have hab := fun n h => (abs_of_nonneg (ih n h).1).trans_le (ih n h).2
        have hlow := cont_mono S q δ γ b hq hδ hγ.1 (J := fun _ _ => 0) (fun _ => measurable_const) (hm k)
          (fun _ _ => (abs_zero : |(0:ℝ)| = 0).le) hab (fun n h => (ih n h).1) h
        have hhigh := cont_mono S q δ γ b hq hδ hγ.1 (L := fun _ _ => v) (hm k) (fun _ => measurable_const)
          hab (fun _ _ => (abs_of_nonneg hv).le) (fun n h => (ih n h).2) h
        rw [cont_const S q δ γ b hs] at hlow hhigh
        exact ⟨le_max_of_le_right (by simpa using hlow), max_le (sub_le_self _ (h _).1.2)
          (hhigh.trans (mul_le_of_le_one_left hv hγ.2))⟩
  have hab := fun k n h => (abs_of_nonneg (hb k n h).1).trans_le (hb k n h).2
  have hmono (n) (h : Hist n) : Monotone (fun k => U k n h) := by
    apply monotone_nat_of_le_succ
    intro k
    induction k generalizing n with
    | zero => exact (hb 1 n h).1
    | succ k ih =>
      rw [recU (k+1), recU k]
      cases n with
      | zero => rfl
      | succ n => apply max_le_max_left
                  simpa only [recU k] using (cont_mono S q δ γ b hq hδ hγ.1 (hm k) (hm (k+1))
                    (hab k) (hab (k+1)) ih h)
  let J : Val := fun n h => ⨆ k, U k n h
  have bdd (n) (h : Hist n) : BddAbove (Set.range fun k => U k n h) :=
    ⟨v, by rintro _ ⟨k,rfl⟩; exact (hb k n h).2⟩
  have hj (n) (h : Hist n) : J n h ∈ Set.Icc 0 v :=
    ⟨(hb 0 n h).1.trans (le_ciSup (bdd n h) 0), ciSup_le fun k => (hb k n h).2⟩
  have ht (n) (h : Hist n) : Tendsto (fun k => U k n h) atTop (𝓝 (J n h)) :=
    tendsto_atTop_ciSup (hmono n h) (bdd n h)
  refine ⟨J, ⟨fun n => Measurable.iSup (fun k => hm k n), ⟨v, fun n h => (abs_of_nonneg (hj n h).1).trans_le (hj n h).2⟩, ?_⟩, hj⟩
  intro n h
  letI := b.isMarkov (n+1)
  have hint {u : Entry → Entry} (hu : Measurable u) :
      Tendsto (fun k => ∫ x, U k _ (Fin.snoc (α := fun _ => Entry) h (u x)) ∂(b.κ _ h))
        atTop (𝓝 (∫ x, J _ (Fin.snoc (α := fun _ => Entry) h (u x)) ∂(b.κ _ h))) :=
    tendsto_integral_of_dominated_convergence (fun _ => v) (fun k =>
      ((hm k _).comp (snoc_meas measurable_const hu)).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun _ => hab k _ _) (ae_of_all _ fun _ => ht _ _)
  have hc : Tendsto (fun k => contValue S q δ γ b (U k) h) atTop (𝓝 (contValue S q δ γ b J h)) := by
    unfold contValue
    split_ifs with hh
    · exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
        tendsto_const_nhds.mul (ht _ _))).add (tendsto_const_nhds.mul (hint (measurable_fst.prodMk measurable_const))))
    · exact tendsto_const_nhds.mul (hint measurable_id)
  apply tendsto_nhds_unique ((ht _ h).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, recU, F, step] using tendsto_const_nhds.max hc
