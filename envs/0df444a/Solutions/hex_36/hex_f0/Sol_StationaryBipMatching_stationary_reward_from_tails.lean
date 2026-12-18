-- Prove2me | solution 1 for StationaryBipMatching.stationary_reward_from_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:43:02.501486+00:00
-- url     : https://prove2.me/submissions/b28dd4b7-1907-4cbc-8a32-35751abebfb4

import Theorems.hex_2d.hex_32.Thm_StationaryBipMatching_proposal_tail_fixed_state

open StationaryBipMatching MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

private lemma sample_meas (l : List ℝ) (F : Finset ℕ → ℝ) :
    Measurable fun u => F (pivotalSample l u) := by
  let endF (s : PSState) (u : ℕ → ℝ) := F (match s.pivot with
    | none => s.chosen
    | some (i,a) => if u l.length < a then insert i s.chosen else s.chosen)
  have finish (s) : Measurable (endF s) := by
    unfold endF
    cases hs : s.pivot with
    | none => simpa using (measurable_const (a := F s.chosen) : Measurable (fun _ : ℕ → ℝ => F s.chosen))
    | some z =>
      rcases z with ⟨i,a⟩
      simp only [apply_ite F]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) measurable_const measurable_const
  have branch (L : List (ℝ × ℕ)) (a b : PSState) (i : ℕ) (t : ℝ)
      (K : PSState → (ℕ → ℝ) → ℝ) (ha : Measurable (K a)) (hb : Measurable (K b)) :
      Measurable (fun u => K (if u i < t then a else b) u) := by
    have e : (fun u => K (if u i < t then a else b) u) =
        fun u => if u i < t then K a u else K b u := by funext u; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) ha hb
  have fold (L : List (ℝ × ℕ)) (s : PSState) : Measurable fun u : ℕ → ℝ =>
      endF (L.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u := by
    induction L generalizing s with
    | nil => exact finish s
    | cons hd tl ih =>
      let K := fun (s : PSState) (u : ℕ → ℝ) => endF (tl.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u
      change Measurable fun u => K (psStep s hd.2 hd.1 (u hd.2)) u
      unfold psStep
      cases hs : s.pivot with
      | none => exact ih _
      | some z =>
        rcases z with ⟨i,a⟩
        by_cases hv : a+hd.1 ≤ 1 <;> simp only [hv,if_true,if_false] <;> exact branch tl _ _ _ _ K (ih _) (ih _)
  exact fold l.zipIdx ⟨none,∅⟩

private lemma reward_meas {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (j : Fin k) (q : Fin m → ℕ) : Measurable (M.proposalReward p j q) := by
  let L := M.proposalOrder j (countList q)
  let choose := fun S : Finset ℕ => if h : S.Nonempty then L[S.min' h]? else none
  let F := fun S : Finset ℕ => match choose S with
    | some a => M.reward a.2 j | none => 0
  exact sample_meas _ F

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k)
    (p : Fin m → Fin k → ℝ) (R : Fin m → ℝ≥0) (j : Fin k) (a : ℝ)
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x.edge i j) (hp : ∀ i l, 0 ≤ p i l ∧ p i l ≤ 1)
    (htail : ∀ w : ℝ, 0 < w →
      a * ((∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x.edge i j) / M.onRate j) ≤
        ∫ n : Fin m → ℕ, min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * (n i : ℝ))
          ∂(Measure.pi fun i => poissonMeasure (R i))) :
    ENNReal.ofReal (a * M.lpGainSet x {j}) ≤ ENNReal.ofReal (M.onRate j) *
      ∑' q : Fin m → ℕ, ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain p j q := by
  classical
  let π := fun q : Fin m → ℕ => ∏ i, (poissonMeasure (R i)).real {q i}
  let T := fun q (w : ℝ) => uniformLaw {u | w ≤ M.proposalReward p j q u}
  have hT (q) : Measurable (T q) := Antitone.measurable (fun _ _ hab => measure_mono fun _ hu => hab.trans hu)
  have hG (q) : M.proposalGain p j q = ∫⁻ w in Ioi 0, T q w := by
    apply lintegral_eq_lintegral_meas_le
    · apply Filter.Eventually.of_forall; intro u
      unfold Market.proposalReward
      split <;> first | exact M.reward_nonneg _ _ | rfl
    · exact (reward_meas ..).aemeasurable
  let f (i : Fin m) := (Iic (M.reward i j)).indicator (fun _ : ℝ => ENNReal.ofReal (a * x.edge i j))
  have hf (i) : Measurable (f i) := measurable_const.indicator measurableSet_Iic
  have intf (i) : ∫⁻ w in Ioi 0, f i w = ENNReal.ofReal (a * (M.reward i j * x.edge i j)) := by
    rw [show f i = _ from rfl,setLIntegral_indicator measurableSet_Iic,Set.inter_comm,Set.Ioi_inter_Iic,
      setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (mul_nonneg ha (hx i))]
    congr 1; ring
  let μ := Measure.pi fun i => poissonMeasure (R i)
  let F := fun (w : ℝ) (q : Fin m → ℕ) => min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * (q i : ℝ))
  have tail (w : ℝ) (hw : 0 < w) : ∑' q, ENNReal.ofReal (π q) * T q w =
      ENNReal.ofReal (∫ q, F w q ∂μ) := by
    have hnn (q) : 0 ≤ F w q := le_min zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hp i j).1 (Nat.cast_nonneg _))
    have hi : Integrable (F w) μ := (integrable_const (μ := μ) (1:ℝ)).mono'
      Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (hnn q)]; exact min_le_left ..)
    have hm (q) : ENNReal.ofReal (π q) = μ {q} := by
      simp [π,μ,measureReal_def,← ENNReal.toReal_prod]
      exact ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn),lintegral_countable']
    apply tsum_congr; intro q
    rw [hm,show T q w = _ from proposal_tail_fixed_state M p hp j q w hw]
    exact mul_comm .. 
  have hl (w) (hw : 0<w) : ∑ i, f i w ≤ ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (π q) * T q w := by
    rw [tail w hw,
      ← ENNReal.ofReal_mul (M.onRate_pos j).le]
    simp only [f,indicator_apply,mem_Iic,← Finset.sum_filter]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ha (hx i)),← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left (htail w hw) (M.onRate_pos j).le
    have heq (b : ℝ) : M.onRate j * (a * (b / M.onRate j)) = a * b := by field_simp [(M.onRate_pos j).ne']
    rw [heq] at H
    exact H
  calc
    _ = ∫⁻ w in Ioi 0, ∑ i, f i w := by
      rw [lintegral_finsetSum _ (fun i _ => hf i)]
      simp_rw [intf]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ha (mul_nonneg (M.reward_nonneg i j) (hx i))),← Finset.mul_sum]
      simp [Market.lpGainSet]
    _ ≤ ∫⁻ w in Ioi 0, ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (π q) * T q w :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun w hw => hl w hw))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum]
      · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hG]
        rfl
      · intro q; exact (measurable_const.mul (hT q)).aemeasurable
