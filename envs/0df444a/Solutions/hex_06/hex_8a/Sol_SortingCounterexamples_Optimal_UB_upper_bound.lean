-- Prove2me | solution 1 for SortingCounterexamples.Optimal.UB.upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:29.727844+00:00
-- url     : https://prove2.me/submissions/b08d95ca-627b-40be-8298-b471b262d896

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol
import Theorems.hex_4a.hex_67.Thm_SortingCounterexamples_Optimal_lemma_4_3
import Theorems.hex_23.hex_3a.Thm_SortingCounterexamples_Optimal_lemma_4_4
import Theorems.hex_bc.hex_a2.Thm_SortingCounterexamples_Optimal_UB_cell_volume

open MeasureTheory
open scoped ENNReal

namespace F5Aux
open SortingCounterexamples.Optimal

theorem weightAfter_append {n : ℕ} (γ : ℝ) (h : Transcript n) (e : Ranking n × ItemPair n) :
    weightAfter γ (h ++ [e]) = fun x => weightAfter γ h x * Real.exp (-loss γ e.1 e.2 x) := by
  simp [weightAfter, List.foldl_append]

theorem foldl_eq {n : ℕ} (γ : ℝ) (h : Transcript n) (w0 : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    h.foldl (fun w e => fun x => w x * Real.exp (-loss γ e.1 e.2 x)) w0 x
      = w0 x * Real.exp (-(h.map (fun e => loss γ e.1 e.2 x)).sum) := by
  induction h generalizing w0 with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, neg_add, Real.exp_add]
    ring

theorem weightAfter_eq {n : ℕ} (γ : ℝ) (h : Transcript n) (x : Fin n → ℝ) :
    weightAfter γ h x = Real.exp (-(h.map (fun e => loss γ e.1 e.2 x)).sum) := by
  unfold weightAfter; rw [foldl_eq]; simp

theorem weightAfter_pos {n : ℕ} (γ : ℝ) (h : Transcript n) (x : Fin n → ℝ) :
    0 < weightAfter γ h x := by rw [weightAfter_eq]; exact Real.exp_pos _

theorem loss_nonneg {n : ℕ} (γ : ℝ) (π : Ranking n) (s : ItemPair n) (x : Fin n → ℝ) :
    0 ≤ loss γ π s x := le_max_right _ _

theorem continuous_gap {n : ℕ} (π : Ranking n) (s : ItemPair n) : Continuous (gap π s) := by
  unfold gap
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  by_cases hc : π.Before i j
  · simp only [hc, if_true]; fun_prop
  · simp only [hc, if_false]; fun_prop

theorem continuous_loss {n : ℕ} (γ : ℝ) (π : Ranking n) (s : ItemPair n) :
    Continuous (loss γ π s) := by
  unfold loss
  exact (continuous_const.add (continuous_const.mul (continuous_gap π s))).max continuous_const

theorem continuous_lsum {n : ℕ} (γ : ℝ) (h : Transcript n) :
    Continuous (fun x => (h.map (fun e => loss γ e.1 e.2 x)).sum) := by
  induction h with
  | nil => simp; exact continuous_const
  | cons e t ih => simp only [List.map_cons, List.sum_cons]; exact (continuous_loss γ _ _).add ih

theorem continuous_weightAfter {n : ℕ} (γ : ℝ) (h : Transcript n) :
    Continuous (weightAfter γ h) := by
  have : weightAfter γ h = fun x => Real.exp (-(h.map (fun e => loss γ e.1 e.2 x)).sum) := by
    funext x; exact weightAfter_eq γ h x
  rw [this]; exact (continuous_lsum γ h).neg.rexp

theorem weightAfter_le_one {n : ℕ} (γ : ℝ) (h : Transcript n) (x : Fin n → ℝ) :
    weightAfter γ h x ≤ 1 := by
  rw [weightAfter_eq, Real.exp_le_one_iff, neg_nonpos]
  apply List.sum_nonneg
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨e, -, rfl⟩ := hy
  exact loss_nonneg _ _ _ _

theorem mass_nonneg {n : ℕ} (γ : ℝ) (h : Transcript n) : 0 ≤ mass (weightAfter γ h) := by
  unfold mass
  exact integral_nonneg (fun x => (weightAfter_pos γ h x).le)

theorem mass_nil {n : ℕ} (γ : ℝ) : mass (weightAfter γ ([] : Transcript n)) = 1 := by
  unfold mass cube
  simp only [weightAfter, List.foldl_nil, integral_const, smul_eq_mul, mul_one]
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc_pi]
  simp

theorem run_length {n : ℕ} (L : DetLearner n) (O : Oracle n) :
    ∀ t (h : Transcript n), run L O t = some h → h.length = t := by
  intro t
  induction t with
  | zero => intro h hh; simp [run] at hh; subst hh; rfl
  | succ t ih =>
    intro h hh
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hh
    obtain ⟨h0, h0e, s, -, rfl⟩ := hh
    simp [ih h0 h0e]

theorem run_succ {n : ℕ} (L : DetLearner n) (O : Oracle n) (t : ℕ) (h : Transcript n)
    (hh : run L O (t + 1) = some h) :
    ∃ h0 s, run L O t = some h0 ∧ O h0 (L h0) = some s ∧ h = h0 ++ [(L h0, s)] := by
  simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hh
  obtain ⟨h0, h0e, s, hs, rfl⟩ := hh
  exact ⟨h0, s, h0e, hs, rfl⟩

theorem mass_run {n : ℕ} (γ : ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ (h : Transcript n) (π : Ranking n) (s : ItemPair n),
      SortsCoords (barycenter (weightAfter γ h)) π →
      mass (weightAfter γ (h ++ [(π, s)])) ≤ ρ * mass (weightAfter γ h))
    (O : Oracle n) : ∀ t (h : Transcript n), run (mwLearner γ) O t = some h →
      mass (weightAfter γ h) ≤ ρ ^ t := by
  intro t
  induction t with
  | zero => intro h hh; simp [run] at hh; subst hh; rw [mass_nil]; simp
  | succ t ih =>
    intro h hh
    obtain ⟨h0, s, h0e, -, rfl⟩ := run_succ _ _ t h hh
    have h1 := hρ h0 (mwLearner γ h0) s (Tuple.monotone_sort _)
    calc mass (weightAfter γ (h0 ++ [(mwLearner γ h0, s)])) ≤ ρ * mass (weightAfter γ h0) := h1
      _ ≤ ρ * ρ ^ t := mul_le_mul_of_nonneg_left (ih h0 h0e) hρ0
      _ = ρ ^ (t + 1) := by ring

theorem lieCount_cons_t {n : ℕ} (σ : Ranking n) (e : Ranking n × ItemPair n) (h : Transcript n)
    (ht : Truthful e.1 σ e.2) : lieCount σ (e :: h) = lieCount σ h := by
  unfold lieCount
  rw [List.countP_cons]
  simp [ht]

theorem lieCount_cons_f {n : ℕ} (σ : Ranking n) (e : Ranking n × ItemPair n) (h : Transcript n)
    (ht : ¬ Truthful e.1 σ e.2) : lieCount σ (e :: h) = lieCount σ h + 1 := by
  unfold lieCount
  rw [List.countP_cons]
  simp [ht]

theorem cell_sub_cube {n : ℕ} (σ : Ranking n) : cell σ ⊆ cube n := by
  intro x hx
  exact ⟨fun i => (hx.1 i).1.le, fun i => (hx.1 i).2.le⟩

theorem integrableOn_cube_of_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube n) := hf.continuousOn.integrableOn_compact isCompact_Icc

theorem integrable_cellUniform {n : ℕ} (σ : Ranking n) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (cellUniform σ) := by
  have hv := UB.cell_volume σ
  unfold cellUniform ProbabilityTheory.cond
  apply Integrable.smul_measure
  · exact (integrableOn_cube_of_continuous hf).mono_set (cell_sub_cube σ)
  · rw [hv, inv_inv]; exact ENNReal.natCast_ne_top _

theorem cellUniform_prob {n : ℕ} (σ : Ranking n) : IsProbabilityMeasure (cellUniform σ) := by
  have hv := UB.cell_volume σ
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [hv]; simp
  · rw [hv]; simp [Nat.factorial_ne_zero]

theorem integral_loss_le_t {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (σ : Ranking n) (e : Ranking n × ItemPair n)
    (ht : Truthful e.1 σ e.2) : ∫ x, loss γ e.1 e.2 x ∂(cellUniform σ) ≤ 1 / γ := by
  have h44 := lemma_4_4 γ hγ σ e.1 e.2
  have hint := integrable_cellUniform σ (continuous_loss γ e.1 e.2)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (loss_nonneg γ e.1 e.2))
    hint.aestronglyMeasurable]
  have hpos : (0:ℝ) ≤ 1 / γ := by positivity
  calc _ ≤ (ENNReal.ofReal (1 / γ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (h44.1 ht)
    _ = 1 / γ := ENNReal.toReal_ofReal hpos

theorem integral_loss_le_f {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (σ : Ranking n) (e : Ranking n × ItemPair n)
    (ht : ¬ Truthful e.1 σ e.2) : ∫ x, loss γ e.1 e.2 x ∂(cellUniform σ) ≤ 1 + γ * n := by
  have h44 := lemma_4_4 γ hγ σ e.1 e.2
  have hint := integrable_cellUniform σ (continuous_loss γ e.1 e.2)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (loss_nonneg γ e.1 e.2))
    hint.aestronglyMeasurable]
  have hpos2 : (0:ℝ) ≤ 1 + γ * n := by positivity
  calc _ ≤ (ENNReal.ofReal (1 + γ * n)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (h44.2 ht)
    _ = 1 + γ * n := ENNReal.toReal_ofReal hpos2

theorem integral_lsum_le {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (σ : Ranking n) (h : Transcript n) :
    ∫ x, (h.map (fun e => loss γ e.1 e.2 x)).sum ∂(cellUniform σ) ≤
      h.length / γ + lieCount σ h * (1 + γ * n) := by
  induction h with
  | nil => simp [lieCount]
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (integrable_cellUniform σ (continuous_loss γ e.1 e.2))
      (integrable_cellUniform σ (continuous_lsum γ t))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hγ' : (t.length + 1 : ℝ) / γ = t.length / γ + 1 / γ := by ring
    rw [hγ']
    have hp : (0:ℝ) ≤ 1 / γ := by positivity
    by_cases ht : Truthful e.1 σ e.2
    · rw [lieCount_cons_t σ e t ht]
      have := integral_loss_le_t γ hγ σ e ht
      linarith
    · rw [lieCount_cons_f σ e t ht]
      have := integral_loss_le_f γ hγ σ e ht
      push_cast
      nlinarith

theorem cell_mass_lower {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (σ : Ranking n) (h : Transcript n) :
    (volume (cell σ)).toReal * Real.exp (-(h.length / γ + lieCount σ h * (1 + γ * n))) ≤
      mass (weightAfter γ h) := by
  set B := h.length / γ + lieCount σ h * (1 + γ * n)
  have := cellUniform_prob σ
  have hv := UB.cell_volume σ
  have hv0 : volume (cell σ) ≠ 0 := by rw [hv]; simp
  have hvt : volume (cell σ) ≠ ⊤ := by rw [hv]; simp [Nat.factorial_ne_zero]
  set S := fun x => (h.map (fun e => loss γ e.1 e.2 x)).sum
  have hS : Integrable S (cellUniform σ) := integrable_cellUniform σ (continuous_lsum γ h)
  have hw : Integrable (weightAfter γ h) (cellUniform σ) :=
    integrable_cellUniform σ (continuous_weightAfter γ h)
  -- Jensen via tangent line
  have hJ : Real.exp (-B) ≤ ∫ x, weightAfter γ h x ∂(cellUniform σ) := by
    have hpt : ∀ x, Real.exp (-B) * (1 + B - S x) ≤ weightAfter γ h x := by
      intro x
      rw [weightAfter_eq]
      have h1 := Real.add_one_le_exp (B - S x)
      have : Real.exp (-S x) = Real.exp (-B) * Real.exp (B - S x) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have := Real.exp_pos (-B)
      nlinarith
    have hI : Integrable (fun x => Real.exp (-B) * (1 + B - S x)) (cellUniform σ) :=
      ((integrable_const (1 + B)).sub hS).const_mul _
    have hm := integral_mono hI hw hpt
    have hcalc : ∫ x, Real.exp (-B) * (1 + B - S x) ∂(cellUniform σ)
        = Real.exp (-B) * ((1 + B) - ∫ x, S x ∂(cellUniform σ)) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hS, integral_const]
      simp
    rw [hcalc] at hm
    have := integral_lsum_le γ hγ σ h
    have := Real.exp_pos (-B)
    nlinarith
  -- relate to the set integral over the cell
  have hset : ∫ x, weightAfter γ h x ∂(cellUniform σ) =
      ((volume (cell σ)).toReal)⁻¹ * ∫ x in cell σ, weightAfter γ h x := by
    unfold cellUniform ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hmono : ∫ x in cell σ, weightAfter γ h x ≤ mass (weightAfter γ h) := by
    unfold mass
    apply setIntegral_mono_set (integrableOn_cube_of_continuous (continuous_weightAfter γ h))
    · exact Filter.Eventually.of_forall (fun x => (weightAfter_pos γ h x).le)
    · exact Filter.Eventually.of_forall (cell_sub_cube σ)
  have hvpos : 0 < (volume (cell σ)).toReal := ENNReal.toReal_pos hv0 hvt
  rw [hset] at hJ
  calc (volume (cell σ)).toReal * Real.exp (-B)
      ≤ (volume (cell σ)).toReal * (((volume (cell σ)).toReal)⁻¹ * ∫ x in cell σ, weightAfter γ h x) :=
        mul_le_mul_of_nonneg_left hJ hvpos.le
    _ = ∫ x in cell σ, weightAfter γ h x := by field_simp
    _ ≤ _ := hmono

end F5Aux

namespace F5Aux
open SortingCounterexamples.Optimal

theorem length_bound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (σ : Ranking n) (O : Oracle n)
    (ρ : ℝ) (hρh : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) (γ : ℝ) (hγ : γ = 2 / (-Real.log ρ))
    (hρ : ∀ (h : Transcript n) (π : Ranking n) (s : ItemPair n),
      SortsCoords (barycenter (weightAfter γ h)) π →
      mass (weightAfter γ (h ++ [(π, s)])) ≤ ρ * mass (weightAfter γ h))
    (hadm : RunAdmissible (mwLearner γ) O σ k) (t : ℕ) (h : Transcript n)
    (hh : run (mwLearner γ) O t = some h) :
    (t : ℝ) ≤ (2 / (-Real.log ρ)) * (1 + 2 / (-Real.log ρ)) * rate n k := by
  set α := -Real.log ρ with hα
  have hρpos : 0 < ρ := by linarith
  have hαpos : 0 < α := by rw [hα, neg_pos]; exact Real.log_neg hρpos hρ1
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hlen := run_length _ _ t h hh
  have hlie : (lieCount σ h : ℝ) ≤ k := by exact_mod_cast hadm t h hh
  have hup := mass_run γ ρ hρpos.le hρ O t h hh
  have hlow := cell_mass_lower γ hγpos σ h
  rw [UB.cell_volume σ, hlen] at hlow
  have hnf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hvol : (((n.factorial : ℝ≥0∞))⁻¹).toReal = Real.exp (-Real.log n.factorial) := by
    rw [ENNReal.toReal_inv, Real.exp_neg, Real.exp_log hnf]; simp
  rw [hvol, ← Real.exp_add] at hlow
  have hρt : ρ ^ t = Real.exp (-(α * t)) := by
    rw [hα, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρpos]
  have hfin := le_trans hlow hup
  rw [hρt, Real.exp_le_exp] at hfin
  -- log n! ≤ n log n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogf : Real.log n.factorial ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log hnf
    exact_mod_cast Nat.factorial_le_pow n
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hγα : γ * α = 2 := by rw [hγ]; field_simp
  have htγ : (t:ℝ) / γ = α * t / 2 := by
    rw [div_eq_div_iff hγpos.ne' (by norm_num)]; nlinarith
  rw [htγ] at hfin
  have hk : (0:ℝ) ≤ k := by positivity
  have hlie' : (lieCount σ h : ℝ) * (1 + γ * n) ≤ k * (1 + γ * n) :=
    mul_le_mul_of_nonneg_right hlie (by positivity)
  -- α t / 2 ≤ n log n + k (1 + γ n)
  have key : α * t / 2 ≤ n * Real.log n + k * (1 + γ * n) := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnk : (k:ℝ) ≤ n * k := by nlinarith
  unfold rate
  have hγ2 : γ = 2 / α := hγ
  rw [← hγ2]
  have ht0 : (0:ℝ) ≤ t := by positivity
  -- t ≤ (2/α) (n log n + k + γ n k) ≤ γ (1+γ) (n log n + n k)
  have h1 : (t:ℝ) ≤ γ * (n * Real.log n + k * (1 + γ * n)) := by
    have : (t:ℝ) = γ * (α * t / 2) := by nlinarith
    rw [this]; exact mul_le_mul_of_nonneg_left key hγpos.le
  have h2 : n * Real.log n + k * (1 + γ * n) ≤ (1 + γ) * (n * Real.log n + n * k) := by
    have : 0 ≤ γ * (n * Real.log n) := by positivity
    nlinarith
  calc (t:ℝ) ≤ γ * (n * Real.log n + k * (1 + γ * n)) := h1
    _ ≤ γ * ((1 + γ) * (n * Real.log n + n * k)) := mul_le_mul_of_nonneg_left h2 hγpos.le
    _ = _ := by ring

end F5Aux

open SortingCounterexamples.Optimal

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ A : (n : ℕ) → DetLearner n, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      ∀ (σ : Ranking n) (O : Oracle n), RunAdmissible (A n) O σ k →
        ((queries (A n) O : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (C * rate n k) := by
  obtain ⟨ρ0, hρ01, H⟩ := lemma_4_3
  set ρ := max ρ0 (1 / 2) with hρdef
  have hρh : 1 / 2 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt hρ01 (by norm_num)
  have hαpos : 0 < -Real.log ρ := by rw [neg_pos]; exact Real.log_neg (by linarith) hρ1
  set γ := 2 / (-Real.log ρ) with hγ
  have hγpos : 0 < γ := by positivity
  set K := (2 / (-Real.log ρ)) * (1 + 2 / (-Real.log ρ)) with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K + 1, by linarith, fun n => mwLearner γ, ?_⟩
  intro n hn k σ O hadm
  have hρ : ∀ (h : Transcript n) (π : Ranking n) (s : ItemPair n),
      SortsCoords (barycenter (weightAfter γ h)) π →
      mass (weightAfter γ (h ++ [(π, s)])) ≤ ρ * mass (weightAfter γ h) := by
    intro h π s hs
    calc _ ≤ ρ0 * mass (weightAfter γ h) := H γ hγpos h π s hs
      _ ≤ ρ * mass (weightAfter γ h) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (F5Aux.mass_nonneg γ h)
  have hbound := F5Aux.length_bound hn k σ O ρ hρh hρ1 γ hγ hρ hadm
  -- rate ≥ 1
  have hrate : 1 ≤ rate n k := by
    unfold rate
    have hl2 := Real.log_two_gt_d9
    have hlogn : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have : (0:ℝ) ≤ n * k := by positivity
    nlinarith
  set N := ⌊K * rate n k⌋₊ + 1 with hN
  have hNlt : K * rate n k < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hnone : run (mwLearner γ) O N = none := by
    cases hr : run (mwLearner γ) O N with
    | none => rfl
    | some h =>
      have := hbound N h hr
      exact absurd this (not_le.mpr hNlt)
  have hq : queries (mwLearner γ) O ≤ (N : ℕ∞) := by
    unfold queries; exact iInf₂_le N hnone
  calc ((queries (mwLearner γ) O : ℕ∞) : ℝ≥0∞) ≤ ((N : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hq
    _ = ENNReal.ofReal (N : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((K + 1) * rate n k) := by
      apply ENNReal.ofReal_le_ofReal
      have : (N : ℝ) ≤ K * rate n k + 1 := by
        rw [hN]; push_cast; linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ K * rate n k)]
      nlinarith
