-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.estimator_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:22:06.466968+00:00
-- url     : https://prove2.me/submissions/0d98023f-dd18-479f-a79e-49457f247b64

import Theorems.hex_b0.hex_fa.Thm_GirthFiltering_RandomFiltering_select_spec
import Theorems.hex_13.hex_ea.Thm_GirthFiltering_RandomFiltering_prepare_spec
import Theorems.hex_5f.hex_7f.Thm_GirthFiltering_RandomFiltering_positive_threshold_tail
import Theorems.hex_cc.hex_f9.Thm_GirthFiltering_RandomFiltering_order_statistic_confidence
open scoped ENNReal

namespace GirthFiltering.RandomFiltering.EstAux

open GirthFiltering.RandomFiltering

theorem run_bind {α β : Type} (p : Charged α) (f : α → Charged β) (n : ℕ) :
    (p >>= f).run n = (f (p.run n).1).run (p.run n).2 := rfl

theorem run_pure {α : Type} (a : α) (n : ℕ) : (pure a : Charged α).run n = (a, n) := rfl

theorem run_tick (n : ℕ) : tick.run n = ((), n + 1) := rfl

theorem cLength_run {α : Type} (xs : List α) (n : ℕ) :
    (cLength xs).run n = (xs.length, n + xs.length + 1) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    show (tick >>= fun _ => cLength xs >>= fun m => pure (m + 1)).run n = _
    rw [run_bind, run_tick]; dsimp only
    rw [run_bind, ih]; simp only [run_pure, List.length_cons]; refine Prod.ext rfl ?_; show _ = _; simp only; omega

theorem cFinAux_run {α : Type} (N : ℕ) (f : Fin N → Charged α)
    (hf : ∀ j, CostAdditive (f j)) :
    ∀ (fuel i c : ℕ) (h : i + fuel = N),
      (cFinAux N f fuel i).run c =
        (List.ofFn (fun k : Fin fuel => (runCharged (f ⟨i + k, by omega⟩)).1),
          c + fuel + 1 + ∑ k : Fin fuel, (runCharged (f ⟨i + k, by omega⟩)).2) := by
  intro fuel
  induction fuel with
  | zero => intro i c h; rfl
  | succ fuel ih =>
    intro i c h
    have hi : i < N := by omega
    show (tick >>= fun _ => if h : i < N then
        (f ⟨i, h⟩ >>= fun x => cFinAux N f fuel (i + 1) >>= fun xs => pure (x :: xs))
        else pure []).run c = _
    rw [run_bind, run_tick]; dsimp only
    rw [dif_pos hi, run_bind, hf, run_bind, ih (i + 1) _ (by omega)]
    simp only [run_pure, List.ofFn_succ, Fin.sum_univ_succ]
    have : ∀ k : Fin fuel, (⟨i + 1 + k, by omega⟩ : Fin N) = ⟨i + (k + 1), by omega⟩ :=
      fun k => Fin.ext (by simp; omega)
    simp only [Fin.val_zero, add_zero, Fin.val_succ, this]
    refine Prod.ext rfl ?_
    simp only; ring

theorem cOfFn_run {α : Type} {N : ℕ} (f : Fin N → Charged α)
    (hf : ∀ j, CostAdditive (f j)) (c : ℕ) :
    (cOfFn f).run c =
      (List.ofFn (fun j => (runCharged (f j)).1), c + N + 1 + ∑ j, (runCharged (f j)).2) := by
  unfold cOfFn
  rw [cFinAux_run N f hf N 0 c (by omega)]
  simp only [zero_add]


theorem tick_bind_run {α : Type} (p : Charged α) (hp : CostAdditive p) (n : ℕ) :
    (tick >>= fun _ => p).run n = ((runCharged p).1, n + (1 + (runCharged p).2)) := by
  rw [run_bind, run_tick]; dsimp only; rw [hp]; refine Prod.ext rfl ?_; show _ = _; dsimp only; omega

theorem tick_bind_add {α : Type} (p : Charged α) (hp : CostAdditive p) :
    CostAdditive (tick >>= fun _ => p) := by
  intro n
  rw [tick_bind_run p hp n]
  unfold runCharged
  rw [tick_bind_run p hp 0]; simp only [zero_add]; rfl

theorem tick_bind_runCharged {α : Type} (p : Charged α) (hp : CostAdditive p) :
    runCharged (tick >>= fun _ => p) = ((runCharged p).1, 1 + (runCharged p).2) := by
  unfold runCharged
  rw [tick_bind_run p hp 0]; simp [runCharged]

section Approx
variable (G : WeightedGraph) (s δ : ℝ) (ω : Tape G (sampleCount s δ))

theorem approx_run_forest (hadd : CostAdditive (prepare G))
    (hP : (runCharged (prepare G)).1 = .forest) :
    (approximate G s δ ω).run 0 = ((⊤, ⊥), 1 + (runCharged (prepare G)).2) := by
  unfold approximate
  rw [run_bind, run_tick]; dsimp only
  rw [run_bind, hadd, hP]; rfl

theorem approx_run_zero (hadd : CostAdditive (prepare G))
    (hP : (runCharged (prepare G)).1 = .zeroCycle) :
    (approximate G s δ ω).run 0 = ((0, ⊥), 1 + (runCharged (prepare G)).2) := by
  unfold approximate
  rw [run_bind, run_tick]; dsimp only
  rw [run_bind, hadd, hP]; rfl

theorem approx_run_pos (hadd : CostAdditive (prepare G)) (nv : ℕ) (es : List ActiveEdge)
    (hP : (runCharged (prepare G)).1 = .positive nv es)
    (hf : ∀ X, CostAdditive (do findThreshold (← sampleEdges G es X)))
    (hsel : ∀ xs k, CostAdditive (select xs k)) :
    let ts := List.ofFn (fun j : Fin (sampleCount s δ) =>
      (runCharged (do findThreshold (← sampleEdges G es (ω j)))).1)
    let t := (runCharged (select ts (sampleCount s δ - sampleRank s δ))).1
    let b := s + Real.log (sizeFactor nv es.length)
    (approximate G s δ ω).run 0 =
      ((if (0 : EReal) < t ∧ t < ⊤ then (ENNReal.ofReal (b / t.toReal), t) else (⊤, t)),
        1 + (runCharged (prepare G)).2 + 1 + (es.length + 1) +
          (sampleCount s δ + 1 + ∑ j, (1 + (runCharged (do findThreshold (← sampleEdges G es (ω j)))).2))
          + (runCharged (select ts (sampleCount s δ - sampleRank s δ))).2 + 1) := by
  intro ts t b
  unfold approximate
  rw [run_bind, run_tick]; dsimp only
  rw [run_bind, hadd, hP]
  dsimp only
  rw [run_bind, run_tick]; dsimp only
  rw [run_bind, cLength_run]; dsimp only
  rw [run_bind, cOfFn_run _ (fun j => tick_bind_add _ (hf (ω j)))]
  simp only [tick_bind_runCharged _ (hf _)]
  rw [run_bind, hsel]
  dsimp only
  rw [run_bind, run_tick]
  dsimp only
  split_ifs <;> (rw [run_pure]; refine Prod.ext rfl ?_; dsimp only [ts]; omega)
end Approx


theorem filter_ofFn_length {N : ℕ} (y : Fin N → EReal) (P : EReal → Prop) [DecidablePred P] :
    ((List.ofFn y).filter (fun x => decide (P x))).length =
      (Finset.univ.filter (fun j => P (y j))).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ', ← ih]
    by_cases h : P (y 0) <;> simp [h, add_comm]

theorem card_lt_add_card_le {N : ℕ} (y : Fin N → EReal) (x : EReal) :
    (Finset.univ.filter (fun j => y j < x)).card +
      (Finset.univ.filter (fun j => x ≤ y j)).card = N := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j => y j < x)
  simpa [not_lt] using this

theorem card_le_add_card_gt {N : ℕ} (y : Fin N → EReal) (x : EReal) :
    (Finset.univ.filter (fun j => y j ≤ x)).card +
      (Finset.univ.filter (fun j => x < y j)).card = N := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j => y j ≤ x)
  simpa [not_le] using this

/-- Order-statistic characterisation of the lower sets. -/
theorem os_ge_iff {N : ℕ} (y : Fin N → EReal) (k : ℕ) (v : EReal)
    (hv : IsOrderStatistic (List.ofFn y) k v) (x : EReal) :
    x ≤ v ↔ (Finset.univ.filter (fun j => y j < x)).card ≤ k := by
  obtain ⟨-, h1, h2⟩ := hv
  rw [filter_ofFn_length y (fun z => z < v)] at h1
  rw [filter_ofFn_length y (fun z => z ≤ v)] at h2
  constructor
  · intro hxv
    refine le_trans (Finset.card_le_card ?_) h1
    intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact lt_of_lt_of_le h hxv
  · intro hc
    by_contra hlt
    rw [not_le] at hlt
    have : (Finset.univ.filter (fun j => y j ≤ v)).card ≤
        (Finset.univ.filter (fun j => y j < x)).card := by
      apply Finset.card_le_card
      intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact lt_of_le_of_lt h hlt
    omega

theorem os_in_interval {N : ℕ} (y : Fin N → EReal) (r : ℕ) (hrN : r ≤ N) (v : EReal)
    (hv : IsOrderStatistic (List.ofFn y) (N - r) v) (a b : EReal)
    (ha : r ≤ (Finset.univ.filter (fun j => a ≤ y j)).card)
    (hb : (Finset.univ.filter (fun j => b < y j)).card < r) : a ≤ v ∧ v ≤ b := by
  constructor
  · rw [os_ge_iff y _ v hv a]
    have := card_lt_add_card_le y a
    omega
  · obtain ⟨-, h1, -⟩ := hv
    rw [filter_ofFn_length y (fun z => z < v)] at h1
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.univ.filter (fun j => y j ≤ b)).card ≤
        (Finset.univ.filter (fun j => y j < v)).card := by
      apply Finset.card_le_card
      intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact lt_of_le_of_lt h hlt
    have := card_le_add_card_gt y b
    omega


theorem measurable_card_filter {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (T : Ω → EReal)
    (hT : Measurable T) (P : EReal → Prop) [DecidablePred P] (hP : MeasurableSet {z | P z}) :
    Measurable (fun ω : Fin N → Ω => (Finset.univ.filter (fun j => P (T (ω j)))).card) := by
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (hT.comp (measurable_pi_apply j)) hP

theorem measurable_os {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (T : Ω → EReal)
    (hT : Measurable T) (k : ℕ) (F : (Fin N → Ω) → EReal)
    (hF : ∀ ω, IsOrderStatistic (List.ofFn (fun j => T (ω j))) k (F ω)) : Measurable F := by
  refine measurable_of_Ici (fun x => ?_)
  have : F ⁻¹' Set.Ici x =
      {ω | (Finset.univ.filter (fun j => T (ω j) < x)).card ≤ k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq]
    exact os_ge_iff (fun j => T (ω j)) k (F ω) (hF ω) x
  rw [this]
  exact measurableSet_le
    (measurable_card_filter T hT (fun z => z < x) measurableSet_Iio) measurable_const

theorem params {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ sampleCount s δ ∧ 1 ≤ sampleRank s δ ∧ sampleRank s δ ≤ sampleCount s δ ∧
    (sampleCount s δ : ℝ) ≤ 24 * Real.exp s * Real.log (2 / δ) ∧
    12 * Real.exp s * Real.log (2 / δ) ≤ sampleCount s δ ∧
    (sampleCount s δ : ℝ) * Real.exp (-s) / 2 ≤ sampleRank s δ ∧
    (sampleRank s δ : ℝ) < sampleCount s δ * Real.exp (-s) / 2 + 1 ∧
    0 < Real.log (2 / δ) := by
  have hL : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hL2 : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog2 := Real.log_two_gt_d9
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs.le
  have hX : 1 ≤ 12 * Real.exp s * Real.log (2 / δ) := by nlinarith
  have hN := Nat.le_ceil (12 * Real.exp s * Real.log (2 / δ))
  have hN' := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 12 * Real.exp s * Real.log (2 / δ))
  have hN1 : 1 ≤ sampleCount s δ := by
    unfold sampleCount; exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [h] at hN; norm_num at hN; linarith)
  have hNr : (1:ℝ) ≤ sampleCount s δ := by exact_mod_cast hN1
  have hem : 0 < Real.exp (-s) := Real.exp_pos _
  have hem1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hR := Nat.le_ceil ((sampleCount s δ : ℝ) * Real.exp (-s) / 2)
  have hR' := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (sampleCount s δ : ℝ) * Real.exp (-s) / 2)
  refine ⟨hN1, ?_, ?_, ?_, hN, hR, hR', hL⟩
  · unfold sampleRank
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [h] at hR
      have : 0 < (sampleCount s δ : ℝ) * Real.exp (-s) / 2 := by positivity
      norm_num at hR; linarith)
  · unfold sampleRank
    apply Nat.ceil_le.mpr
    nlinarith
  · unfold sampleCount at hN' ⊢
    linarith

end GirthFiltering.RandomFiltering.EstAux

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.EstAux

set_option maxHeartbeats 4000000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : WeightedGraph), Admissible G →
      ∀ (s δ : ℝ), 0 < s → 0 < δ → δ < 1 →
        1 ≤ sampleCount s δ ∧ 1 ≤ sampleRank s δ ∧
        sampleRank s δ ≤ sampleCount s δ ∧
        (∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ) ∧
          (executionCost G s δ ω : ℝ) ≤
            C * (G.q + 1 : ℕ) * Real.exp s * Real.log (2 / δ)) ∧
        (G.q = 0 → ∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C) ∧
        (girth G = ⊤ → ∀ ω, estimate G s δ ω = ⊤) ∧
        (girth G = 0 → ∀ ω, estimate G s δ ω = 0) ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤ trialLaw G (sampleCount s δ)
            {ω | Accurate G (1 + Real.log (sizeFactor G.n G.q) / s)
              (estimate G s δ ω)}) ∧
        (∀ (nv : ℕ) (es : List ActiveEdge),
          (runCharged (prepare G)).1 = .positive nv es →
          (∀ᵐ ω ∂trialLaw G (sampleCount s δ),
            (0 : EReal) < selectedThreshold G s δ ω ∧
            selectedThreshold G s δ ω < ⊤) ∧
          (∀ ω, (0 : EReal) < selectedThreshold G s δ ω →
            selectedThreshold G s δ ω < ⊤ →
            estimate G s δ ω = ENNReal.ofReal
              ((s + Real.log (sizeFactor nv es.length)) /
                (selectedThreshold G s δ ω).toReal)) ∧
          MeasurableSet (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - 2 * Real.exp
            (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12)) ≤
              trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - δ) ≤
            trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length)) := by

  obtain ⟨C1, hC1, hsadd, hsel⟩ := select_spec
  obtain ⟨C7, hC7, h7⟩ := prepare_spec
  refine ⟨24 * (7 + 2 * C7 + 2 * C1), by positivity, ?_⟩
  intro G hG s δ hs hδ0 hδ1
  obtain ⟨hpadd, hforest, hzero, hpcost, hpos⟩ := h7 G hG
  obtain ⟨hN1, hr1, hrN, hNle, hNge, hrlo, hrhi, hL⟩ := params hs hδ0 hδ1
  set K : ℝ := 7 + 2 * C7 + 2 * C1 with hK
  have hKpos : 0 < K := by positivity
  have hQ : (1:ℝ) ≤ ((G.q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hNr : (1:ℝ) ≤ sampleCount s δ := by exact_mod_cast hN1
  have hQN : (1:ℝ) ≤ ((G.q + 1 : ℕ) : ℝ) * sampleCount s δ := by nlinarith
  have hP2 : ((runCharged (prepare G)).2 : ℝ) ≤ C7 * (G.q + 1 : ℕ) := hpcost
  -- semantics of the run on each branch
  have hsemF : (runCharged (prepare G)).1 = .forest → ∀ ω,
      runCharged (approximate G s δ ω) = ((⊤, ⊥), 1 + (runCharged (prepare G)).2) :=
    fun hP ω => approx_run_forest G s δ ω hpadd hP
  have hsemZ : (runCharged (prepare G)).1 = .zeroCycle → ∀ ω,
      runCharged (approximate G s δ ω) = ((0, ⊥), 1 + (runCharged (prepare G)).2) :=
    fun hP ω => approx_run_zero G s δ ω hpadd hP
  -- cost bound in terms of N
  have hcostK : ∀ ω, (executionCost G s δ ω : ℝ) ≤
      K * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ) := by
    intro ω
    have h7Q : C7 * ((G.q + 1 : ℕ) : ℝ) ≤ C7 * (((G.q + 1 : ℕ) : ℝ) * sampleCount s δ) := by
      apply mul_le_mul_of_nonneg_left _ hC7.le; nlinarith
    rcases hP : (runCharged (prepare G)).1 with _ | _ | ⟨nv, es⟩
    · unfold executionCost; rw [hsemF hP ω]
      simp only [Nat.cast_add, Nat.cast_one]
      have : (1 + C7) * (((G.q + 1 : ℕ) : ℝ) * sampleCount s δ) ≤
          K * (((G.q + 1 : ℕ) : ℝ) * sampleCount s δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
      push_cast at *
      nlinarith
    · unfold executionCost; rw [hsemZ hP ω]
      simp only [Nat.cast_add, Nat.cast_one]
      have : (1 + C7) * (((G.q + 1 : ℕ) : ℝ) * sampleCount s δ) ≤
          K * (((G.q + 1 : ℕ) : ℝ) * sampleCount s δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
      push_cast at *
      nlinarith
    · obtain ⟨-, -, -, hlen, -, -, -, -, -, -, hft⟩ := hpos nv es hP
      have hrun := approx_run_pos G s δ ω hpadd nv es hP (fun X => (hft X).1) hsadd
      dsimp only at hrun
      change runCharged (approximate G s δ ω) = _ at hrun
      unfold executionCost; rw [hrun]
      obtain ⟨-, hselc⟩ := hsel (List.ofFn fun j : Fin (sampleCount s δ) =>
        (runCharged (do findThreshold (← sampleEdges G es (ω j)))).1)
        (sampleCount s δ - sampleRank s δ) (by rw [List.length_ofFn]; omega)
      rw [List.length_ofFn] at hselc
      have hsum : ((∑ j : Fin (sampleCount s δ),
          (1 + (runCharged (do findThreshold (← sampleEdges G es (ω j)))).2) : ℕ) : ℝ) ≤
          (sampleCount s δ : ℝ) * (1 + C7 * (G.q + 1 : ℕ)) := by
        push_cast
        calc (∑ j : Fin (sampleCount s δ),
              (1 + ((runCharged (do findThreshold (← sampleEdges G es (ω j)))).2 : ℝ)))
            ≤ ∑ _j : Fin (sampleCount s δ), (1 + C7 * ((G.q + 1 : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum; intro j _
              have := (hft (ω j)).2.2
              push_cast at this ⊢; linarith
          _ = _ := by simp; ring
      have hlenr : (es.length : ℝ) ≤ G.q := by exact_mod_cast hlen
      have hsc : ((sampleCount s δ + 1 : ℕ) : ℝ) ≤ 2 * sampleCount s δ := by push_cast; linarith
      rw [show ((1 + (runCharged (prepare G)).2 + 1 + (es.length + 1) +
          (sampleCount s δ + 1 + ∑ j : Fin (sampleCount s δ),
            (1 + (runCharged (do findThreshold (← sampleEdges G es (ω j)))).2)) +
          (runCharged (select (List.ofFn fun j : Fin (sampleCount s δ) =>
            (runCharged (do findThreshold (← sampleEdges G es (ω j)))).1)
            (sampleCount s δ - sampleRank s δ))).2 + 1 : ℕ) : ℝ) =
          3 + ((runCharged (prepare G)).2 : ℝ) + ((es.length : ℝ) + 1) + (sampleCount s δ : ℝ) + 1 +
          ((∑ j : Fin (sampleCount s δ),
            (1 + (runCharged (do findThreshold (← sampleEdges G es (ω j)))).2) : ℕ) : ℝ) +
          ((runCharged (select (List.ofFn fun j : Fin (sampleCount s δ) =>
            (runCharged (do findThreshold (← sampleEdges G es (ω j)))).1)
            (sampleCount s δ - sampleRank s δ))).2 : ℝ) by push_cast; ring]
      push_cast at hQ hQN h7Q hselc ⊢
      have h1C : C1 * ((sampleCount s δ : ℝ) + 1) ≤ 2 * C1 * (((G.q : ℝ) + 1) * sampleCount s δ) := by
        have : (sampleCount s δ : ℝ) + 1 ≤ 2 * (((G.q : ℝ) + 1) * sampleCount s δ) := by nlinarith
        nlinarith
      have hNQ : (sampleCount s δ : ℝ) ≤ ((G.q : ℝ) + 1) * sampleCount s δ := by nlinarith
      have hC7N : (sampleCount s δ : ℝ) * (1 + C7 * ((G.q : ℝ) + 1)) =
          sampleCount s δ + C7 * (((G.q : ℝ) + 1) * sampleCount s δ) := by ring
      push_cast at hsum hP2
      rw [hC7N] at hsum
      have hQle : (G.q : ℝ) + 1 ≤ ((G.q : ℝ) + 1) * sampleCount s δ := by nlinarith
      have hKexp : K * ((G.q : ℝ) + 1) * sampleCount s δ =
          7 * (((G.q : ℝ) + 1) * sampleCount s δ) + 2 * C7 * (((G.q : ℝ) + 1) * sampleCount s δ)
          + 2 * C1 * (((G.q : ℝ) + 1) * sampleCount s δ) := by rw [hK]; ring
      linarith
  have hgirth_q0 : G.q = 0 → girth G = ⊤ := by
    intro hq
    unfold girth
    haveI : IsEmpty (Cycle G) := ⟨fun C => absurd (C.edge ⟨0, C.positive⟩).isLt (by omega)⟩
    exact iInf_of_empty _
  have key : ∀ (nv : ℕ) (es : List ActiveEdge), (runCharged (prepare G)).1 = .positive nv es →
      ((∀ᵐ ω ∂trialLaw G (sampleCount s δ),
          (0 : EReal) < selectedThreshold G s δ ω ∧ selectedThreshold G s δ ω < ⊤) ∧
        (∀ ω, (0 : EReal) < selectedThreshold G s δ ω → selectedThreshold G s δ ω < ⊤ →
          estimate G s δ ω = ENNReal.ofReal
            ((s + Real.log (sizeFactor nv es.length)) / (selectedThreshold G s δ ω).toReal)) ∧
        MeasurableSet (confidenceEvent G s δ nv es.length) ∧
        ENNReal.ofReal (1 - 2 * Real.exp (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12)) ≤
          trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length) ∧
        ENNReal.ofReal (1 - δ) ≤
          trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length)) ∧
      Real.log (sizeFactor nv es.length) ≤ Real.log (sizeFactor G.n G.q) := by
    intro nv es hP
    obtain ⟨hnv0, hesne, hnvn, hlen, -, -, -, -, -, -, hft⟩ := hpos nv es hP
    obtain ⟨hprob, hg0, hgtop, hTmeas, hae, hlow, hup⟩ :=
      positive_threshold_tail G hG nv es hP
    set T : (Fin G.q → ℝ) → EReal := fun X => criticalThreshold G (zeroExtendedLabels G X)
      with hTdef
    have hsem : ∀ ω, selectedThreshold G s δ ω =
          (runCharged (select (List.ofFn fun j => T (ω j))
            (sampleCount s δ - sampleRank s δ))).1 ∧
        estimate G s δ ω = (if (0 : EReal) < selectedThreshold G s δ ω ∧
            selectedThreshold G s δ ω < ⊤ then
          ENNReal.ofReal ((s + Real.log (sizeFactor nv es.length)) /
            (selectedThreshold G s δ ω).toReal) else ⊤) := by
      intro ω
      have hrun := approx_run_pos G s δ ω hpadd nv es hP (fun X => (hft X).1) hsadd
      dsimp only at hrun
      change runCharged (approximate G s δ ω) = _ at hrun
      have hts : (List.ofFn fun j : Fin (sampleCount s δ) =>
          (runCharged (do findThreshold (← sampleEdges G es (ω j)))).1) =
          List.ofFn fun j => T (ω j) := by
        congr 1; funext j; exact (hft (ω j)).2.1
      rw [hts] at hrun
      have hseq : selectedThreshold G s δ ω =
          (runCharged (select (List.ofFn fun j => T (ω j))
            (sampleCount s δ - sampleRank s δ))).1 := by
        unfold selectedThreshold; rw [hrun]; split_ifs <;> rfl
      refine ⟨hseq, ?_⟩
      rw [hseq]; unfold estimate; rw [hrun]; split_ifs <;> rfl
    have hOS : ∀ ω, IsOrderStatistic (List.ofFn fun j => T (ω j))
        (sampleCount s δ - sampleRank s δ) (selectedThreshold G s δ ω) := by
      intro ω; rw [(hsem ω).1]; exact (hsel _ _ (by rw [List.length_ofFn]; omega)).1
    have hselm : Measurable (selectedThreshold G s δ) := measurable_os T hTmeas _ _ hOS
    set g := (girth G).toReal with hgdef
    have hgpos : 0 < g := ENNReal.toReal_pos hg0.ne' hgtop.ne
    have hgeq : girth G = ENNReal.ofReal g := (ENNReal.ofReal_toReal hgtop.ne).symm
    set sF := sizeFactor nv es.length with hsFdef
    have hm1 : (1:ℝ) ≤ es.length := by exact_mod_cast List.length_pos_iff.mpr hesne
    have hnv1 : (1:ℝ) ≤ nv := by exact_mod_cast hnv0
    have hsF24 : 24 ≤ sF := by
      simp only [hsFdef, sizeFactor]
      have : (1:ℝ) ≤ (es.length : ℝ) * nv := by nlinarith
      nlinarith
    have hLf : 0 < Real.log sF := Real.log_pos (by linarith)
    set b' := s + Real.log sF with hb'def
    have hb' : 0 < b' := by linarith
    have hacc : ∀ ω, ((s / g : ℝ) : EReal) ≤ selectedThreshold G s δ ω →
        selectedThreshold G s δ ω ≤ ((b' / g : ℝ) : EReal) →
        Accurate G (1 + Real.log sF / s) (estimate G s δ ω) := by
      intro ω h1 h2
      have hpos0 : (0 : EReal) < selectedThreshold G s δ ω :=
        lt_of_lt_of_le (by exact_mod_cast (div_pos hs hgpos)) h1
      have htop : selectedThreshold G s δ ω < ⊤ := lt_of_le_of_lt h2 (EReal.coe_lt_top _)
      have hest := (hsem ω).2
      rw [if_pos ⟨hpos0, htop⟩] at hest
      set t := selectedThreshold G s δ ω with htdef
      have htc : t = ((t.toReal : ℝ) : EReal) :=
        (EReal.coe_toReal htop.ne (ne_bot_of_gt hpos0)).symm
      rw [htc] at h1 h2 hpos0
      have h1' : s / g ≤ t.toReal := EReal.coe_le_coe_iff.mp h1
      have h2' : t.toReal ≤ b' / g := EReal.coe_le_coe_iff.mp h2
      have htpos : 0 < t.toReal := EReal.coe_pos.mp hpos0
      refine ⟨?_, ?_⟩
      · rw [hest, hgeq]; apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ htpos]; rw [le_div_iff₀ hgpos] at h2'; linarith
      · rw [hest]; apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hgpos] at h1'
        have hk : (1 + Real.log sF / s) * g = b' * g / s := by
          rw [hb'def]; field_simp
        rw [hk, div_le_iff₀ htpos, div_mul_eq_mul_div, le_div_iff₀ hs]
        have := mul_le_mul_of_nonneg_left h1' hb'.le
        linarith
    have hconf_eq : confidenceEvent G s δ nv es.length =
        {ω | ((s / g : ℝ) : EReal) ≤ selectedThreshold G s δ ω ∧
          selectedThreshold G s δ ω ≤ ((b' / g : ℝ) : EReal)} := by
      ext ω; unfold confidenceEvent; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hacc ω h1 h2⟩
    have hmeas : MeasurableSet (confidenceEvent G s δ nv es.length) := by
      rw [hconf_eq, Set.setOf_and]
      exact (measurableSet_le measurable_const hselm).inter (measurableSet_le hselm measurable_const)
    haveI := hprob
    have hA : ENNReal.ofReal (Real.exp (-s)) ≤
        inputLabelLaw G {X | ((s / g : ℝ) : EReal) ≤ T X} := by
      have := hlow (s / g) (div_nonneg hs.le hgpos.le)
      rwa [show -(s / g) * g = -s by field_simp] at this
    have hB : inputLabelLaw G {X | ((b' / g : ℝ) : EReal) < T X} ≤
        ENNReal.ofReal (Real.exp (-s) / 4) := by
      refine le_trans (MeasureTheory.measure_mono (t := {X | ((b' / g : ℝ) : EReal) ≤ T X})
        (fun X (hX : ((b' / g : ℝ) : EReal) < T X) => le_of_lt hX)) ?_
      refine le_trans (hup (b' / g)) (le_of_eq ?_)
      congr 1
      have h1 : -(b' / g) * g = -s + -(Real.log sF) := by rw [hb'def]; field_simp; ring
      rw [h1, Real.exp_add, Real.exp_neg (Real.log sF), Real.exp_log (by linarith)]
      simp only [hsFdef, sizeFactor]
      field_simp
      ring
    obtain ⟨-, hconf⟩ := order_statistic_confidence (inputLabelLaw G) T hTmeas s
      (sampleCount s δ) (sampleRank s δ) hr1 hrN hrlo hrhi _ _ hA hB
    have hsub : {ω : Fin (sampleCount s δ) → Fin G.q → ℝ |
        sampleRank s δ ≤ (Finset.univ.filter fun j => ((s / g : ℝ) : EReal) ≤ T (ω j)).card ∧
        (Finset.univ.filter fun j => ((b' / g : ℝ) : EReal) < T (ω j)).card < sampleRank s δ} ⊆
        confidenceEvent G s δ nv es.length := by
      intro ω hω
      rw [hconf_eq]
      exact os_in_interval (fun j => T (ω j)) _ hrN _ (hOS ω) _ _ hω.1 hω.2
    have hP1 : ENNReal.ofReal (1 - 2 * Real.exp (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12)) ≤
        trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length) :=
      le_trans hconf (MeasureTheory.measure_mono hsub)
    have hδbound : 2 * Real.exp (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12) ≤ δ := by
      have hLN : Real.log (2 / δ) ≤ (sampleCount s δ : ℝ) * Real.exp (-s) / 12 := by
        have h := mul_le_mul_of_nonneg_right hNge (Real.exp_pos (-s)).le
        have he : 12 * Real.exp s * Real.log (2 / δ) * Real.exp (-s) = 12 * Real.log (2 / δ) := by
          rw [Real.exp_neg]; field_simp
        rw [he] at h
        linarith
      have h2 : Real.exp (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12) ≤
          Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by
            have : -(sampleCount s δ : ℝ) * Real.exp (-s) / 12 =
              -((sampleCount s δ : ℝ) * Real.exp (-s) / 12) := by ring
            linarith)
      rw [Real.exp_neg (Real.log (2 / δ)), Real.exp_log (by positivity), inv_div] at h2
      linarith
    have hae' : ∀ᵐ ω ∂trialLaw G (sampleCount s δ), ∀ j, (0 : EReal) < T (ω j) ∧ T (ω j) < ⊤ := by
      unfold trialLaw
      rw [MeasureTheory.ae_all_iff]
      intro j
      exact (MeasureTheory.measurePreserving_eval (fun _ => inputLabelLaw G) j).quasiMeasurePreserving.ae hae
    refine ⟨⟨?_, ?_, hmeas, hP1, le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hP1⟩, ?_⟩
    · filter_upwards [hae'] with ω hω
      obtain ⟨hmem, -, -⟩ := hOS ω
      rw [List.mem_ofFn] at hmem
      obtain ⟨j, hj⟩ := hmem
      rw [← hj]; exact hω j
    · intro ω h1 h2
      rw [(hsem ω).2, if_pos ⟨h1, h2⟩]
    · apply Real.log_le_log (by linarith)
      simp only [hsFdef, sizeFactor]
      have h1 : (es.length : ℝ) ≤ G.q := by exact_mod_cast hlen
      have h2 : (nv : ℝ) ≤ G.n := by exact_mod_cast hnvn
      have h3 : 2 * (es.length : ℝ) + 1 ≤ 2 * (G.q : ℝ) + 1 := by linarith
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  refine ⟨hN1, hr1, hrN, ?_, ?_, ?_, ?_, ?_, fun nv es hP => (key nv es hP).1⟩
  · intro ω
    have hK0 : 0 ≤ K * (G.q + 1 : ℕ) := by positivity
    refine ⟨le_trans (hcostK ω) ?_, le_trans (hcostK ω) ?_⟩
    · have : 0 ≤ K * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ) := by positivity
      nlinarith
    · calc K * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ)
          ≤ K * (G.q + 1 : ℕ) * (24 * Real.exp s * Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_left hNle hK0
        _ = _ := by ring
  · intro hq ω
    have hf := hforest.mpr (hgirth_q0 hq)
    unfold executionCost; rw [hsemF hf ω]
    rw [hq] at hP2
    push_cast at hP2 ⊢
    nlinarith
  · intro hg ω
    unfold estimate; rw [hsemF (hforest.mpr hg) ω]
  · intro hg ω
    unfold estimate; rw [hsemZ (hzero.mpr hg) ω]
  · rintro ⟨hg0, hgtop⟩
    rcases hP : (runCharged (prepare G)).1 with _ | _ | ⟨nv, es⟩
    · exact absurd (hforest.mp hP) hgtop.ne
    · exact absurd (hzero.mp hP) hg0.ne'
    · obtain ⟨⟨-, -, -, -, hc⟩, hlog⟩ := key nv es hP
      refine le_trans hc (MeasureTheory.measure_mono ?_)
      intro ω hω
      obtain ⟨-, -, h1, h2⟩ := hω
      refine ⟨h1, le_trans h2 (ENNReal.ofReal_le_ofReal ?_)⟩
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      have := div_le_div_of_nonneg_right hlog hs.le
      linarith
