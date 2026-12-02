-- Prove2me | solution 1 for MaxWeightInstab.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:39:39.423526+00:00
-- url     : https://prove2.me/submissions/362a3eed-71f0-417e-8814-4a2c7afcf126

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace MaxWeightInstab

/-- **Lemma 1** (Bramson, D'Auria & Walton, arXiv:1909.10825v2, p.6). For any `δ > 0`, there exist `η > 0` and a constant `C` such
that, for all `T ≥ C`,
`ℙ(sup_{0≤s≤t≤T} |A_j(t) − A_j(s) − (a/J)(t − s)| ≤ δT) ≥ 1 − e^{−ηT}`,
for each external queue `j`, whose arrivals are i.i.d. with at most one arrival per time unit.

**Formalization Note.** Stated for any i.i.d. `{0,1}`-valued sequence `X` with success probability
`p ∈ [0, 1]` (the paper's `p = a/J`), on any probability space; `A(t) = X₀ + ⋯ + X_{t−1}` counts the
arrivals of time units `1, …, t`. `η` and `C` depend on `p` and `δ` only. Times `s, t` are
integers. -/
theorem _root_.solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∃ C : ℝ, ∀ T : ℝ, C ≤ T →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → Bool),
        (∀ n, Measurable (X n)) → ProbabilityTheory.iIndepFun X P →
        (∀ n, P {ω | X n ω = true} = ENNReal.ofReal p) →
        1 - Real.exp (-η * T) ≤
          (P {ω | ∀ s t : ℕ, s ≤ t → (t : ℝ) ≤ T →
            |(∑ i ∈ Finset.range t, (if X i ω then (1 : ℝ) else 0)) -
              (∑ i ∈ Finset.range s, (if X i ω then (1 : ℝ) else 0)) - p * ((t : ℝ) - s)|
              ≤ δ * T}).toReal  := by
  intro δ hδ
  set C : ℝ := max 1 (48 / δ ^ 6) with hC
  refine ⟨δ ^ 2, by positivity, C, ?_⟩
  intro T hT Ω _ P _ X hXm hind hp
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT48 : 48 / δ ^ 6 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  -- numeric domination
  have hnum : 2 * (T + 1) ^ 2 * Real.exp (-(2 * δ ^ 2 * T)) ≤ Real.exp (-(δ ^ 2 * T)) := by
    have h1 : (δ ^ 2 * T) ^ 3 / 6 ≤ Real.exp (δ ^ 2 * T) := by
      have := Real.pow_div_factorial_le_exp (δ ^ 2 * T) (by positivity) 3
      simpa [Nat.factorial] using this
    have h2 : 2 * (T + 1) ^ 2 ≤ Real.exp (δ ^ 2 * T) := by
      refine le_trans ?_ h1
      have h3 : 2 * (T + 1) ^ 2 ≤ 8 * T ^ 2 := by nlinarith
      have h4 : 8 * T ^ 2 ≤ (δ ^ 2 * T) ^ 3 / 6 := by
        have : 48 ≤ δ ^ 6 * T := by
          rw [div_le_iff₀ (by positivity)] at hT48
          linarith
        have : (δ ^ 2 * T) ^ 3 / 6 = (δ ^ 6 * T) * T ^ 2 / 6 := by ring
        rw [this]
        nlinarith [sq_nonneg T]
      linarith
    have e : Real.exp (-(δ ^ 2 * T)) = Real.exp (δ ^ 2 * T) * Real.exp (-(2 * δ ^ 2 * T)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  set N : ℕ := ⌊T⌋₊ with hN
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hTpos.le
  set Xr : ℕ → Ω → ℝ := fun i ω => if X i ω = true then (1 : ℝ) else 0 with hXr
  have hXrm : ∀ i, Measurable (Xr i) := fun i =>
    Measurable.ite ((hXm i) (measurableSet_singleton true)) measurable_const measurable_const
  have hXr01 : ∀ i ω, Xr i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i ω; simp only [hXr]; split_ifs <;> simp
  have hXrind : ProbabilityTheory.iIndepFun Xr P :=
    hind.comp (fun _ b => if b = true then (1 : ℝ) else 0) (fun _ => measurable_of_finite _)
  have hmean : ∀ i, ∫ ω, Xr i ω ∂P = p := by
    intro i
    have e : Xr i = Set.indicator {ω | X i ω = true} (fun _ => (1 : ℝ)) := by
      funext ω; simp [hXr, Set.indicator]
    have hs : MeasurableSet {ω | X i ω = true} := (hXm i) (measurableSet_singleton true)
    rw [e, MeasureTheory.integral_indicator hs, MeasureTheory.setIntegral_const]
    have := hp i
    simp [MeasureTheory.measureReal_def, this, ENNReal.toReal_ofReal hp0]
  set c₀ : NNReal := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 with hc₀def
  have hc₀ : (c₀ : ℝ) = 1 / 4 := by
    simp [hc₀def]; norm_num
  have hY : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun ω => Xr i ω - p) c₀ P := by
    intro i
    have := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Xr i) (a := 0) (b := 1)
      (hXrm i).aemeasurable (Filter.Eventually.of_forall (hXr01 i))
    simp only [hmean i] at this
    exact this
  have hYind : ProbabilityTheory.iIndepFun (fun i ω => Xr i ω - p) P :=
    hXrind.comp (fun _ x => x - p) (fun _ => measurable_id.sub_const p)
  have hYnind : ProbabilityTheory.iIndepFun (fun i ω => -(Xr i ω - p)) P :=
    hXrind.comp (fun _ x => -(x - p)) (fun _ => (measurable_id.sub_const p).neg)
  have hYn : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun ω => -(Xr i ω - p)) c₀ P := fun i => (hY i).neg
  have hhoeff : ∀ s t : ℕ, s < t → t ≤ N →
      P.real {ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, (Xr i ω - p)} ≤ Real.exp (-(2 * δ ^ 2 * T)) ∧
      P.real {ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, -(Xr i ω - p)} ≤ Real.exp (-(2 * δ ^ 2 * T)) := by
    intro s t hst htN
    have hk : (0 : ℝ) < ((t - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hst
    have hkT : ((t - s : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hNT
      exact_mod_cast le_trans (Nat.sub_le t s) htN
    have hexp : Real.exp (-(δ * T) ^ 2 / (2 * (((t - s : ℕ) : ℝ) * (1 / 4)))) ≤ Real.exp (-(2 * δ ^ 2 * T)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg δ, mul_pos hTpos hδ, mul_nonneg (sq_nonneg δ) hTpos.le]
    have e2 : ((∑ i ∈ Finset.Ico s t, c₀ : NNReal) : ℝ) = ((t - s : ℕ) : ℝ) * (1 / 4) := by
      rw [NNReal.coe_sum]
      simp [Finset.sum_const, Nat.card_Ico, hc₀]
    constructor
    · have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (X := fun i ω => Xr i ω - p) hYind
        (c := fun _ => c₀) (s := Finset.Ico s t) (fun i _ => hY i) (ε := δ * T) (by positivity)
      rw [e2] at h
      exact h.trans hexp
    · have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (X := fun i ω => -(Xr i ω - p)) hYnind
        (c := fun _ => c₀) (s := Finset.Ico s t) (fun i _ => hYn i) (ε := δ * T) (by positivity)
      rw [e2] at h
      exact h.trans hexp
  set Bad : ℕ → ℕ → Set Ω := fun s t => {ω | δ * T < |∑ i ∈ Finset.range t, Xr i ω - ∑ i ∈ Finset.range s, Xr i ω - p * ((t : ℝ) - s)|} with hBad
  have hBadm : ∀ s t, MeasurableSet (Bad s t) := by
    intro s t
    have h1 : Measurable (fun ω => ∑ i ∈ Finset.range t, Xr i ω) :=
      Finset.measurable_sum _ (fun i _ => hXrm i)
    have h2 : Measurable (fun ω => ∑ i ∈ Finset.range s, Xr i ω) :=
      Finset.measurable_sum _ (fun i _ => hXrm i)
    have h3 : Measurable (fun ω => |∑ i ∈ Finset.range t, Xr i ω - ∑ i ∈ Finset.range s, Xr i ω - p * ((t : ℝ) - s)|) :=
      continuous_abs.measurable.comp ((h1.sub h2).sub_const _)
    exact measurableSet_lt measurable_const h3
  have hsum : ∀ s t : ℕ, s ≤ t → ∀ ω, ∑ i ∈ Finset.Ico s t, (Xr i ω - p)
      = ∑ i ∈ Finset.range t, Xr i ω - ∑ i ∈ Finset.range s, Xr i ω - p * ((t : ℝ) - s) := by
    intro s t hst ω
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ hst]
    simp [Finset.sum_const, Nat.card_Ico, Nat.cast_sub hst]
    ring
  have hBadP : ∀ s t, s < t → t ≤ N → P.real (Bad s t) ≤ 2 * Real.exp (-(2 * δ ^ 2 * T)) := by
    intro s t hst htN
    obtain ⟨h1, h2⟩ := hhoeff s t hst htN
    have hsub : Bad s t ⊆ {ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, (Xr i ω - p)} ∪
        {ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, -(Xr i ω - p)} := by
      intro ω hω
      have hω' : δ * T < |∑ i ∈ Finset.range t, Xr i ω - ∑ i ∈ Finset.range s, Xr i ω - p * ((t : ℝ) - s)| := hω
      rcases lt_abs.1 hω' with h | h
      · left
        show δ * T ≤ ∑ i ∈ Finset.Ico s t, (Xr i ω - p)
        rw [hsum s t hst.le]; exact h.le
      · right
        show δ * T ≤ ∑ i ∈ Finset.Ico s t, -(Xr i ω - p)
        rw [Finset.sum_neg_distrib, hsum s t hst.le]; exact h.le
    calc P.real (Bad s t) ≤ P.real ({ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, (Xr i ω - p)} ∪
        {ω | δ * T ≤ ∑ i ∈ Finset.Ico s t, -(Xr i ω - p)}) := MeasureTheory.measureReal_mono hsub
      _ ≤ _ := MeasureTheory.measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(2 * δ ^ 2 * T)) := by linarith
  set S : Finset (ℕ × ℕ) := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q => q.1 < q.2) with hS
  have hScard : (S.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : S.card ≤ (N + 1) * (N + 1) := by
      calc S.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := Finset.card_filter_le _ _
        _ = (N + 1) * (N + 1) := by simp
    have h2 : ((S.card : ℕ) : ℝ) ≤ (((N + 1) * (N + 1) : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq] using h2
  have hmemS : ∀ q ∈ S, q.1 < q.2 ∧ q.2 ≤ N := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    exact ⟨hq.2, by omega⟩
  set U : Set Ω := ⋃ q ∈ S, Bad q.1 q.2 with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S (fun q _ => hBadm q.1 q.2)
  have hUb : P.real U ≤ Real.exp (-(δ ^ 2 * T)) := by
    calc P.real U ≤ ∑ q ∈ S, P.real (Bad q.1 q.2) := MeasureTheory.measureReal_biUnion_finset_le S _
      _ ≤ ∑ q ∈ S, 2 * Real.exp (-(2 * δ ^ 2 * T)) :=
          Finset.sum_le_sum (fun q hq => hBadP q.1 q.2 (hmemS q hq).1 (hmemS q hq).2)
      _ = (S.card : ℝ) * (2 * Real.exp (-(2 * δ ^ 2 * T))) := by simp
      _ ≤ ((N : ℝ) + 1) ^ 2 * (2 * Real.exp (-(2 * δ ^ 2 * T))) :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
      _ ≤ (T + 1) ^ 2 * (2 * Real.exp (-(2 * δ ^ 2 * T))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (N : ℝ) + 1 ≤ T + 1 := by linarith
          have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
          nlinarith
      _ = 2 * (T + 1) ^ 2 * Real.exp (-(2 * δ ^ 2 * T)) := by ring
      _ ≤ Real.exp (-(δ ^ 2 * T)) := hnum
  have hgood : Uᶜ ⊆ {ω | ∀ s t : ℕ, s ≤ t → (t : ℝ) ≤ T →
      |(∑ i ∈ Finset.range t, Xr i ω) - (∑ i ∈ Finset.range s, Xr i ω) - p * ((t : ℝ) - s)| ≤ δ * T} := by
    intro ω hω s t hst htT
    by_cases hsame : s = t
    · subst hsame
      simp only [sub_self, mul_zero, abs_zero]
      positivity
    · have hlt : s < t := lt_of_le_of_ne hst hsame
      have htN : t ≤ N := Nat.le_floor htT
      by_contra hcon
      apply hω
      rw [hU, Set.mem_iUnion₂]
      refine ⟨(s, t), ?_, ?_⟩
      · simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hlt⟩
      · exact not_le.1 hcon
  have hcompl : P.real Uᶜ = 1 - P.real U := MeasureTheory.probReal_compl_eq_one_sub hUm
  have hmono : P.real Uᶜ ≤ P.real {ω | ∀ s t : ℕ, s ≤ t → (t : ℝ) ≤ T →
      |(∑ i ∈ Finset.range t, Xr i ω) - (∑ i ∈ Finset.range s, Xr i ω) - p * ((t : ℝ) - s)| ≤ δ * T} :=
    MeasureTheory.measureReal_mono hgood
  have : -δ ^ 2 * T = -(δ ^ 2 * T) := by ring
  rw [this]
  show 1 - Real.exp (-(δ ^ 2 * T)) ≤ P.real _
  linarith


end MaxWeightInstab

