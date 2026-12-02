-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.tenureContract_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:58:09.241187+00:00
-- url     : https://prove2.me/submissions/09af06d2-deb0-4921-9eec-9d03f4c92cc4

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB

-- ===== Solutions/DMH/LawCons.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Prepend a coordinate. -/
def consΩ (y : ℝ × Bool) (ω : Omega) : Omega := fun k => Nat.casesOn k y ω

lemma measurable_consΩ : Measurable (fun q : (ℝ × Bool) × Omega => consΩ q.1 q.2) := by
  rw [measurable_pi_iff]
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

noncomputable def stepLaw (P : Params) : Measure (ℝ × Bool) := (expMeasure 1).prod (markLaw P)

instance (P : Params) : IsProbabilityMeasure (markLaw P) := by
  unfold markLaw; infer_instance

instance (P : Params) : IsProbabilityMeasure (stepLaw P) := by
  unfold stepLaw; infer_instance

instance (P : Params) : IsProbabilityMeasure (law P) := by
  unfold law; infer_instance

lemma law_map_cons (P : Params) :
    ((stepLaw P).prod (law P)).map (fun q => consΩ q.1 q.2) = law P := by
  rw [show law P = Measure.infinitePi (fun _ => stepLaw P) from rfl]
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  rw [Measure.map_apply measurable_consΩ (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : (fun q : (ℝ × Bool) × Omega => consΩ q.1 q.2) ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn))) (fun k => t (k + 1)) := by
    ext ⟨y, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k+1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simp only [hi, if_true] at h0; exact h0
      | succ k => exact h1 k hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i+1))]
  -- split the product over s
  have hs : ∏ i ∈ s, stepLaw P (t i) =
      (if 0 ∈ s then stepLaw P (t 0) else 1) *
        ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), stepLaw P (t (k + 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => i = 0)]
    congr 1
    · split_ifs with h0
      · rw [Finset.filter_eq' s 0, if_pos h0, Finset.prod_singleton]
      · rw [Finset.filter_eq' s 0, if_neg h0, Finset.prod_empty]
    · rw [show (∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), stepLaw P (t (k + 1))) =
          ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), (fun i => stepLaw P (t i)) (Nat.succ k)
          from rfl]
      rw [Finset.prod_preimage' Nat.succ s _ (fun i => stepLaw P (t i))]
      apply Finset.prod_congr
      · ext i
        simp only [Finset.mem_filter, Set.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
          exact ⟨h1, ⟨k, rfl⟩⟩
        · rintro ⟨h1, ⟨k, rfl⟩⟩
          exact ⟨h1, Nat.succ_ne_zero k⟩
      · intro i _; rfl
  rw [hs]
  congr 1
  split_ifs <;> simp

lemma lintegral_law_cons (P : Params) {f : Omega → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(law P) = ∫⁻ y, ∫⁻ ω, f (consΩ y ω) ∂(law P) ∂(stepLaw P) := by
  conv_lhs => rw [← law_map_cons P]
  rw [lintegral_map hf measurable_consΩ]
  exact lintegral_prod _ (hf.comp measurable_consΩ).aemeasurable

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Sbar.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma nextArrival_true (P : Params) (a ε : ℝ) :
    nextArrival P (fun _ => true) a ε = ENNReal.ofReal (a + max ε 0 / P.mu) := by
  have hmu := P.mu_pos
  unfold nextArrival
  simp only [if_true, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  apply le_antisymm
  · refine iInf₂_le (a + max ε 0 / P.mu) ⟨?_, ?_⟩
    · have : 0 ≤ max ε 0 / P.mu := div_nonneg (le_max_right _ _) hmu.le
      linarith
    · rw [add_sub_cancel_left, mul_div_cancel₀ _ hmu.ne']
      exact le_max_left _ _
  · refine le_iInf₂ (fun t ht => ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h1, h2⟩ := ht
    rcases le_total ε 0 with h | h
    · rw [max_eq_right h, zero_div, add_zero]; exact h1
    · rw [max_eq_left h]
      have : ε / P.mu ≤ t - a := by rw [div_le_iff₀ hmu]; linarith
      linarith

/-- Arrival time of the `k`-th customer under full effort. -/
noncomputable def sT (P : Params) (ω : Omega) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, max (ω j).1 0 / P.mu

lemma sT_nonneg (P : Params) (ω : Omega) (k : ℕ) : 0 ≤ sT P ω k :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (le_max_right _ _) P.mu_pos.le)

lemma sT_succ (P : Params) (ω : Omega) (k : ℕ) :
    sT P ω (k + 1) = sT P ω k + max (ω k).1 0 / P.mu := by
  unfold sT; rw [Finset.sum_range_succ]

lemma sT_mono (P : Params) (ω : Omega) : Monotone (sT P ω) := by
  apply monotone_nat_of_le_succ
  intro k; rw [sT_succ]
  have : 0 ≤ max (ω k).1 0 / P.mu := div_nonneg (le_max_right _ _) P.mu_pos.le
  linarith

lemma sT_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    sT P (consΩ y ω) (k + 1) = max y.1 0 / P.mu + sT P ω k := by
  unfold sT; rw [Finset.sum_range_succ']; rw [add_comm]; rfl

/-- The agent's history under `sbar`. -/
noncomputable def hist (P : Params) (ω : Omega) (k : ℕ) : AgentHistory :=
  (List.range k).map (fun j => (sT P ω (j + 1), (ω j).2, true))

lemma run_sbar (P : Params) (ω : Omega) (k : ℕ) :
    run P sbar ω k = (hist P ω k, ENNReal.ofReal (sT P ω k)) := by
  induction k with
  | zero => simp [run, hist, sT]
  | succ k ih =>
    rw [run, ih]
    simp only [ENNReal.ofReal_ne_top, if_false]
    rw [ENNReal.toReal_ofReal (sT_nonneg P ω k)]
    have hn : nextArrival P (sbar.effort (hist P ω k)) (sT P ω k) (ω k).1 =
        ENNReal.ofReal (sT P ω (k + 1)) := by
      rw [sT_succ]; exact nextArrival_true P _ _
    rw [hn]
    simp only [ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal (sT_nonneg P ω (k + 1))]
    congr 1
    simp only [hist, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    congr 2
    cases (ω k).2 <;> rfl

/-- Public history under `sbar`. -/
noncomputable def pub (P : Params) (ω : Omega) (k : ℕ) : PubHistory :=
  (List.range k).map (fun j => (sT P ω (j + 1), (ω j).2))

lemma publicPart_hist (P : Params) (ω : Omega) (k : ℕ) :
    publicPart (hist P ω k) = pub P ω k := by
  unfold publicPart hist pub
  rw [List.filter_map]
  simp only [Function.comp_def, Bool.or_true, List.filter_true, List.map_map]

lemma pub_succ (P : Params) (ω : Omega) (k : ℕ) :
    pub P ω (k + 1) = pub P ω k ++ [(sT P ω (k + 1), (ω k).2)] := by
  simp [pub, List.range_succ]

lemma pub_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    pub P (consΩ y ω) (k + 1) = (max y.1 0 / P.mu, y.2) ::
      (pub P ω k).map (fun e => (max y.1 0 / P.mu + e.1, e.2)) := by
  simp only [pub, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [sT, consΩ]
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [sT_cons]; rfl

lemma arrival_sbar (P : Params) (ω : Omega) (k : ℕ) :
    arrival P sbar ω k = some (sT P ω (k + 1), (ω k).2, true) := by
  unfold arrival
  rw [run_sbar]
  simp [hist]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Tenure.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- One update of the tenure state. -/
noncomputable def tStep (P : Params) (wbar ju jo : ℝ) (st : ℝ × ℝ × ℝ) (e : ℝ × Bool) :
    ℝ × ℝ × ℝ :=
  let Wm := flow P wbar st.1 st.2.1 e.1
  let j := if e.2 then ju else jo
  (min (Wm + j) wbar, e.1, st.2.2 + max (Wm + j - wbar) 0)

lemma tenureState_eq_foldl (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) :
    tenureState P wbar ju jo w h = h.foldl (tStep P wbar ju jo) (w, 0, 0) := rfl

lemma flow_shift (P : Params) (wbar W s t Δ : ℝ) :
    flow P wbar W (Δ + s) (Δ + t) = flow P wbar W s t := by
  unfold flow; congr 3; ring

lemma foldl_shift (P : Params) (wbar ju jo Δ : ℝ) (h : PubHistory) :
    ∀ (W s c c' : ℝ),
    (h.map (fun e => (Δ + e.1, e.2))).foldl (tStep P wbar ju jo) (W, Δ + s, c) =
      ((h.foldl (tStep P wbar ju jo) (W, s, c')).1,
       Δ + (h.foldl (tStep P wbar ju jo) (W, s, c')).2.1,
       c - c' + (h.foldl (tStep P wbar ju jo) (W, s, c')).2.2) := by
  induction h with
  | nil => intro W s c c'; simp
  | cons e h ih =>
    intro W s c c'
    simp only [List.map_cons, List.foldl_cons]
    have hstep : tStep P wbar ju jo (W, Δ + s, c) (Δ + e.1, e.2) =
        ((tStep P wbar ju jo (W, s, c') e).1, Δ + (tStep P wbar ju jo (W, s, c') e).2.1,
          c - c' + (tStep P wbar ju jo (W, s, c') e).2.2) := by
      simp only [tStep, flow_shift]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    rw [hstep]
    set st := tStep P wbar ju jo (W, s, c') e
    have := ih st.1 st.2.1 (c - c' + st.2.2) st.2.2
    rw [this]
    simp only [add_sub_cancel_right, Prod.mk.eta]

/-- The tenure state after the `k`-th arrival under `sbar`. -/
noncomputable def tS (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ × ℝ × ℝ :=
  tenureState P wbar ju jo w (pub P ω k)

lemma tS_succ (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    tS P wbar ju jo w ω (k + 1) =
      tStep P wbar ju jo (tS P wbar ju jo w ω k) (sT P ω (k + 1), (ω k).2) := by
  simp only [tS, tenureState_eq_foldl, pub_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

lemma tS_time (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    (tS P wbar ju jo w ω k).2.1 = sT P ω k := by
  cases k with
  | zero => simp [tS, pub, tenureState, sT]
  | succ k => rw [tS_succ]; rfl

/-- Offset of the first arrival. -/
noncomputable def dT (P : Params) (y : ℝ × Bool) : ℝ := max y.1 0 / P.mu

lemma dT_nonneg (P : Params) (y : ℝ × Bool) : 0 ≤ dT P y :=
  div_nonneg (le_max_right _ _) P.mu_pos.le

/-- The tenure state right after the first arrival. -/
noncomputable def st1 (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) : ℝ × ℝ × ℝ :=
  tStep P wbar ju jo (w, 0, 0) (dT P y, y.2)

lemma tS_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    tS P wbar ju jo w (consΩ y ω) (k + 1) =
      ((tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).1,
       dT P y + (tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).2.1,
       (st1 P wbar ju jo w y).2.2 + (tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).2.2) := by
  simp only [tS, tenureState_eq_foldl, pub_cons, List.foldl_cons]
  have h1 : tStep P wbar ju jo (w, 0, 0) (max y.1 0 / P.mu, y.2) =
      ((st1 P wbar ju jo w y).1, dT P y + 0, (st1 P wbar ju jo w y).2.2) := by
    simp only [st1, dT, add_zero]; rfl
  rw [h1]
  rw [show (fun e : ℝ × Bool => (max y.1 0 / P.mu + e.1, e.2)) =
      (fun e : ℝ × Bool => (dT P y + e.1, e.2)) from rfl]
  rw [foldl_shift P wbar ju jo (dT P y) _ _ 0 _ 0]
  simp

lemma iInf_nat_split {α : Type*} [CompleteLattice α] (f : ℕ → α) :
    ⨅ k, f k = f 0 ⊓ ⨅ k, f (k + 1) := by
  apply le_antisymm
  · exact le_inf (iInf_le f 0) (le_iInf fun k => iInf_le f (k + 1))
  · refine le_iInf fun k => ?_
    cases k with
    | zero => exact inf_le_left
    | succ k => exact inf_le_right.trans (iInf_le _ k)

lemma hitZero_shift (P : Params) (wbar W Δ s : ℝ) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) :
    hitZero P wbar W (Δ + s) = ENNReal.ofReal Δ + hitZero P wbar W s := by
  unfold hitZero
  split_ifs with h1 h2
  · exact ENNReal.ofReal_add hΔ hs
  · simp
  · push Not at h1 h2
    have hx : 0 ≤ Real.log (wbar / (wbar - W)) / P.r := by
      apply div_nonneg _ P.r_pos.le
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [add_assoc, ENNReal.ofReal_add hΔ (by linarith)]

/-- Termination offset from state `W` (relative time). -/
noncomputable def theta (P : Params) (wbar W : ℝ) : ℝ≥0∞ := hitZero P wbar W 0

noncomputable def stopK (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ≥0∞ :=
  hitZero P wbar (tS P wbar ju jo w ω k).1 (tS P wbar ju jo w ω k).2.1

lemma termTime_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) sbar ω =
      ⨅ (k : ℕ) (_ : stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1))),
        max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k) := by
  unfold termTime
  simp only [run_sbar, publicPart_hist]
  rfl

lemma stopK_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    stopK P wbar ju jo w (consΩ y ω) (k + 1) =
      ENNReal.ofReal (dT P y) + stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k := by
  unfold stopK
  rw [tS_cons]
  exact hitZero_shift P wbar _ _ _ (dT_nonneg P y) (by rw [tS_time]; exact sT_nonneg P ω k)

lemma stopK_zero (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    stopK P wbar ju jo w ω 0 = theta P wbar w := by
  simp [stopK, tS, pub, tenureState, theta]

lemma sT_cons' (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    sT P (consΩ y ω) (k + 1) = dT P y + sT P ω k := sT_cons P y ω k

/-- First-arrival recursion for the termination time of a tenure contract under `sbar`. -/
lemma termTime_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then theta P wbar w
      else ENNReal.ofReal (dT P y) +
        termTime P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω := by
  rw [termTime_sbar, termTime_sbar, iInf_nat_split]
  have hΔ := dT_nonneg P y
  have h0 : sT P (consΩ y ω) 1 = dT P y := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, sT_cons']; simp [sT]
  have hsucc : ∀ k, (⨅ (_ : stopK P wbar ju jo w (consΩ y ω) (k + 1) <
        ENNReal.ofReal (sT P (consΩ y ω) (k + 1 + 1))),
        max (ENNReal.ofReal (sT P (consΩ y ω) (k + 1))) (stopK P wbar ju jo w (consΩ y ω) (k + 1)))
      = ENNReal.ofReal (dT P y) +
        ⨅ (_ : stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k < ENNReal.ofReal (sT P ω (k + 1))),
          max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k) := by
    intro k
    rw [stopK_cons, sT_cons', sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg P ω _),
      ENNReal.ofReal_add hΔ (sT_nonneg P ω _)]
    rw [ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
    by_cases hc : stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k < ENNReal.ofReal (sT P ω (k + 1))
    · simp only [hc, iInf_pos]
      exact (max_add_add_left (ENNReal.ofReal (dT P y)) _ _)
    · simp [hc]
  simp only [hsucc]
  rw [← ENNReal.add_iInf, stopK_zero, h0]
  simp only [sT, Finset.range_zero, Finset.sum_empty, ENNReal.ofReal_zero, zero_le, max_eq_right]
  split_ifs with hθ
  · simp only [hθ, iInf_pos]
    exact inf_eq_left.mpr (hθ.le.trans le_self_add)
  · simp [hθ]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Step.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Filter Topology
open scoped ENNReal

/-- Index of the first jump time strictly after `x`. -/
noncomputable def firstAfter (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (x : ℝ) : ℕ :=
  Nat.find ((ht.eventually_gt_atTop x).exists)

lemma lt_firstAfter_iff (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop) (x : ℝ)
    (k : ℕ) : k < firstAfter t ht x ↔ t k ≤ x := by
  unfold firstAfter
  rw [Nat.lt_find_iff]
  constructor
  · intro h; exact not_lt.mp (h k le_rfl)
  · intro h m hm; exact not_lt.mpr ((hmono.monotone hm).trans h)

lemma firstAfter_spec (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (x : ℝ) :
    x < t (firstAfter t ht x) :=
  Nat.find_spec ((ht.eventually_gt_atTop x).exists)

lemma firstAfter_mono (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop) :
    Monotone (firstAfter t ht) := by
  intro x y hxy
  by_contra h
  push Not at h
  have := (lt_firstAfter_iff t hmono ht x _).mp h
  exact absurd (this.trans hxy) (not_le.mpr (firstAfter_spec t ht y))

lemma firstAfter_eq_of_mem (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop)
    (x y : ℝ) (hxy : x ≤ y) (hy : y < t (firstAfter t ht x)) :
    firstAfter t ht y = firstAfter t ht x := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have := (lt_firstAfter_iff t hmono ht y _).mp h
    linarith
  · exact firstAfter_mono t hmono ht hxy

/-- The Stieltjes measure of a right-continuous pure-jump path with jumps `a k ≥ 0` at strictly
increasing times `t k → ∞` is the sum of the point masses `a k δ_{t k}`. -/
lemma stieltjes_step_measure (f : ℝ → ℝ) (hf : Monotone f) (t : ℕ → ℝ) (hmono : StrictMono t)
    (ht : Tendsto t atTop atTop) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hfx : ∀ x, f x = ∑ k ∈ Finset.range (firstAfter t ht x), a k) :
    hf.stieltjesFunction.measure =
      Measure.sum (fun k => ENNReal.ofReal (a k) • Measure.dirac (t k)) := by
  -- right continuity
  have hrc : ∀ x, hf.stieltjesFunction x = f x := by
    intro x
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    have hmem : Set.Ioo x (t (firstAfter t ht x)) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (firstAfter_spec t ht x)
    filter_upwards [hmem] with y hy
    rw [hfx y, hfx x, firstAfter_eq_of_mem t hmono ht x y hy.1.le hy.2]
  refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
  rw [StieltjesFunction.measure_Ioc, hrc, hrc, hfx, hfx]
  rw [Measure.sum_apply _ measurableSet_Ioc]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc, smul_eq_mul]
  have hle : firstAfter t ht x ≤ firstAfter t ht y := firstAfter_mono t hmono ht hxy.le
  rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k)]
  rw [tsum_eq_sum (s := Finset.Ico (firstAfter t ht x) (firstAfter t ht y))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : x < t k := by
      by_contra h; push Not at h
      exact absurd ((lt_firstAfter_iff t hmono ht x k).mpr h) (not_lt.mpr hk.1)
    have h2 : t k ≤ y := (lt_firstAfter_iff t hmono ht y k).mp hk.2
    simp [Set.indicator, h1, h2]
  · intro k hk
    rw [Finset.mem_Ico, not_and_or] at hk
    have : t k ∉ Set.Ioc x y := by
      rintro ⟨h1, h2⟩
      rcases hk with hk | hk
      · exact hk (not_lt.mp (fun h => absurd ((lt_firstAfter_iff t hmono ht x k).mp h) (not_le.mpr h1)))
      · exact hk ((lt_firstAfter_iff t hmono ht y k).mpr h2)
    simp [Set.indicator, this]

/-- Integral of `g` over a measurable set against the pure-jump Stieltjes measure. -/
lemma setLIntegral_step (f : ℝ → ℝ) (hf : Monotone f) (t : ℕ → ℝ) (hmono : StrictMono t)
    (ht : Tendsto t atTop atTop) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hfx : ∀ x, f x = ∑ k ∈ Finset.range (firstAfter t ht x), a k)
    (S : Set ℝ) (hS : MeasurableSet S) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in S, g x ∂hf.stieltjesFunction.measure =
      ∑' k, ENNReal.ofReal (a k) * S.indicator g (t k) := by
  rw [stieltjes_step_measure f hf t hmono ht a ha hfx, ← lintegral_indicator hS,
    lintegral_sum_measure]
  congr 1; ext k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Pathwise.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- Good sample points: all clocks positive and arrival times unbounded. -/
def IsGood (P : Params) (ω : Omega) : Prop :=
  (∀ k, 0 < (ω k).1) ∧ Tendsto (sT P ω) atTop atTop

lemma sT_succ_strictMono (P : Params) (ω : Omega) (hω : IsGood P ω) :
    StrictMono (fun k => sT P ω (k + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sT_succ P ω (k + 1)]
  have : 0 < max (ω (k + 1)).1 0 / P.mu :=
    div_pos (lt_max_of_lt_left (hω.1 (k + 1))) P.mu_pos
  linarith

lemma sT_succ_tendsto (P : Params) (ω : Omega) (hω : IsGood P ω) :
    Tendsto (fun k => sT P ω (k + 1)) atTop atTop :=
  hω.2.comp (tendsto_add_atTop_nat 1)

lemma sT_one_pos (P : Params) (ω : Omega) (hω : IsGood P ω) : 0 < sT P ω 1 := by
  rw [sT_succ]; simp only [sT, Finset.range_zero, Finset.sum_empty, zero_add]
  exact div_pos (lt_max_of_lt_left (hω.1 0)) P.mu_pos

/-- Payment made at the `(k+1)`-st arrival. -/
noncomputable def payInc (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ :=
  (tS P wbar ju jo w ω (k + 1)).2.2 - (tS P wbar ju jo w ω k).2.2

lemma payInc_nonneg (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    0 ≤ payInc P wbar ju jo w ω k := by
  unfold payInc; rw [tS_succ]; simp only [tStep]
  have := le_max_right ((flow P wbar (tS P wbar ju jo w ω k).1 (tS P wbar ju jo w ω k).2.1
    (sT P ω (k + 1)) + if (ω k).2 then ju else jo) - wbar) 0
  linarith

lemma tS_pay_eq_sum (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (n : ℕ) :
    (tS P wbar ju jo w ω n).2.2 = ∑ k ∈ Finset.range n, payInc P wbar ju jo w ω k := by
  unfold payInc
  rw [Finset.sum_range_sub (fun k => (tS P wbar ju jo w ω k).2.2)]
  simp [tS, pub, tenureState]

lemma numArrivals_sbar (P : Params) (ω : Omega) (hω : IsGood P ω) (x : ℝ) (hx : 0 ≤ x) :
    numArrivals P sbar ω x =
      firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x := by
  unfold numArrivals
  simp only [run_sbar]
  have hset : {k : ℕ | 0 < k ∧ ENNReal.ofReal (sT P ω k) ≤ ENNReal.ofReal x} =
      (fun j => j + 1) '' ↑(Finset.range
        (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x)) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨hk, hle⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      refine ⟨j, ?_, by ring⟩
      rw [lt_firstAfter_iff _ (sT_succ_strictMono P ω hω)]
      simpa [ENNReal.ofReal_le_ofReal_iff hx, add_comm] using hle
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Nat.succ_pos j, ?_⟩
      rw [lt_firstAfter_iff _ (sT_succ_strictMono P ω hω)] at hj
      exact ENNReal.ofReal_le_ofReal hj
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective 1), Set.ncard_coe_finset,
    Finset.card_range]

lemma payPath_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) (x : ℝ) :
    payPath P (tenureContract P wbar ju jo w) sbar ω x =
      ∑ k ∈ Finset.range (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x),
        payInc P wbar ju jo w ω k := by
  unfold payPath
  split_ifs with hx
  · have : firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x = 0 := by
      by_contra h
      have h0 := (lt_firstAfter_iff _ (sT_succ_strictMono P ω hω) (sT_succ_tendsto P ω hω) x 0).mp
        (Nat.pos_of_ne_zero h)
      have := sT_one_pos P ω hω
      simp only [zero_add] at h0
      linarith
    rw [this]; simp
  · push Not at hx
    rw [numArrivals_sbar P ω hω x hx, run_sbar, publicPart_hist]
    simp only [tenureContract, if_neg (not_lt.mpr hx)]
    rw [← tS_pay_eq_sum]; rfl

lemma payPath_sbar_mono (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) :
    Monotone (payPath P (tenureContract P wbar ju jo w) sbar ω) := by
  intro x y hxy
  rw [payPath_sbar P wbar ju jo w ω hω, payPath_sbar P wbar ju jo w ω hω]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (firstAfter_mono _ (sT_succ_strictMono P ω hω) _ hxy)
  · intro k _ _; exact payInc_nonneg P wbar ju jo w ω k

lemma measurableSet_employed (τ : ℝ≥0∞) : MeasurableSet (employed τ) := by
  unfold employed
  exact (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)

/-- Generic discounted sum over arrivals before `τ`. -/
noncomputable def Gsum (P : Params) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, if ENNReal.ofReal (sT P ω (k + 1)) ≤ τ then
    ENNReal.ofReal (Real.exp (-(P.r * sT P ω (k + 1)))) * c k else 0

lemma discPayment_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) sbar ω =
      Gsum P ω (termTime P (tenureContract P wbar ju jo w) sbar ω)
        (fun k => ENNReal.ofReal (payInc P wbar ju jo w ω k)) := by
  unfold discPayment
  rw [dif_pos (payPath_sbar_mono P wbar ju jo w ω hω)]
  rw [setLIntegral_step _ _ (fun k => sT P ω (k + 1)) (sT_succ_strictMono P ω hω)
    (sT_succ_tendsto P ω hω) (payInc P wbar ju jo w ω) (payInc_nonneg P wbar ju jo w ω)
    (payPath_sbar P wbar ju jo w ω hω) _ (measurableSet_employed _)]
  unfold Gsum
  congr 1; ext k
  simp only [Set.indicator, employed, Set.mem_ofPred_eq, sT_nonneg, true_and]
  split_ifs <;> simp [mul_comm]

/-- Fee of a channel. -/
noncomputable def Rm (P : Params) (b : Bool) : ℝ := if b then P.Ru else P.Ro

lemma revenue_sbar (P : Params) (γ : Contract) (ω : Omega) :
    revenue P γ sbar ω = Gsum P ω (termTime P γ sbar ω)
      (fun k => ENNReal.ofReal (Rm P (ω k).2)) := by
  unfold revenue Gsum
  congr 1; ext k
  rw [arrival_sbar]
  simp only
  split_ifs with h1 h2 <;> simp_all [Rm, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma divertedCash_sbar (P : Params) (γ : Contract) (ω : Omega) :
    divertedCash P γ sbar ω = 0 := by
  unfold divertedCash
  simp [arrival_sbar]

/-- Closed form of the discounted effort cost over `[0, τ]`. -/
noncomputable def costF (P : Params) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  if τ = ⊤ then ENNReal.ofReal (P.c / P.r)
  else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * τ.toReal))))

lemma employed_top : employed ⊤ = Set.Ici 0 := by
  ext t; simp [employed]

lemma employed_fin (τ : ℝ≥0∞) (h : τ ≠ ⊤) : employed τ = Set.Icc 0 τ.toReal := by
  ext t
  simp only [employed, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_le_iff_le_toReal h).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_le_iff_le_toReal h).mpr h2⟩

lemma effortCost_eq (P : Params) (γ : Contract) (σ : Strategy) (ω : Omega) :
    effortCost P γ σ ω = costF P (termTime P γ σ ω) := by
  unfold effortCost costF
  have hr := P.r_pos
  have hc := P.c_pos
  set τ := termTime P γ σ ω
  have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Real.exp (-(P.r * t)) * P.c =
      P.c / P.r * (1 - Real.exp (-(P.r * T))) := by
    intro T
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t => -(P.c / P.r) * Real.exp (-(P.r * t)))
          (Real.exp (-(P.r * x)) * P.c) x := by
      intro x _
      have h1 : HasDerivAt (fun t => -(P.r * t)) (-(P.r * 1)) x :=
        ((hasDerivAt_id x).const_mul P.r).neg
      have h2 := (h1.exp).const_mul (-(P.c / P.r))
      refine h2.congr_deriv ?_
      have hr0 : P.r ≠ 0 := hr.ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t => Real.exp (-(P.r * t)) * P.c)).intervalIntegrable _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  split_ifs with hτ
  · rw [hτ, employed_top, ← setLIntegral_congr Ioi_ae_eq_Ici]
    have hI : IntegrableOn (fun t => Real.exp (-(P.r * t)) * P.c) (Set.Ioi 0) := by
      have := (integrableOn_exp_mul_Ioi (a := -P.r) (by linarith) 0).mul_const P.c
      simp only [neg_mul] at this
      exact this
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall (fun t => by positivity))]
    congr 1
    rw [integral_mul_const]
    have := integral_exp_mul_Ioi (a := -P.r) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at this
    rw [this]; field_simp
  · rw [employed_fin τ hτ]
    have hI : IntegrableOn (fun t => Real.exp (-(P.r * t)) * P.c) (Set.Icc 0 τ.toReal) :=
      (by fun_prop : Continuous (fun t => Real.exp (-(P.r * t)) * P.c)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall (fun t => by positivity))]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      ENNReal.toReal_nonneg, hint]

lemma effortCost_sbar (P : Params) (γ : Contract) (ω : Omega) :
    effortCost P γ sbar ω = costF P (termTime P γ sbar ω) := effortCost_eq P γ sbar ω

lemma Gsum_cons_stop (P : Params) (y : ℝ × Bool) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (h : τ < ENNReal.ofReal (dT P y)) : Gsum P (consΩ y ω) τ c = 0 := by
  unfold Gsum
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  rw [if_neg]
  rw [not_le]
  refine lt_of_lt_of_le h (ENNReal.ofReal_le_ofReal ?_)
  rw [sT_cons']
  have := sT_nonneg P ω k
  linarith

lemma Gsum_cons_cont (P : Params) (y : ℝ × Bool) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞) :
    Gsum P (consΩ y ω) (ENNReal.ofReal (dT P y) + τ) c =
      ENNReal.ofReal (Real.exp (-(P.r * dT P y))) * (c 0 + Gsum P ω τ (fun k => c (k + 1))) := by
  unfold Gsum
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hΔ := dT_nonneg P y
  have h0 : sT P (consΩ y ω) (0 + 1) = dT P y := by rw [sT_cons']; simp [sT]
  rw [h0, if_pos le_self_add, mul_add, ← ENNReal.tsum_mul_left]
  congr 1
  congr 1; ext k
  rw [sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg P ω _)]
  have hiff : ENNReal.ofReal (dT P y) + ENNReal.ofReal (sT P ω (k + 1)) ≤
      ENNReal.ofReal (dT P y) + τ ↔ ENNReal.ofReal (sT P ω (k + 1)) ≤ τ :=
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top
  by_cases hc : ENNReal.ofReal (sT P ω (k + 1)) ≤ τ
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]

lemma costF_cons (P : Params) (Δ : ℝ) (hΔ : 0 ≤ Δ) (τ : ℝ≥0∞) :
    costF P (ENNReal.ofReal Δ + τ) = ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * Δ)))) +
      ENNReal.ofReal (Real.exp (-(P.r * Δ))) * costF P τ := by
  have hr := P.r_pos
  have hc := P.c_pos
  have he1 : Real.exp (-(P.r * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold costF
  by_cases hτ : τ = ⊤
  · simp only [hτ, add_top, if_true]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (by apply mul_nonneg (by positivity); linarith) (by positivity)]
    congr 1; ring
  · have hne : ENNReal.ofReal Δ + τ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hτ⟩
    rw [if_neg hne, if_neg hτ, ENNReal.toReal_add ENNReal.ofReal_ne_top hτ,
      ENNReal.toReal_ofReal hΔ]
    have he2 : Real.exp (-(P.r * τ.toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := ENNReal.toReal_nonneg (a := τ); nlinarith)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (by apply mul_nonneg (by positivity); linarith)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (by linarith)))]
    congr 1
    rw [mul_add P.r, neg_add, Real.exp_add]
    ring

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Recursion.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

lemma tS_zero (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    tS P wbar ju jo w ω 0 = (w, 0, 0) := by
  simp [tS, pub, tenureState]

lemma payInc_cons_zero (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    payInc P wbar ju jo w (consΩ y ω) 0 = (st1 P wbar ju jo w y).2.2 := by
  unfold payInc
  rw [tS_cons, tS_zero, tS_zero]; simp

lemma payInc_cons_succ (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    payInc P wbar ju jo w (consΩ y ω) (k + 1) =
      payInc P wbar ju jo (st1 P wbar ju jo w y).1 ω k := by
  unfold payInc
  rw [tS_cons, tS_cons]; ring

lemma isGood_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (hy : 0 < y.1) (hω : IsGood P ω) :
    IsGood P (consΩ y ω) := by
  refine ⟨fun k => ?_, ?_⟩
  · cases k with
    | zero => exact hy
    | succ k => exact hω.1 k
  · rw [← tendsto_add_atTop_iff_nat 1]
    have : (fun k => sT P (consΩ y ω) (k + 1)) = fun k => dT P y + sT P ω k :=
      funext (sT_cons' P y ω)
    rw [this]
    exact tendsto_atTop_add_const_left _ _ hω.2

/-- Abbreviation for the realized termination time of a tenure contract under `sbar`. -/
noncomputable def tauT (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  termTime P (tenureContract P wbar ju jo w) sbar ω

lemma disc_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (hy : 0 < y.1)
    (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        (ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
          discPayment P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω) := by
  rw [discPayment_sbar P wbar ju jo w _ (isGood_cons P y ω hy hω), termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, discPayment_sbar P wbar ju jo _ ω hω, payInc_cons_zero]
    simp only [payInc_cons_succ]

lemma rev_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    revenue P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        (ENNReal.ofReal (Rm P y.2) +
          revenue P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω) := by
  rw [revenue_sbar, termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, revenue_sbar]
    rfl

lemma cost_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    effortCost P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then costF P (theta P wbar w)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) +
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          effortCost P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω := by
  rw [effortCost_sbar, termTime_cons]
  split_ifs with h
  · rfl
  · rw [costF_cons P _ (dT_nonneg P y), effortCost_sbar]

lemma shirk_sbar (P : Params) (γ : Contract) (ω : Omega) : shirkBenefit P γ sbar ω = 0 := by
  unfold shirkBenefit effortAt
  simp [sbar]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Meas.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

lemma measurable_sT (P : Params) (k : ℕ) : Measurable (fun ω : Omega => sT P ω k) := by
  unfold sT
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact ((measurable_pi_apply j).fst.max measurable_const).div_const _

lemma measurable_tStep (P : Params) (wbar ju jo : ℝ) :
    Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) => tStep P wbar ju jo q.1 q.2) := by
  have hj : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) => if q.2.2 then ju else jo) :=
    (measurable_of_countable (fun b : Bool => if b then ju else jo)).comp measurable_snd.snd
  have hflow : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) =>
      flow P wbar q.1.1 q.1.2.1 q.2.1) := by
    unfold flow
    fun_prop
  unfold tStep
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact (hflow.add hj).min measurable_const
  · exact measurable_snd.fst
  · exact measurable_fst.snd.snd.add (((hflow.add hj).sub measurable_const).max measurable_const)

lemma measurable_tS (P : Params) (wbar ju jo w : ℝ) (k : ℕ) :
    Measurable (fun ω : Omega => tS P wbar ju jo w ω k) := by
  induction k with
  | zero => simp only [tS_zero]; exact measurable_const
  | succ k ih =>
    simp only [tS_succ]
    exact (measurable_tStep P wbar ju jo).comp
      (ih.prodMk ((measurable_sT P (k + 1)).prodMk (measurable_pi_apply k).snd))

lemma measurable_hitZero (P : Params) (wbar : ℝ) :
    Measurable (fun q : ℝ × ℝ => hitZero P wbar q.1 q.2) := by
  unfold hitZero
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (ENNReal.measurable_ofReal.comp measurable_snd) ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const ?_
  refine ENNReal.measurable_ofReal.comp ?_
  exact measurable_snd.add ((Real.measurable_log.comp
    (measurable_const.div (measurable_const.sub measurable_fst))).div_const _)

lemma measurable_stopK (P : Params) (wbar ju jo w : ℝ) (k : ℕ) :
    Measurable (fun ω : Omega => stopK P wbar ju jo w ω k) := by
  unfold stopK
  exact (measurable_hitZero P wbar).comp
    ((measurable_tS P wbar ju jo w k).fst.prodMk (measurable_tS P wbar ju jo w k).snd.fst)

lemma measurable_tauT (P : Params) (wbar ju jo w : ℝ) :
    Measurable (fun ω : Omega => tauT P wbar ju jo w ω) := by
  unfold tauT
  simp only [termTime_sbar]
  refine Measurable.iInf (fun k => ?_)
  have : (fun ω : Omega => ⨅ (_ : stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1))),
      max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k)) =
      fun ω => if stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1)) then
        max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k) else ⊤ := by
    funext ω; split_ifs with h <;> simp [h]
  rw [this]
  refine Measurable.ite (measurableSet_lt (measurable_stopK P wbar ju jo w k)
    (ENNReal.measurable_ofReal.comp (measurable_sT P (k + 1)))) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (measurable_sT P k)).max (measurable_stopK P wbar ju jo w k)

lemma measurable_Gsum (P : Params) (τ : Omega → ℝ≥0∞) (hτ : Measurable τ)
    (c : Omega → ℕ → ℝ≥0∞) (hc : ∀ k, Measurable (fun ω => c ω k)) :
    Measurable (fun ω => Gsum P ω (τ ω) (c ω)) := by
  unfold Gsum
  refine Measurable.ennreal_tsum (fun k => ?_)
  refine Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp
    (measurable_sT P (k + 1))) hτ) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_sT P (k + 1)).const_mul P.r).neg)).mul (hc k)

lemma measurable_costF (P : Params) : Measurable (costF P) := by
  unfold costF
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub
    (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul P.r).neg)))

/-- Closed forms of the three expected quantities. -/
noncomputable def PayC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  Gsum P ω (tauT P wbar ju jo w ω) (fun k => ENNReal.ofReal (payInc P wbar ju jo w ω k))

noncomputable def RevC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  Gsum P ω (tauT P wbar ju jo w ω) (fun k => ENNReal.ofReal (Rm P (ω k).2))

noncomputable def CostC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  costF P (tauT P wbar ju jo w ω)

lemma measurable_PayC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (PayC P wbar ju jo w) := by
  refine measurable_Gsum P _ (measurable_tauT P wbar ju jo w) _ (fun k => ?_)
  unfold payInc
  exact ENNReal.measurable_ofReal.comp
    ((measurable_tS P wbar ju jo w (k + 1)).snd.snd.sub (measurable_tS P wbar ju jo w k).snd.snd)

lemma measurable_RevC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (RevC P wbar ju jo w) := by
  refine measurable_Gsum P _ (measurable_tauT P wbar ju jo w) _ (fun k => ?_)
  exact ENNReal.measurable_ofReal.comp
    ((measurable_of_countable (Rm P)).comp (measurable_pi_apply k).snd)

lemma measurable_CostC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (CostC P wbar ju jo w) :=
  (measurable_costF P).comp (measurable_tauT P wbar ju jo w)

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/GenRun.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory
open scoped ENNReal

/-! ### Structure of `run` for a general strategy -/

section GenRun
variable (P : Params) (σ : Strategy)

lemma run_succ_eq (ω : Omega) (k : ℕ) :
    run P σ ω (k + 1) =
      if (run P σ ω k).2 = ⊤ then ((run P σ ω k).1, ⊤) else
        if nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤ then
          ((run P σ ω k).1, ⊤) else
          ((run P σ ω k).1 ++
            [((nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1).toReal,
              (ω k).2,
              if (ω k).2 then σ.report (run P σ ω k).1
                (nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1).toReal
              else true)],
            nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1) := by
  rfl

/-- The reporting flag of the `(k+1)`-st arrival. -/
noncomputable def repFlag (ω : Omega) (k : ℕ) : Bool :=
  if (ω k).2 then σ.report (run P σ ω k).1 (run P σ ω (k + 1)).2.toReal else true

lemma run_succ_cases (ω : Omega) (k : ℕ) :
    ((run P σ ω (k + 1)).2 = ⊤ ∧ (run P σ ω (k + 1)).1 = (run P σ ω k).1) ∨
    ((run P σ ω k).2 ≠ ⊤ ∧ (run P σ ω (k + 1)).2 ≠ ⊤ ∧
      (run P σ ω (k + 1)).1 = (run P σ ω k).1 ++
        [((run P σ ω (k + 1)).2.toReal, (ω k).2, repFlag P σ ω k)]) := by
  rw [repFlag, run_succ_eq]
  by_cases h1 : (run P σ ω k).2 = ⊤
  · left; simp [h1]
  · by_cases h2 : nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤
    · left; simp [h1, h2]
    · right; simp only [h1, h2, if_false]
      refine ⟨h1, h2, ?_⟩
      first | trivial | (rw [run_succ_eq]; simp only [h1, h2, if_false])

lemma run_succ_top_of_top (ω : Omega) (k : ℕ) (h : (run P σ ω k).2 = ⊤) :
    (run P σ ω (k + 1)).2 = ⊤ := by
  rw [run_succ_eq]; simp [h]

lemma run_ne_top_of_succ (ω : Omega) (k : ℕ) (h : (run P σ ω (k + 1)).2 ≠ ⊤) :
    (run P σ ω k).2 ≠ ⊤ := fun h' => h (run_succ_top_of_top P σ ω k h')

lemma run_length_le (ω : Omega) (k : ℕ) : (run P σ ω k).1.length ≤ k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases run_succ_cases P σ ω k with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [h]; omega
    · rw [h]; simp; omega

lemma run_length_eq (ω : Omega) (k : ℕ) (hk : (run P σ ω k).2 ≠ ⊤) :
    (run P σ ω k).1.length = k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases run_succ_cases P σ ω k with ⟨h, _⟩ | ⟨h0, _, h⟩
    · exact absurd h hk
    · rw [h]; simp [ih h0]

lemma le_nextArrival (e : ℝ → Bool) (a ε : ℝ) : ENNReal.ofReal a ≤ nextArrival P e a ε :=
  le_iInf₂ fun _ ht => ENNReal.ofReal_le_ofReal ht.1

lemma run_time_mono_succ (ω : Omega) (k : ℕ) : (run P σ ω k).2 ≤ (run P σ ω (k + 1)).2 := by
  rw [run_succ_eq]
  by_cases h1 : (run P σ ω k).2 = ⊤
  · simp [h1]
  · by_cases h2 : nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤
    · simp [h1, h2]
    · simp only [h1, h2, if_false]
      calc (run P σ ω k).2 = ENNReal.ofReal (run P σ ω k).2.toReal := (ENNReal.ofReal_toReal h1).symm
        _ ≤ _ := le_nextArrival P _ _ _

lemma run_time_mono (ω : Omega) : Monotone (fun k => (run P σ ω k).2) :=
  monotone_nat_of_le_succ (run_time_mono_succ P σ ω)

lemma publicPart_append (h h' : AgentHistory) :
    publicPart (h ++ h') = publicPart h ++ publicPart h' := by
  simp [publicPart, List.filter_append]

lemma observedFlag_eq (ω : Omega) (k : ℕ) (hk : (run P σ ω (k + 1)).2 ≠ ⊤) :
    observedFlag P σ ω k = (!(ω k).2 || repFlag P σ ω k) := by
  rcases run_succ_cases P σ ω k with ⟨h, _⟩ | ⟨h0, _, h⟩
  · exact absurd h hk
  · unfold observedFlag arrival
    rw [h, List.getElem?_append_right (by rw [run_length_eq P σ ω k h0])]
    simp [run_length_eq P σ ω k h0]

/-- The public part after `k+1` arrivals. -/
lemma publicPart_run_succ (ω : Omega) (k : ℕ) :
    publicPart (run P σ ω (k + 1)).1 = publicPart (run P σ ω k).1 ++
      (if (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true then
        [((run P σ ω (k + 1)).2.toReal, (ω k).2)] else []) := by
  rcases run_succ_cases P σ ω k with ⟨h, h'⟩ | ⟨h0, h1, h⟩
  · simp [h, h']
  · rw [h, publicPart_append, observedFlag_eq P σ ω k h1]
    simp only [ne_eq, h1, not_false_eq_true, true_and]
    by_cases hb : (!(ω k).2 || repFlag P σ ω k) = true
    · simp [publicPart, hb]
    · simp only [Bool.not_eq_true] at hb
      simp [publicPart, hb]

end GenRun

/-! ### Tenure state along a general run -/

section GenTenure
variable (P : Params) (σ : Strategy) (wbar ju jo w : ℝ)

/-- Tenure state after the public part of the first `k` arrivals under `σ`. -/
noncomputable def gS (ω : Omega) (k : ℕ) : ℝ × ℝ × ℝ :=
  tenureState P wbar ju jo w (publicPart (run P σ ω k).1)

lemma gS_zero (ω : Omega) : gS P σ wbar ju jo w ω 0 = (w, 0, 0) := by
  simp [gS, run, publicPart, tenureState]

lemma gS_succ (ω : Omega) (k : ℕ) :
    gS P σ wbar ju jo w ω (k + 1) =
      if (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true then
        tStep P wbar ju jo (gS P σ wbar ju jo w ω k) ((run P σ ω (k + 1)).2.toReal, (ω k).2)
      else gS P σ wbar ju jo w ω k := by
  have hp := publicPart_run_succ P σ ω k
  unfold gS
  rw [hp, tenureState_eq_foldl, tenureState_eq_foldl, List.foldl_append]
  by_cases hc : (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]; rfl

lemma measurable_tStep_comp {f : Omega → ℝ × ℝ × ℝ} {g : Omega → ℝ × Bool}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => tStep P wbar ju jo (f ω) (g ω)) :=
  (measurable_tStep P wbar ju jo).comp (hf.prodMk hg)

lemma measurable_gS (hσ : IsMeasurableStrategy P σ) (k : ℕ) :
    Measurable (fun ω => gS P σ wbar ju jo w ω k) := by
  induction k with
  | zero => simp only [gS_zero]; exact measurable_const
  | succ k ih =>
    simp only [gS_succ]
    have hT := (hσ.2.2 (k + 1)).1
    have hO := (hσ.2.2 k).2
    have h1 : MeasurableSet ((fun ω => (run P σ ω (k + 1)).2) ⁻¹' {⊤}ᶜ) :=
      hT (measurableSet_singleton ⊤).compl
    have h2 : MeasurableSet ((fun ω => observedFlag P σ ω k) ⁻¹' {true}) :=
      hO (measurableSet_singleton true)
    have hset : MeasurableSet {ω | (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true} := by
      convert h1.inter h2 using 1
      ext ω; simp
    refine Measurable.ite hset ?_ ih
    · have hm : Measurable (fun ω : Omega => (ω k).2) :=
        measurable_snd.comp (measurable_pi_apply k)
      have hx : Measurable (fun ω : Omega =>
          (gS P σ wbar ju jo w ω k, ((run P σ ω (k + 1)).2.toReal, (ω k).2))) :=
        ih.prodMk ((ENNReal.measurable_toReal.comp hT).prodMk hm)
      show Measurable (fun ω : Omega => tStep P wbar ju jo (gS P σ wbar ju jo w ω k)
        ((run P σ ω (k + 1)).2.toReal, (ω k).2))
      exact measurable_tStep_comp P wbar ju jo ih
        ((ENNReal.measurable_toReal.comp hT).prodMk hm)

lemma termTime_gen (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) σ ω =
      ⨅ (k : ℕ), (if hitZero P wbar (gS P σ wbar ju jo w ω k).1 (gS P σ wbar ju jo w ω k).2.1 <
          (run P σ ω (k + 1)).2 then
        max (run P σ ω k).2
          (hitZero P wbar (gS P σ wbar ju jo w ω k).1 (gS P σ wbar ju jo w ω k).2.1) else ⊤) := by
  unfold termTime
  congr 1; ext k
  split_ifs with h
  · simp only [tenureContract, gS] at h ⊢
    rw [iInf_pos h]
  · simp only [tenureContract, gS] at h ⊢
    rw [iInf_neg h]

lemma measurable_termTime_gen (hσ : IsMeasurableStrategy P σ) :
    Measurable (fun ω => termTime P (tenureContract P wbar ju jo w) σ ω) := by
  simp only [termTime_gen]
  refine Measurable.iInf fun k => ?_
  have hg := measurable_gS P σ wbar ju jo w hσ k
  have hz : Measurable (fun ω => hitZero P wbar (gS P σ wbar ju jo w ω k).1
      (gS P σ wbar ju jo w ω k).2.1) :=
    (measurable_hitZero P wbar).comp (hg.fst.prodMk hg.snd.fst)
  refine Measurable.ite (measurableSet_lt hz (hσ.2.2 (k + 1)).1) ?_ measurable_const
  exact ((hσ.2.2 k).1).max hz

end GenTenure

/-! ### Counting arrivals -/

lemma ncard_monotone_eq_iff (a : ℕ → ℝ≥0∞) (ha : Monotone a) (x : ℝ≥0∞) (n : ℕ) :
    {k : ℕ | 0 < k ∧ a k ≤ x}.ncard = n ↔
      (n = 0 ∧ ∀ k, 0 < k → a k ≤ x) ∨ ((∀ k, 0 < k → k ≤ n → a k ≤ x) ∧ x < a (n + 1)) := by
  by_cases H : ∀ k, 0 < k → a k ≤ x
  · have hS : {k : ℕ | 0 < k ∧ a k ≤ x} = Set.Ioi 0 := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, H k h⟩⟩
    rw [hS, Set.Infinite.ncard (Set.Ioi_infinite 0)]
    constructor
    · intro h; exact Or.inl ⟨h.symm, H⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h.symm
      · exact absurd (H (n + 1) (Nat.succ_pos n)) (not_le.mpr h)
  · push Not at H
    have hex : ∃ m, x < a (m + 1) := by
      obtain ⟨k, hk, hk'⟩ := H
      exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
    classical
    set m := Nat.find hex with hm
    have hspec : x < a (m + 1) := Nat.find_spec hex
    have hmin : ∀ j < m, ¬ x < a (j + 1) := fun j hj => Nat.find_min hex hj
    have hS : {k : ℕ | 0 < k ∧ a k ≤ x} = Set.Icc 1 m := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        by_contra hlt; push Not at hlt
        exact absurd (lt_of_lt_of_le hspec (ha hlt)) (not_lt.mpr hk')
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        have := hmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk] at this
        exact not_lt.mp this
    rw [hS, Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc, Nat.add_sub_cancel]
    constructor
    · intro h
      subst h
      right
      refine ⟨fun k hk hk' => ?_, hspec⟩
      have := hmin (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at this
      exact not_lt.mp this
    · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
      · obtain ⟨k, hk, hk'⟩ := H
        exact absurd (h k hk) (not_le.mpr hk')
      · apply le_antisymm
        · exact Nat.find_min' hex h2
        · by_contra hlt; push Not at hlt
          exact absurd (h1 (m + 1) (Nat.succ_pos m) hlt) (not_le.mpr hspec)

lemma measurable_numArrivals (P : Params) (σ : Strategy) (hσ : IsMeasurableStrategy P σ) :
    Measurable (fun q : Omega × ℝ => numArrivals P σ q.1 q.2) := by
  refine measurable_to_countable' fun n => ?_
  have hT : ∀ k, Measurable (fun q : Omega × ℝ => (run P σ q.1 k).2) :=
    fun k => (hσ.2.2 k).1.comp measurable_fst
  have hx : Measurable (fun q : Omega × ℝ => ENNReal.ofReal q.2) :=
    ENNReal.measurable_ofReal.comp measurable_snd
  have hset : (fun q : Omega × ℝ => numArrivals P σ q.1 q.2) ⁻¹' {n} =
      ({q | n = 0} ∩ ⋂ k : ℕ, {q | 0 < k → (run P σ q.1 k).2 ≤ ENNReal.ofReal q.2}) ∪
      ((⋂ k : ℕ, {q | 0 < k → k ≤ n → (run P σ q.1 k).2 ≤ ENNReal.ofReal q.2}) ∩
        {q | ENNReal.ofReal q.2 < (run P σ q.1 (n + 1)).2}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, numArrivals, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ncard_monotone_eq_iff _ (run_time_mono P σ q.1) _ n
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => ?_)
    · by_cases hn : n = 0 <;> simp [hn]
    · by_cases hk : 0 < k
      · simp only [hk, true_implies]; exact measurableSet_le (hT k) hx
      · simp [hk]
  · refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_) (measurableSet_lt hx (hT _))
    by_cases hk : 0 < k ∧ k ≤ n
    · simp only [hk.1, hk.2, true_implies]; exact measurableSet_le (hT k) hx
    · rcases not_and_or.mp hk with hk | hk <;> simp [hk]

lemma payPath_tenure_gen (P : Params) (σ : Strategy) (wbar ju jo w : ℝ) (q : Omega × ℝ) :
    payPath P (tenureContract P wbar ju jo w) σ q.1 q.2 =
      if q.2 < 0 then 0 else (gS P σ wbar ju jo w q.1 (numArrivals P σ q.1 q.2)).2.2 := by
  unfold payPath
  split_ifs with h
  · rfl
  · simp [tenureContract, h, gS]

theorem tenureContract_measurable_gen (P : Params) (wbar ju jo w : ℝ) :
    IsMeasurableContract P (tenureContract P wbar ju jo w) := by
  intro σ hσ
  refine ⟨measurable_termTime_gen P σ wbar ju jo w hσ, ?_⟩
  simp only [payPath_tenure_gen]
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const ?_
  have hG : Measurable (fun p : (Omega × ℝ) × ℕ => (gS P σ wbar ju jo w p.1.1 p.2).2.2) :=
    measurable_from_prod_countable_left fun n =>
      ((measurable_gS P σ wbar ju jo w hσ n).snd.snd).comp measurable_fst
  exact hG.comp (measurable_id.prodMk (measurable_numArrivals P σ hσ))

end DoubleMoralHazard.Baseline

open DoubleMoralHazard.Baseline in
theorem solution (P : Params) (wbar ju jo w : ℝ) :
    IsMeasurableContract P (tenureContract P wbar ju jo w) :=
  tenureContract_measurable_gen P wbar ju jo w
