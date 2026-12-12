-- Prove2me | solution 1 for ExPostPrivacy.reverse_optional
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:29:22.043282+00:00
-- url     : https://prove2.me/submissions/2b5e4973-8067-4262-b301-fcfd9ac5a0a9

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

private def tick (m j : ℕ) : ℝ≥0 := ((j+1:ℕ) : ℝ≥0)/((m+1:ℕ) : ℝ≥0)
private def floorTick (m j : ℕ) (x : ℝ≥0) : ℝ≥0 :=
  ((min (j+1) (max 1 ⌊(x:ℝ)*(m+1)⌋₊) : ℕ) : ℝ≥0) / ((m+1:ℕ) : ℝ≥0)
private theorem tick_pos (m j : ℕ) : 0 < tick m j := by unfold tick; positivity
private theorem tick_lt (m j : ℕ) : tick m j < tick m (j+1) := by
  unfold tick
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (j+1)) (by positivity)
private theorem floorTick_pos (m j : ℕ) (x : ℝ≥0) : 0 < floorTick m j x := by
  unfold floorTick
  positivity
private theorem tick_iff (m j : ℕ) (x : ℝ≥0) :
    tick m j ≤ x ↔ j + 1 ≤ ⌊(x:ℝ)*(m+1)⌋₊ := by
  rw [← NNReal.coe_le_coe, tick, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast, div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_one, Nat.cast_add,
    Nat.cast_one, Nat.le_floor_iff (by positivity), Nat.cast_add, Nat.cast_one]
private theorem lo_eq (m j : ℕ) (x : ℝ≥0) (h : tick m j ≤ x) : floorTick m j x = tick m j := by
  unfold floorTick tick
  rw [min_eq_left (((tick_iff _ _ _).mp h).trans (le_max_right _ _))]
private theorem lo_succ (m j : ℕ) (x : ℝ≥0) (h : ¬ tick m (j+1) ≤ x) :
    floorTick m (j+1) x = floorTick m j x := by
  rw [tick_iff] at h
  have he : max 1 ⌊(x:ℝ)*(m+1)⌋₊ ≤ j+1 := by omega
  unfold floorTick
  rw [min_eq_right he, min_eq_right (he.trans (Nat.le_succ _))]

private theorem floorTick_lim {x : ℝ≥0} (hx : 0 < x) :
    Tendsto (fun m => floorTick m ((m+1)^2) x) atTop (𝓝 x) := by
  have hx' : (0:ℝ) < x := hx
  have hg : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hf := (tendsto_nat_floor_mul_div_atTop x.property).comp hg
  apply NNReal.tendsto_coe.mp
  refine hf.congr' ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (x:ℝ)),
    (hg.const_mul_atTop hx').eventually (eventually_ge_atTop (1:ℝ))] with m hm hm'
  have h1 : 1 ≤ ⌊(x:ℝ)*(m+1)⌋₊ := (Nat.one_le_floor_iff _).mpr hm'
  have h2 : ⌊(x:ℝ)*(m+1)⌋₊ ≤ (m+1)^2+1 := by
    have h := (Nat.floor_le (show 0 ≤ (x:ℝ)*(m+1) by positivity)).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [← sq] at h
    exact Nat.le_succ_of_le (by exact_mod_cast h)
  simp only [floorTick, NNReal.coe_div, NNReal.coe_natCast, max_eq_right h1, min_eq_right h2,
    Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one, Function.comp_apply]
  rfl
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (X : ℝ≥0 → Ω → ℝ) (C : ℝ)
    (hn : ∀ t : ℝ≥0, 0 < t → ∀ w, 0 ≤ X t w)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => X t w) (Set.Ioi 0))
    (hx : ∀ t : ℝ≥0, 0 < t → Measurable[reverseField B t] (X t) ∧
      Integrable (X t) μ ∧ (∫ w, X t w ∂μ) = C ∧
      ∀ s : ℝ≥0, 0 < s → s < t → ∀ A : Set Ω, MeasurableSet[reverseField B t] A →
        (∫ w in A, X s w ∂μ) = ∫ w in A, X t w ∂μ)
    (T : Ω → ℝ≥0) (hT : reverseStop B T) (hp : ∀ᵐ w ∂μ, 0 < T w) :
    Integrable (fun w => X (T w) w) μ ∧ (∫ w, X (T w) w ∂μ) ≤ C := by
  classical
  let Y := fun (m j : ℕ) w => X (floorTick m j (T w)) w
  have hY (m j : ℕ) : Integrable (Y m j) μ ∧ ∫ w, Y m j w ∂μ = C := by
    induction j with
    | zero =>
      have he : Y m 0 = X (tick m 0) := by
        funext w
        have h : 1 ≤ max 1 ⌊(T w:ℝ)*(m+1)⌋₊ := le_max_left _ _
        simp only [Y, floorTick, tick, Nat.zero_add, min_eq_left h]
      rw [he]
      exact ⟨(hx _ (tick_pos _ _)).2.1, (hx _ (tick_pos _ _)).2.2.1⟩
    | succ j ih =>
      let A := {w | tick m (j+1) ≤ T w}
      have hA : MeasurableSet[reverseField B (tick m (j+1))] A := hT.2 _ (tick_pos _ _)
      have hAm : MeasurableSet A := (measurable_pi_lambda (fun w (u : Set.Ici (tick m (j+1))) => B u.val w) (fun u => hm _)).comap_le _ hA
      have hi := (hx _ (tick_pos m (j+1))).2.1
      have hprev : Set.EqOn (Y m j) (X (tick m j)) A := by
        intro w hw
        unfold Y
        rw [lo_eq _ _ _ ((tick_lt m j).le.trans hw)]
      have he : Y m (j+1) = A.piecewise (X (tick m (j+1))) (Y m j) := by
        funext w
        by_cases hw : w ∈ A
        · rw [Set.piecewise_eq_of_mem _ _ _ hw]
          exact congrArg (fun s => X s w) (lo_eq _ _ _ hw)
        · rw [Set.piecewise_eq_of_notMem _ _ _ hw]
          exact congrArg (fun s => X s w) (lo_succ _ _ _ hw)
      rw [he]
      refine ⟨Integrable.piecewise hAm hi.integrableOn ih.1.integrableOn,?_⟩
      rw [integral_piecewise hAm hi.integrableOn ih.1.integrableOn,
        ← (hx _ (tick_pos m (j+1))).2.2.2 _ (tick_pos _ _) (tick_lt _ _) A hA,
        ← setIntegral_congr_fun hAm hprev, integral_add_compl hAm ih.1, ih.2]
  let G := fun m => Y m ((m+1)^2)
  let Z := fun w => X (T w) w
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun m => G m w) atTop (𝓝 (Z w)) := by
    filter_upwards [hc,hp] with w hw hw'
    exact (hw.continuousAt (Ioi_mem_nhds hw')).tendsto.comp (floorTick_lim hw')
  have hmG (m : ℕ) : Integrable (G m) μ := (hY m _).1
  have hmZ : AEStronglyMeasurable Z μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hmG m).aestronglyMeasurable) hlim
  have hnZ : 0 ≤ᵐ[μ] Z := hp.mono fun w h => hn _ h w
  have hnC : 0 ≤ C := (hx 1 zero_lt_one).2.2.1 ▸ integral_nonneg (hn 1 zero_lt_one)
  have hi (m : ℕ) : (∫⁻ w, ENNReal.ofReal (G m w) ∂μ) = ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmG m)
      (ae_of_all _ fun w => hn _ (floorTick_pos _ _ _) w)]
    exact congrArg ENNReal.ofReal (hY m _).2
  have hb : (∫⁻ w, ENNReal.ofReal (Z w) ∂μ) ≤ ENNReal.ofReal C := by
    have h := lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun m w => ENNReal.ofReal (G m w)) (fun m => (hmG m).aemeasurable.ennreal_ofReal)
    simp_rw [hi,liminf_const] at h
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hlim] with w hw
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hw).liminf_eq.symm.le
  constructor
  · refine ⟨hmZ, ?_⟩
    change (∫⁻ w, ‖Z w‖ₑ ∂μ) < ∞
    refine lt_of_le_of_lt ?_ (hb.trans_lt ENNReal.ofReal_lt_top)
    apply lintegral_mono_ae
    filter_upwards [hnZ] with w hw
    exact le_of_eq (by rw [← ofReal_norm, Real.norm_of_nonneg hw])
  · change (∫ w, Z w ∂μ) ≤ C
    rw [integral_eq_lintegral_of_nonneg_ae hnZ hmZ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal hnC).le
