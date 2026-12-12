-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P28.conditional_renyi_jensen
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:53:23.366787+00:00
-- url     : https://prove2.me/submissions/42a2dbcf-b531-4b7b-8277-ff87ff552940

import Definitions.hex_f8.hex_0a.Def_QAlgorithms_Papers_Independent_Advance50_P28

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
open QAlgorithms.Papers.Independent.Advance50.P28

private theorem integral_pos_of_everywhere_pos {E : Type*} [MeasurableSpace E]
    {mu : Measure E} [IsProbabilityMeasure mu] {f : E → ℝ}
    (hf : Integrable f mu) (hpos : ∀ e, 0 < f e) : 0 < ∫ e, f e ∂mu := by
  have hsupp : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun e => (hpos e).ne'
  rw [integral_pos_iff_support_of_nonneg (fun e => (hpos e).le) hf, hsupp]
  simp

theorem solution {A E : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace E] (mu : Measure E) [IsProbabilityMeasure mu]
    (p : E → A → ℝ) (hp : IsConditionalLaw p) (s : ℝ) (hs : 0 < s) :
    conditionalPhi mu p (s / (1 + s)) ≤ -conditionalRenyiNumerator mu p s / (1 + s) ∧
    (conditionalPhi mu p (s / (1 + s)) = -conditionalRenyiNumerator mu p s / (1 + s) ↔
      ∃ c : ℝ, ∀ᵐ e ∂mu, fiberRenyi (p e) s = c) := by
  classical
  let f : E → ℝ := fun e => renyiPowerSum (p e) s
  let r : ℝ := 1 / (1 + s)
  have hs1 : 0 < 1 + s := by linarith
  have hr : 0 < r := one_div_pos.mpr hs1
  have hr1 : r < 1 := (div_lt_iff₀ hs1).2 (by linarith)
  have hf_pos (e : E) : 0 < f e := by
    have hsum : 0 < ∑ a, p e a := by rw [(hp.1 e).2]; exact zero_lt_one
    obtain ⟨a, ha, ha_pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun b _ => (hp.1 e).1 b)).1 hsum
    exact (Finset.sum_pos_iff_of_nonneg
      (fun b _ => Real.rpow_nonneg ((hp.1 e).1 b) _)).2
        ⟨a, ha, Real.rpow_pos_of_pos ha_pos _⟩
  have hf_le (e : E) : f e ≤ 1 := by
    calc
      f e = ∑ a, (p e a) ^ (1 + s) := rfl
      _ ≤ ∑ a, p e a := by
        apply Finset.sum_le_sum
        intro a ha
        have ha_le : p e a ≤ ∑ b, p e b :=
          Finset.single_le_sum (fun b _ => (hp.1 e).1 b) ha
        rw [(hp.1 e).2] at ha_le
        exact Real.rpow_le_self_of_le_one ((hp.1 e).1 a) ha_le (by linarith)
      _ = 1 := (hp.1 e).2
  have hf_meas : Measurable f := by
    change Measurable (fun e => ∑ a, (p e a) ^ (1 + s))
    exact Finset.measurable_fun_sum _ fun a _ =>
      (Real.continuous_rpow_const hs1.le).measurable.comp (hp.2 a)
  have hg_cont : Continuous (fun x : ℝ => x ^ r) := Real.continuous_rpow_const hr.le
  have hf_int : Integrable f mu := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun e => by simpa [Real.norm_eq_abs, abs_of_pos (hf_pos e)] using hf_le e)
  have hg_int : Integrable (fun e => f e ^ r) mu :=
    Integrable.of_bound (hg_cont.measurable.comp hf_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun e => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hf_pos e) r)]
        exact Real.rpow_le_one (hf_pos e).le (hf_le e) hr.le)
  have hmean_pos : 0 < ∫ e, f e ∂mu := integral_pos_of_everywhere_pos hf_int hf_pos
  have hroot_pos : 0 < ∫ e, f e ^ r ∂mu :=
    integral_pos_of_everywhere_pos hg_int fun e => Real.rpow_pos_of_pos (hf_pos e) r
  have hmean_root_pos : 0 < (∫ e, f e ∂mu) ^ r := Real.rpow_pos_of_pos hmean_pos r
  have hconc := Real.strictConcaveOn_rpow hr hr1
  have hmem : ∀ᵐ e ∂mu, f e ∈ Set.Ici (0 : ℝ) :=
    Eventually.of_forall fun e => (hf_pos e).le
  have hjensen := hconc.concaveOn.le_map_integral hg_cont.continuousOn isClosed_Ici hmem hf_int hg_int
  have hstrict := hconc.ae_eq_const_or_lt_map_average
    hg_cont.continuousOn isClosed_Ici hmem hf_int hg_int
  simp only [average_eq_integral] at hstrict
  have ht : 1 - s / (1 + s) = r := by
    dsimp [r]
    field_simp
    ring
  have ht_inv : 1 / r = 1 + s := by simp [r]
  have hphi : conditionalPhi mu p (s / (1 + s)) = Real.log (∫ e, f e ^ r ∂mu) := by
    rw [conditionalPhi, ht, ht_inv]
    rfl
  have hrenyi : -conditionalRenyiNumerator mu p s / (1 + s) =
      Real.log ((∫ e, f e ∂mu) ^ r) := by
    rw [conditionalRenyiNumerator, if_neg hs.ne', neg_neg, Real.log_rpow hmean_pos]
    dsimp [r]
    ring
  rw [hphi, hrenyi]
  refine ⟨(Real.log_le_log_iff hroot_pos hmean_root_pos).2 hjensen, ?_⟩
  constructor
  · intro heq
    have heq_int := Real.log_injOn_pos hroot_pos hmean_root_pos heq
    rcases hstrict with hconst | hlt
    · refine ⟨-Real.log (∫ e, f e ∂mu) / s, ?_⟩
      filter_upwards [hconst] with e he
      change -Real.log (f e) / s = _
      rw [he]
      rfl
    · exact (hlt.ne heq_int).elim
  · rintro ⟨c, hc⟩
    have hconst : ∀ᵐ e ∂mu, f e = Real.exp (-(s * c)) := by
      filter_upwards [hc] with e he
      change -Real.log (f e) / s = c at he
      have hlog : Real.log (f e) = -(s * c) := by
        linarith [(div_eq_iff hs.ne').1 he]
      rw [← hlog, Real.exp_log (hf_pos e)]
    rw [integral_congr_ae hconst, integral_congr_ae (hconst.mono fun e he =>
      congrArg (fun x : ℝ => x ^ r) he)]
    simp
