-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.conditionalMean_upper_tail
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:14:35.349337+00:00
-- url     : https://prove2.me/submissions/b52bc9a2-249d-4898-9165-2a47b1f54067

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory Filter QAlgorithms.Papers.Independent.Intake100.P61
open scoped ENNReal Topology
attribute [local instance] Classical.propDecidable Classical.decEq
namespace FiberProof
local instance sf : SFinite nonnegativeVolume := by unfold nonnegativeVolume; infer_instance
variable (p : ℝ × ℝ → ℝ≥0∞) (hp : Measurable p)
def slice (s : Set (ℝ × ℝ)) (x : ℝ) := ∫⁻ y, s.indicator p (x,y) ∂nonnegativeVolume
def moment (x : ℝ) := ∫⁻ y, ENNReal.ofReal y * p (x,y) ∂nonnegativeVolume
include hp
lemma measurableSlice {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    Measurable (slice p s) := (hp.indicator hs).lintegral_prod_right'
lemma integrateSlice {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    quadrantLaw p s = ∫⁻ x, slice p s x ∂nonnegativeVolume := by
  rw [quadrantLaw,withDensity_apply _ hs,← lintegral_indicator hs,
    lintegral_prod _ (hp.indicator hs).aemeasurable]
  rfl
lemma marginalFinite [IsProbabilityMeasure (quadrantLaw p)] :
    ∀ᵐ x ∂nonnegativeVolume, firstMarginalDensity p x < ⊤ := by
  apply ae_lt_top (hp.lintegral_prod_right' (ν:=nonnegativeVolume))
  rw [← lintegral_prod _ hp.aemeasurable]
  have h : quadrantLaw p Set.univ = 1 := measure_univ
  rw [quadrantLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [h]
  exact ENNReal.one_ne_top
lemma measurableMean : Measurable (densityConditionalMean p) := by
  have m : Measurable (firstMarginalDensity p) := hp.lintegral_prod_right'
  have h : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal z.2 *
      (p z / firstMarginalDensity p z.1)) := by
    simp only [div_eq_mul_inv]
    exact measurable_snd.ennreal_ofReal.mul (hp.mul (m.comp measurable_fst).inv)
  exact Measurable.ite ((measurableSet_eq_fun m measurable_const).union
    (measurableSet_eq_fun m measurable_const)) measurable_const h.lintegral_prod_right'
lemma scaled {x : ℝ} (hx : firstMarginalDensity p x < ⊤) (h0 : firstMarginalDensity p x ≠ 0) :
    densityConditionalMean p x * firstMarginalDensity p x = moment p x := by
  have m : Measurable (fun y : ℝ => p (x,y)) := hp.comp (measurable_const.prodMk measurable_id)
  simp only [densityConditionalMean,if_neg (not_or_intro h0 hx.ne),div_eq_mul_inv,← mul_assoc]
  rw [lintegral_mul_const (f:=fun y : ℝ => ENNReal.ofReal y * p (x,y)) _ (measurable_id.ennreal_ofReal.mul m),mul_assoc,
    ENNReal.inv_mul_cancel h0 hx.ne,mul_one]
  rfl
omit hp in
lemma sliceYes (P : ℝ → Prop) (x : ℝ) (h : P x) :
    slice p {z | P z.1} x = firstMarginalDensity p x := by
  unfold slice firstMarginalDensity
  exact lintegral_congr (fun y => Set.indicator_of_mem (show (x,y) ∈ {z : ℝ × ℝ | P z.1} from h) _)
omit hp in
lemma sliceNo (P : ℝ → Prop) (x : ℝ) (h : ¬ P x) :
    slice p {z | P z.1} x = 0 := by
  unfold slice
  simp [Set.indicator,h]

def rect (a : ℝ) (t : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {z | z.1 ≤ a ∧ t k ≤ z.2}
omit hp in
lemma rectSet (a : ℝ) (t : ℕ → ℝ) (k : ℕ) : MeasurableSet (rect a t k) :=
  (measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_const measurable_snd)

omit hp in
lemma bracket (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (y : ℝ) (hy : t 0 < y) :
    ∃ k, t k ≤ y ∧ y ≤ t (k+1) := by
  have h : ∃ k, y ≤ t k := (ht.eventually (eventually_ge_atTop y)).exists
  have e := Nat.find_spec h
  cases u : Nat.find h with
  | zero => rw [u] at e; exact absurd e hy.not_ge
  | succ k =>
    rw [u] at e
    exact ⟨k,le_of_not_ge (Nat.find_min h (show k < Nat.find h by omega)),e⟩

lemma momentBound (a : ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (x : ℝ) (hx : x ≤ a) :
    moment p x ≤ ENNReal.ofReal (t 0) * firstMarginalDensity p x +
      ∑' k, ENNReal.ofReal (t (k+1)) * slice p (rect a t k) x := by
  let g (k : ℕ) (y : ℝ) := ENNReal.ofReal (t (k+1)) * (rect a t k).indicator p (x,y)
  have m (k) : Measurable (g k) :=
    measurable_const.mul ((hp.indicator (rectSet a t k)).comp (measurable_const.prodMk measurable_id))
  have eq (k) : ENNReal.ofReal (t (k+1)) * slice p (rect a t k) x =
      ∫⁻ y, g k y ∂nonnegativeVolume :=
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have f : Measurable (fun y : ℝ => ENNReal.ofReal (t 0) * p (x,y)) :=
    measurable_const.mul (hp.comp (measurable_const.prodMk measurable_id))
  unfold firstMarginalDensity moment
  simp_rw [eq]
  rw [← lintegral_tsum (f:=g) (fun k => (m k).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left f]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : y ≤ t 0
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _).trans le_self_add
  obtain ⟨k,hk,hk'⟩ := bracket t ht y (lt_of_not_ge h)
  apply le_trans _ le_add_self
  apply le_trans _ (ENNReal.le_tsum (f:=fun j => g j y) k)
  unfold g
  rw [Set.indicator_of_mem (show (x,y) ∈ rect a t k from ⟨hx,hk⟩)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hk') _

lemma upperBound [IsProbabilityMeasure (quadrantLaw p)] (a b delta : ℝ) (hb : 0 ≤ b)
    (hd : 0 < delta) (t : ℕ → ℝ) (hz : t 0 = b) (ht : Tendsto t atTop atTop) :
    ENNReal.ofReal delta * quadrantLaw p {z | z.1 ≤ a ∧
      ENNReal.ofReal (b + delta) ≤ densityConditionalMean p z.1} ≤
    ∑' k, ENNReal.ofReal (t (k+1)) * quadrantLaw p (rect a t k) := by
  let P := fun x => x ≤ a ∧ ENNReal.ofReal (b+delta) ≤ densityConditionalMean p x
  have ms : MeasurableSet {z : ℝ × ℝ | P z.1} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const ((measurableMean p hp).comp measurable_fst))
  let g (k : ℕ) (x : ℝ) := ENNReal.ofReal (t (k+1)) * slice p (rect a t k) x
  have m (k) : Measurable (g k) :=
    measurable_const.mul (measurableSlice p hp (rectSet a t k))
  have eq (k) : ENNReal.ofReal (t (k+1)) * quadrantLaw p (rect a t k) =
      ∫⁻ x, g k x ∂nonnegativeVolume := by
    rw [integrateSlice p hp (rectSet a t k)]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [eq]
  rw [integrateSlice p hp ms,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_tsum (f:=g) (fun k => (m k).aemeasurable)]
  apply lintegral_mono_ae
  filter_upwards [marginalFinite p hp] with x hx
  by_cases h : P x
  · rw [sliceYes p P x h]
    by_cases h0 : firstMarginalDensity p x = 0
    · rw [h0,mul_zero]; exact bot_le
    have l := mul_le_mul_left h.2 (firstMarginalDensity p x)
    rw [scaled p hp hx h0,ENNReal.ofReal_add hb hd.le,add_mul] at l
    have u := momentBound p hp a t ht x h.1
    rw [hz] at u
    exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne) (l.trans u)
  · rw [sliceNo p P x h,mul_zero]; exact bot_le

end FiberProof
open FiberProof

theorem solution
    (p : ℝ × ℝ → ℝ≥0∞) (hp : Measurable p) [IsProbabilityMeasure (quadrantLaw p)]
    (a b delta : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hdelta : 0 < delta)
    (threshold : ℕ → ℝ) (hthreshold : ∀ k, 0 ≤ threshold k)
    (hmono : Monotone threshold) (hzero : threshold 0 = b)
    (hlim : Tendsto threshold atTop atTop) (eta : ℝ → ℝ≥0∞)
    (htail : ∀ k, quadrantLaw p {v | v.1 ≤ a ∧ threshold k ≤ v.2} ≤ eta (threshold k)) :
    quadrantLaw p {v | v.1 ≤ a ∧ ENNReal.ofReal (b + delta) ≤ densityConditionalMean p v.1} ≤
      (∑' k : ℕ, ENNReal.ofReal (threshold (k + 1)) * eta (threshold k)) /
        ENNReal.ofReal delta := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hdelta).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact (upperBound p hp a b delta hb hdelta threshold hzero hlim).trans
    (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (htail k) _)

end
