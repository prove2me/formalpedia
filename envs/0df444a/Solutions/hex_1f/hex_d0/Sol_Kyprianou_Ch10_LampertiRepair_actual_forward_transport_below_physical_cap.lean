-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_transport_below_physical_cap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:18:23.238364+00:00
-- url     : https://prove2.me/submissions/4466b682-10ec-42d7-985e-4f9d8fa1f3fe

import Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
import Theorems.hex_61.hex_48.Thm_Kyprianou_Ch10_LampertiRepair_finite_forward_reciprocal_clock_transports_exponential
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w)) (b q : Time)
    (hb : Clock.reciprocal X.path w b ≠ ⊤)
    (hk : (b : Mass) ≤ kill w) (hτ : (b : Mass) ≤ Levy.firstStrictNegative X.path w) :
    let A := Clock.reciprocal X.path w
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill w
      then Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) else 0
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
      ∫ s in Ioc (0 : ℝ) (A b).toReal, G (lampertiForward X kill w (Real.toNNReal s)) := by
  let A := Clock.reciprocal X.path w
  let τ := Levy.firstStrictNegative X.path w
  let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill w
      then Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) else 0
  let G (z : Mass) := z.toReal * (expNegMass q z).toReal
  let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toNNReal
  have hP : (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
      ∫ r in Ioc (0 : ℝ) (b : ℝ), Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have H : Real.toNNReal r < b := NNReal.coe_lt_coe.mp (by
      rw [Real.coe_toNNReal _ hr.1.le]; exact hr.2)
    simp only [L,if_pos ((ENNReal.coe_lt_coe.mpr H).trans_le hk)]
  have hT := Kyprianou.Ch10.LampertiRepair.finite_forward_reciprocal_clock_transports_exponential (fun t => X.path t w) hX b q hb
  change (∫ r in Ioc (0 : ℝ) (b : ℝ), Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w))) =
    ∫ s in Ioc (0 : ℝ) (A b).toReal, X.path (g s) w *
      Real.exp (-((q : ℝ)*X.path (g s) w)) at hT
  change (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
    ∫ s in Ioc (0 : ℝ) (A b).toReal, G (lampertiForward X kill w (Real.toNNReal s))
  rw [hP,hT,Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  let θ := Clock.inverse A (ENNReal.ofReal s)
  have hSmall : ENNReal.ofReal s < A b := by
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hb).mp (by
      rw [ENNReal.toReal_ofReal hs.1.le]
      exact hs.2)
  have hθ : θ < (b : Mass) := (Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation (fun t _ => Clock.positiveReciprocal (X.path t w))
    (ENNReal.ofReal s) b).mpr hSmall
  have hFin : θ ≠ ⊤ := ne_top_of_lt hθ
  have hPos : 0 ≤ X.path θ.toNNReal w := by
    by_contra! h
    have hDown : τ ≤ θ := sInf_le ⟨hFin,h⟩
    exact (hθ.trans_le hτ).not_ge hDown
  have hC : (Real.toNNReal s : Mass) = ENNReal.ofReal s := ENNReal.ofNNReal_toNNReal s
  have hLam : lampertiForward X kill w (Real.toNNReal s) = ENNReal.ofReal (X.path θ.toNNReal w) := by
    unfold lampertiForward
    simp only [hC,← show A = Clock.reciprocal X.path w from rfl,← show τ = Levy.firstStrictNegative X.path w from rfl]
    change (if kill w ≠ ⊤ ∧ kill w ≤ θ then ⊤ else
      if τ ≠ ⊤ ∧ τ ≤ θ then 0 else if θ = ⊤ then ⊤ else ENNReal.ofReal (X.path θ.toNNReal w)) = _
    rw [if_neg (fun h => (hθ.trans_le hk).not_ge h.2),
      if_neg (fun h => (hθ.trans_le hτ).not_ge h.2),if_neg hFin]
  change X.path (min θ (b : Mass)).toNNReal w * _ = G (lampertiForward X kill w (Real.toNNReal s))
  rw [hLam]
  rw [min_eq_left hθ.le]
  have hg : g s = θ.toNNReal := congrArg ENNReal.toNNReal (min_eq_left hθ.le)
  rw [hg]
  simp only [G,expNegMass,ENNReal.ofReal_ne_top,if_false,ENNReal.toReal_ofReal hPos,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
