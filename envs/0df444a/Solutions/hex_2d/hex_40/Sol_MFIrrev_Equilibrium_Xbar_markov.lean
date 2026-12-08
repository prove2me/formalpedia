-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:39:15.997422+00:00
-- url     : https://prove2.me/submissions/fef05d55-cc76-427f-b565-d5fd36278428

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_08.hex_be.Thm_MFIrrev_Equilibrium_setting_markov_M
import Theorems.hex_de.hex_c4.Thm_MFIrrev_Equilibrium_sigSq_functional
import Theorems.hex_b9.hex_11.Thm_MFIrrev_Equilibrium_ito_M_martingale

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevXM
open MFIrrev.Equilibrium

noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]


lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)



/-- The regime path stopped at a deterministic time `u` is jointly measurable. -/
lemma epsStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω' => g (ε (min p.1.toNNReal u) p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω' => g (ε (min (kk n (fl n p.1)) u) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) (fun k => ?_)
      show Measurable fun y => g (ε (min (kk n k) u) y)
      exact (measurable_of_countable g).comp (hA _ (min_le_right _ _))
    have h2 : Measurable (fun p : ℝ × Ω' => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2))
      (f := fun p : ℝ × Ω' => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge p.1.toNNReal u with hlt | hge
  · obtain ⟨h, hh, hc⟩ := hrc p.2 p.1.toNNReal
    have hev1 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < u :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt)
    have hev2 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < p.1.toNNReal + h :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hh))
    filter_upwards [hev1, hev2] with n hn1 hn2
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_left hn1.le, min_eq_left hlt.le,
      hc (kk n (fl n p.1)) (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1)) hn2]
  · refine Eventually.of_forall fun n => ?_
    have : u ≤ kk n (fl n p.1) :=
      hge.trans (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1))
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_right this, min_eq_right hge]

/-- `ω ↦ ∫₀ᵘ g(ε_s ω) ds` is measurable for any σ-algebra making `ε_t`, `t ≤ u`, measurable. -/
lemma intStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) :
    Measurable (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) := by
  have he : (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) =
      fun ω => ∫ s in Ioc (0 : ℝ) u, g (ε (min s.toNNReal u) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [min_eq_left this]
  rw [he]
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω') (s : ℝ) => g (ε (min s.toNNReal u) ω)) :=
    ((epsStop_meas ε u hA hrc g).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) u))).measurable


theorem xbar_markov_main (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) {γ : Type} [MeasurableSpace γ]
    (Z : Ω → γ) (hZ : Measurable[S.ℱ ((a : ℝ≥0) / 2 ^ p)] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
  set s : ℝ≥0 := (a : ℝ≥0) / 2 ^ p with hs
  obtain ⟨SF, hSFm, hSF⟩ := sigSq_functional m P S hS
  have hM : Measurable[S.ℱ s] (S.M s) := ((ito_M_martingale m P S hS).1.1 s).measurable
  have hSig : Measurable[S.ℱ s] (fun ω => sigSqInt m S s ω) :=
    @intStop_meas Ω (S.ℱ s) S.ε s (fun t ht => (hS.2.2.2.1.1 t).mono (S.ℱ.mono ht) le_rfl)
      hS.2.2.2.1.2.1 (fun j => m.σ j ^ 2)
  have hX : Measurable[S.ℱ s] (fun ω => Xbar m S x s ω) := by
    unfold Xbar
    exact measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.add (hSig.div_const 2)).add hM))
  set Z'' : Ω → γ × ℝ := fun ω => (Z ω, Xbar m S x s ω) with hZ''
  have hZ''m : Measurable[S.ℱ s] Z'' := hZ.prodMk hX
  set Φ'' : γ × ℝ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞ := fun zy w e =>
    Φ zy.1 (fun r => zy.2 * Real.exp (-(m.δ * r) + SF e r / 2 + w r)) e with hΦ''
  have hΦ''m : Measurable fun q : (γ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) =>
      Φ'' q.1 q.2.1 q.2.2 := by
    have hpath : Measurable fun q : (γ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) =>
        (fun r : ℝ≥0 => q.1.2 * Real.exp (-(m.δ * r) + SF q.2.2 r / 2 + q.2.1 r)) := by
      refine measurable_pi_lambda _ fun r => ?_
      have h1 : Measurable fun q : (γ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => SF q.2.2 r :=
        (measurable_pi_apply r).comp (hSFm.comp (measurable_snd.comp measurable_snd))
      have h2 : Measurable fun q : (γ × ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => q.2.1 r :=
        (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)
      exact (measurable_snd.comp measurable_fst).mul (Real.measurable_exp.comp
        ((measurable_const.add (h1.div_const 2)).add h2))
    exact hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
      (hpath.prodMk (measurable_snd.comp measurable_snd)))
  have hL : ∀ ω, Φ (Z ω) (fun r => Xbar m S x (s + r) ω) (fun r => S.ε (s + r) ω) =
      Φ'' (Z'' ω) (fun r => S.M (s + r) ω - S.M s ω) (fun r => S.ε (s + r) ω) := by
    intro ω
    simp only [hΦ'', hZ'']
    congr 1
    funext r
    have h := hSF ω s r
    unfold Xbar
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [NNReal.coe_add]
    linarith
  rw [lintegral_congr hL, setting_markov_M m P S hS a p Z'' hZ''m Φ'' hΦ''m]
  refine Finset.sum_congr rfl fun j _ => lintegral_congr fun ω => lintegral_congr fun ω' => ?_
  simp only [hΦ'', hZ'']
  congr 1
  funext r
  have h := hSF ω' 0 r
  simp only [zero_add] at h
  have h0 : sigSqInt m S 0 ω' = 0 := by simp [sigSqInt]
  rw [h0, sub_zero] at h
  unfold Xbar
  rw [h]

end MFIrrevXM

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) {γ : Type} [MeasurableSpace γ]
    (Z : Ω → γ) (hZ : Measurable[S.ℱ ((a : ℝ≥0) / 2 ^ p)] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P :=
  MFIrrevXM.xbar_markov_main m P S hS a p x Z hZ Φ hΦ
