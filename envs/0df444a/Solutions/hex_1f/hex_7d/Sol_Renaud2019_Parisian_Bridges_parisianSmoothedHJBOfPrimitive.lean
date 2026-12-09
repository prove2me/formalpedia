-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.parisianSmoothedHJBOfPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:36.862169+00:00
-- url     : https://prove2.me/submissions/a03c9777-3de9-45dc-9dca-c9950a480a8f

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e3.hex_a2.Thm_Renaud2019_Parisian_Bridges_continuousShiftIntegralBound
import Theorems.hex_44.hex_84.Thm_Renaud2019_Parisian_Bridges_killingPrimitiveLipschitz
import Theorems.hex_a3.hex_32.Thm_Renaud2019_Parisian_Bridges_continuousAntitoneAcrossOrigin
import Theorems.hex_c5.hex_ba.Thm_Renaud2019_Parisian_Bridges_averageDerivativeOffOrigin
import Theorems.hex_83.hex_52.Thm_Renaud2019_Parisian_Bridges_positiveAveragePrimitiveDominance
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g F ρ : ℝ → ℝ)
    (p q ε a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 < ε) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hρ : Measurable ρ) (hρn : ∀ t > 0, 0 ≤ ρ t)
    (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hFg : ContinuousOn (L.generator F) (Icc a b))
    (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    (M : ℝ) (hM : 0 ≤ M) (hGb : ∀ x, ‖g x‖ ≤ M)
    (hD : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt (L.generator F) (L.generator g x) x)
    (hHJB : ∀ x ∈ Ioo a b, x ≠ 0 → L.generator g x ≤ (q+(if x < 0 then p else 0))*g x)
    (hSmoothΓ : ∀ x ∈ Ioo a (b-ε),
      HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*(L.generator F (y+t)))
        (L.generator (fun y => ∫ t in Ioo 0 ε, ρ t*g (y+t)) x) x)
    (hρΓ : ∀ x ∈ Icc a (b-ε), IntegrableOn (fun t => ρ t*(L.generator F (x+t))) (Ioo 0 ε)) :
    ∀ x ∈ Ioo a (b-ε), L.generator (fun y => ∫ t in Ioo 0 ε, ρ t*g (y+t)) x ≤
        (q+(if x < 0 then p else 0))*(∫ t in Ioo 0 ε, ρ t*g (x+t)) := by
  let k (x : ℝ) := q+(if x < 0 then p else 0)
  let K (x : ℝ) := q*(∫ u in (0:ℝ)..x,g u)+p*(∫ u in (0:ℝ)..(min x 0),g u)
  let H (x : ℝ) := L.generator F x-K x
  have hk : Measurable k := measurable_const.add
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hkanti : Antitone k := by
    intro x y hxy
    by_cases h : y < 0
    · simp [k,h,hxy.trans_lt h]
    · by_cases hx : x < 0 <;> simp [k,h,hx,hp]
  obtain ⟨hl,hdK⟩ := Renaud2019.Parisian.Bridges.killingPrimitiveLipschitz g hg M p q hM hGb hp hq
  have hK : LipschitzWith (((p+q)*M).toNNReal) K := hl
  have hbK : ∀ y ≠ 0, HasDerivAt K (k y*g y) y := hdK
  have hmK : Continuous K := hK.continuous
  have hmH : ContinuousOn H (Icc a b) := hFg.sub hmK.continuousOn
  have hAH : AntitoneOn H (Icc a b) := Renaud2019.Parisian.Bridges.continuousAntitoneAcrossOrigin
    a b ha hb H hmH (fun y hy hy₀ => ⟨_,sub_nonpos.mpr (hHJB y hy hy₀),(hD y hy hy₀).sub
      (hbK y hy₀)⟩)
  have hI_cont (s : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun t => ρ t*f (s+t)) (Ioo 0 ε) :=
    (Renaud2019.Parisian.Bridges.continuousShiftIntegralBound f ρ ε hf hρ hρI).1 s
  have hI_K (s : ℝ) : IntegrableOn (fun t => ρ t*K (s+t)) (Ioo 0 ε) := hI_cont s K hmK
  have hI_H (s : ℝ) (hs : s ∈ Icc a (b-ε)) :
      IntegrableOn (fun t => ρ t*H (s+t)) (Ioo 0 ε) := by
    have hE : (fun t => ρ t*H (s+t)) = fun t => ρ t*(L.generator F (s+t))-ρ t*K (s+t) := by
      funext t
      unfold H
      ring
    rw [hE]
    exact (hρΓ s hs).sub (hI_K s)
  intro x hx
  have hI_kg : IntegrableOn (fun t => ρ t*(k (x+t)*g (x+t))) (Ioo 0 ε) := by
    have hI : IntegrableOn (fun t => (|ρ t| * M)*(p+q)) (Ioo 0 ε) :=
      (hρI.abs.mul_const M).mul_const (p+q)
    apply hI.mono' (hρ.mul ((hk.mul hg.measurable).comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    have Hk : 0 ≤ k (x+t) ∧ k (x+t) ≤ p+q := by
      unfold k
      split <;> constructor <;> linarith
    change ‖ρ t*(k (x+t)*g (x+t))‖ ≤ (|ρ t| * M)*(p+q)
    simp only [norm_mul,Real.norm_eq_abs (ρ t),Real.norm_eq_abs (k (x+t)),abs_of_nonneg Hk.1]
    calc
      _ = |ρ t| * ‖g (x+t)‖*k (x+t) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hGb _) (abs_nonneg _)) Hk.2 Hk.1
        (mul_nonneg (abs_nonneg _) hM)
  have hA := Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin K (fun y => k y*g y) ρ
    (((p+q)*M).toNNReal) hK (hk.mul hg.measurable) hρ ε x hρI (hI_K x) hbK
  have hA' := (hSmoothΓ x hx).sub hA
  have he : (fun y => ∫ t in Ioo 0 ε, ρ t*H (y+t)) =ᶠ[𝓝 x]
      fun y => (∫ t in Ioo 0 ε,ρ t*(L.generator F (y+t))) - ∫ t in Ioo 0 ε,ρ t*K (y+t) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    rw [← integral_sub (hρΓ y hy) (hI_K y)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    unfold H
    ring
  exact Renaud2019.Parisian.Bridges.positiveAveragePrimitiveDominance a b ε x hx H g k ρ hAH hgn
    hkanti hρn hI_H (hI_cont x g hg) hI_kg _ (hA'.congr_of_eventuallyEq he)
