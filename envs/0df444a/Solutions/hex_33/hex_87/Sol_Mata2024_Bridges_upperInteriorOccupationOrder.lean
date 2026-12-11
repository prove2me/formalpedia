-- Prove2me | solution 1 for Mata2024.Bridges.upperInteriorOccupationOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:57.5103+00:00
-- url     : https://prove2.me/submissions/cbb19031-47ea-4db7-9c51-02681ee5e72f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_00.hex_90.Thm_Mata2024_Bridges_upperOccupationMeasurableVersions
import Theorems.hex_ca.hex_53.Thm_Mata2024_Bridges_occupationProductRealBounded
import Theorems.hex_96.hex_e3.Thm_Mata2024_Bridges_upperAndKillOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b α C x y : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (hx : x∈Ioc 0 b) (hy : y∈Ioc 0 b) (hxy : x≤y)
    (f : ℝ→ℝ) (hf : Monotone f) (hn : ∀ t, 0≤f t) (hB : ∀ t, ‖f t‖≤C) (weak : Bool) :
    let A (z : ℝ) := occupation P α (upper M b z)
      (if weak then weakBelow (upper M b z) 0 else strictBelow (upper M b z) 0) f
    0 ≤ A x ∧ A x ≤ A y := by
  dsimp only
  let T (u : ℝ) := if weak then weakBelow (upper M b u) 0 else strictBelow (upper M b u) 0
  let O (u : ℝ) := occupation P α (upper M b u) (T u) f
  change 0 ≤ O x ∧ O x ≤ O y
  obtain ⟨V,Z,S,W,hmV,hmZ,hV,hZ,hSW⟩ := Mata2024.Bridges.upperOccupationMeasurableVersions M hM b hb
  let J (u : ℝ) (p : Ω×ℝ) := min (u+V p) (b-Z p.2.toNNReal p.1)
  let Ck (u : ℝ) := if weak then W u else S u
  let μ := P.prod (volume.restrict (Ici (0:ℝ)))
  let K (u : ℝ) (p : Ω×ℝ) := if (p.2.toNNReal : WithTop ℝ≥0) < Ck u p.1 then
    Real.exp (-α*p.2)*f (J u p) else 0
  have hData (u : ℝ) (hu : u∈Ioc 0 b) :
      Measurable (fun ω => (Ck u ω : ℝ≥0∞)) ∧
        ∀ᵐ ω ∂P, (∀ t : ℝ, upper M b u t.toNNReal ω = J u (ω,t)) ∧ T u ω=Ck u ω := by
    obtain ⟨hSm,hWm,ho⟩ := hSW u hu
    cases weak
    · exact ⟨hSm,ho.mono (fun _ h => ⟨h.1,h.2.1⟩)⟩
    · exact ⟨hWm,ho.mono (fun _ h => ⟨h.1,h.2.2⟩)⟩
  have Wt (u : ℝ) (hu : u∈Ioc 0 b) : Integrable (K u) μ ∧ O u = ∫ p,K u p ∂μ := by
    have H := hData u hu
    have Jm : Measurable (J u) := (measurable_const.add hmV).min (measurable_const.sub hmZ)
    obtain ⟨_,hI,_,hEq⟩ := Mata2024.Bridges.occupationProductRealBounded P α hα
      (upper M b u) (J u) (T u) (Ck u) f C hC hf.measurable hB Jm H.1 H.2
    exact ⟨hI,hEq⟩
  rw [(Wt x hx).2,(Wt y hy).2]
  constructor
  · apply integral_nonneg
    intro p
    change 0 ≤ K x p
    by_cases h : (p.2.toNNReal:WithTop ℝ≥0)<Ck x p.1
    · simpa only [K,if_pos h] using mul_nonneg (Real.exp_nonneg (-α*p.2)) (hn (J x p))
    · simp only [K,if_neg h,le_rfl]
  · have hh := (hData x hx).2.and (hData y hy).2
    have H := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume.restrict (Ici (0:ℝ)))).ae hh
    apply integral_mono_ae (Wt x hx).1 (Wt y hy).1
    filter_upwards [H] with p hp
    have HC := Mata2024.Bridges.upperAndKillOrder M b x y hxy p.1
    have hJ : J x p ≤ J y p := by
      obtain ⟨ω,t⟩ := p
      rw [← hp.1.1 t,← hp.2.1 t]
      exact HC.1 _
    have hc : Ck x p.1 ≤ Ck y p.1 := by
      rw [← hp.1.2,← hp.2.2]
      cases weak
      · exact HC.2.1
      · exact HC.2.2
    by_cases h : (p.2.toNNReal:WithTop ℝ≥0)<Ck x p.1
    · have h' := h.trans_le hc
      simpa only [K,if_pos h,if_pos h'] using
        mul_le_mul_of_nonneg_left (hf hJ) (Real.exp_nonneg (-α*p.2))
    · rw [show K x p=0 from if_neg h]
      unfold K
      split_ifs
      · exact mul_nonneg (Real.exp_nonneg _) (hn _)
      · exact le_rfl
