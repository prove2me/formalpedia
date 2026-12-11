-- Prove2me | solution 1 for Mata2024.Bridges.upperOccupationMeasurableVersions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:40:29.70443+00:00
-- url     : https://prove2.me/submissions/038440f8-e21e-4538-b0d0-c928c65feecd

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_de.hex_e6.Thm_Mata2024_Bridges_positiveLeftApproximationSequence
import Theorems.hex_8b.hex_bd.Thm_Mata2024_Bridges_candidateWeakDrawdownData
import Theorems.hex_45.hex_73.Thm_Mata2024_Bridges_upperKillMinFormula
import Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Theorems.hex_f6.hex_f8.Thm_Mata2024_Bridges_reflectedStartMinOfRawAndTop
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) :
    ∃ (V : Ω×ℝ→ℝ) (D : ℝ≥0→Ω→ℝ) (S W : ℝ→Ω→WithTop ℝ≥0),
      Measurable V ∧ Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ᵐ ω ∂P, ∀ t, V (ω,t) = M.X t.toNNReal ω) ∧
      (∀ᵐ ω ∂P, ∀ t, upper M b b t ω = b-D t ω) ∧
      ∀ x∈Ioc 0 b, Measurable (fun ω => (S x ω : ℝ≥0∞)) ∧
        Measurable (fun ω => (W x ω : ℝ≥0∞)) ∧
        ∀ᵐ ω ∂P, (∀ t, upper M b x t.toNNReal ω = min (x+V (ω,t)) (b-D t.toNNReal ω)) ∧
          strictBelow (upper M b x) 0 ω=S x ω ∧ weakBelow (upper M b x) 0 ω=W x ω := by
  obtain ⟨bs,_,hbL,hbM,hbT⟩ := Mata2024.Bridges.positiveLeftApproximationSequence b hb
  obtain ⟨D,T,hmD,hmT,hmW,_,_,_,hWeak,hStrict⟩ :=
    Mata2024.Bridges.candidateWeakDrawdownData M b hb bs hbM hbL hbT
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  let R (x : ℝ) (ω : Ω) := firstBelow (fun t v => x+M.X t v) 0 ω
  let S (x : ℝ) (ω : Ω) := min (R x ω) (Noba2021.firstAbove D b ω)
  let W (x : ℝ) (ω : Ω) := min (R x ω) (T ω)
  have hB := hStrict.mono (fun _ h => h b hb.le)
  refine ⟨V,D,S,W,hmV,hmD,hV,hB.mono (fun _ h => h.1),?_⟩
  intro x hx
  have hmR : Measurable (fun ω => (R x ω : ℝ≥0∞)) :=
    (Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x).2
  refine ⟨hmR.min (hmT b),hmR.min hmW,?_⟩
  have hR := Mata2024.Bridges.rawShiftedLowerClockContinuity M hM x hx.1
  filter_upwards [hV,hB,hWeak,hR] with ω ho hbs hbw hr
  have hRaw : strictBelow (fun t v => x+M.X t v) 0 ω = R x ω := by
    exact Mata2024.Bridges.rawStrictBelowIgnoresTimeZero M.X ω x 0 (by
      simp only [congrFun M.levy.start_zero ω,add_zero]; exact hx.1.le)
  have H := Mata2024.Bridges.upperKillMinFormula M b x hx.2 ω
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [Mata2024.Bridges.reflectedStartMinOfRawAndTop M b x hx.2,ho t,hbs.1]
  · rw [H.1,hRaw,hbs.2]
  · rw [H.2,hr.2,hRaw,hbw.2]
