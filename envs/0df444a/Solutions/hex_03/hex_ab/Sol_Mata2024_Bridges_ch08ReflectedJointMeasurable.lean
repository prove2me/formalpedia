-- Prove2me | solution 1 for Mata2024.Bridges.ch08ReflectedJointMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:31.689227+00:00
-- url     : https://prove2.me/submissions/5fe5d51b-2f75-432f-9f55-ba36d15280dc

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_be.hex_da.Thm_Mata2024_Bridges_ch08ReflectedClocksCoordinate
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (X : ℝ≥0→Ω→ℝ) (hXa : Adapted F X) (hX : ∀ ω, IsCadlag (fun t => X t ω)) (h0 : ∀ ω,X 0 ω=0)
    (b x : ℝ) (hx : x∈Icc 0 b) :
    Measurable (fun p : ℝ≥0×Ω => reflectAtSup X (b-x) p.1 p.2) ∧
    Measurable (fun ω => (reflectedSupExit X (b-x) b ω:ℝ≥0∞)) ∧
    Measurable (fun p : ℝ≥0×Ω => reflectAtInf X (b-x) p.1 p.2) ∧
    Measurable (fun ω => (reflectedInfExit X (b-x) b ω:ℝ≥0∞)) := by
  let NX (t : ℝ≥0) (ω : Ω) := -X t ω
  let S (Z : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) :=
    max (b-x) (LevyExtrema.SBA.runSup (fun u => Z u ω) t)-Z t ω
  obtain ⟨hU,hI,_,_⟩ := Mata2024.Bridges.ch08ReflectedClocksCoordinate X b x hx h0
  have K (Z : ℝ≥0→Ω→ℝ) (hZa : Adapted F Z) (hZ : ∀ ω,IsCadlag (fun t => Z t ω))
      (hZ0 : ∀ ω,Z 0 ω=0) :
      Measurable (fun p : ℝ≥0×Ω => S Z p.1 p.2) ∧
      Measurable (fun ω => (tauPlus (S Z) b ω : ℝ≥0∞)) := by
    have H := Noba2021.Bridges.adaptedRunningSupFromCadlag F Z hZa hZ hZ0
    have hA : Adapted F (S Z) := fun t => (measurable_const.max (H t)).sub (hZa t)
    have hRC (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => S Z s ω) (Ici t) t :=
      (continuousWithinAt_const.max ((Noba2021.Bridges.runningSupForCadlag
        (fun s => Z s ω) (hZ ω) (hZ0 ω)).2.2 t)).sub ((hZ ω t).1)
    have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation (S Z)
      (fun t => (hA t).mono (F.le t) le_rfl) hRC
    obtain ⟨C,hC,_,he⟩ := Noba2021.Bridges.rawStrictPassageClockStopping b
    let V (ω : Ω) := C (fun t => S Z t ω)
    have hm : Measurable V := hC.comp (measurable_pi_lambda _ (fun t => (hA t).mono (F.le t) le_rfl))
    have e (ω : Ω) : V ω=tauPlus (S Z) b ω := by
      have hh := he (fun t => S Z t ω) (hRC ω)
      unfold V
      rw [hh]
      unfold Noba2021.firstAbove tauPlus
      congr 1
      ext t
      simp only [mem_setOf_eq]
      aesop
    exact ⟨hJ,(by rw [←funext e]; exact hm)⟩
  have hNX (ω : Ω) : IsCadlag (fun t => NX t ω) := by
    intro t
    obtain ⟨a,ha⟩ := (hX ω t).2
    exact ⟨(hX ω t).1.neg,-a,ha.neg⟩
  have hXeq : S X=reflectAtSup X (b-x) := by
    funext t ω
    have H := hU t ω
    change b-S X t ω=b-reflectAtSup X (b-x) t ω at H
    linarith
  have hNeq : S NX=reflectAtInf X (b-x) := by
    funext t ω
    have H := hI t ω
    change b-S NX t ω=b-reflectAtInf X (b-x) t ω at H
    linarith
  have A := K X hXa hX h0
  have B := K NX (fun t => (hXa t).neg) hNX (fun ω => by simp [NX,h0])
  rw [hXeq] at A
  rw [hNeq] at B
  exact ⟨A.1,A.2,B.1,B.2⟩
