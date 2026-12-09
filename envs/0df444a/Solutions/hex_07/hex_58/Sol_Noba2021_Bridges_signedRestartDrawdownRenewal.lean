-- Prove2me | solution 1 for Noba2021.Bridges.signedRestartDrawdownRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:29:29.647198+00:00
-- url     : https://prove2.me/submissions/687203d4-9299-4e42-b3c5-82589c7a71b4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_f8.hex_f8.Thm_Noba2021_Bridges_restartDrawdownStoppingTime
import Theorems.hex_6e.hex_e7.Thm_Noba2021_Bridges_stoppedDiscountRenewal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (q a m : ℝ) (hq : 0 < q) (ha : 0 ≤ a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧
      (∀ ω, τ ω = ⊤ → T ω = ⊤) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = (s:WithTop ℝ≥0) →
        let L : ℝ≥0∞ := A (fun u => m*(M.X (s+u) ω-M.X s ω))
        (T ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
      (∫ ω, disc q (T ω) ∂P) =
        (∫ ω, disc q (τ ω) ∂P)*(∫ ω, disc q (A (fun u => m*M.X u ω)) ∂P) := by
  dsimp only
  let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
  obtain ⟨Z,hA,h0,hC,hE⟩ := Noba2021.Bridges.adaptedCadlagModification M
  let Y (t : ℝ≥0) (ω : Ω) := m*Z t ω
  have hYC (ω : Ω) : IsCadlag (fun t => Y t ω) := by
    intro t
    obtain ⟨v,hv⟩ := (hC ω t).2
    exact ⟨((hC ω t).1).const_mul m,⟨m*v,hv.const_mul m⟩⟩
  have hY0 (ω : Ω) : Y 0 ω = 0 := by simp [Y,h0]
  have hYA : Adapted F Y := fun t => measurable_const.mul (hA t)
  obtain ⟨T,hT,hInf,hD⟩ :=
    Noba2021.Bridges.restartDrawdownStoppingTime M Y hYA hYC τ hτ a ha
  have hPath : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = (s:WithTop ℝ≥0) →
      let L : ℝ≥0∞ := A (fun u => m*(M.X (s+u) ω-M.X s ω))
      (T ω:ℝ≥0∞)=(s:ℝ≥0∞)+L := by
    filter_upwards [hE] with ω ho
    intro s hs
    have H := hD ω s hs
    dsimp only at H
    have he : (fun u => Y (s+u) ω-Y s ω) = fun u => m*(M.X (s+u) ω-M.X s ω) := by
      funext u
      simp only [Y,ho]
      ring
    change (T ω:ℝ≥0∞) = (s:ℝ≥0∞)+(show ℝ≥0∞ from A (fun u => Y (s+u) ω-Y s ω)) at H
    simpa only [he] using H
  refine ⟨T,hT,hInf,hPath,?_⟩
  obtain ⟨K,hKm,hK⟩ := Noba2021.Bridges.measurableReflectedExitFunctional 0 a le_rfl
  let D (p : ℝ≥0 → ℝ) : WithTop ℝ≥0 := K (fun t => m*p t)
  have hDm : Measurable D := hKm.comp
    (measurable_pi_lambda _ (fun t => measurable_const.mul (measurable_pi_apply t)))
  have hAeq (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (hp0 : p 0=0) :
      K p = (A p:ℝ≥0∞) := by
    rw [hK _ hp hp0]
    unfold A
    have H (t : ℝ≥0) : max 0 (LevyExtrema.SBA.runSup p t) = LevyExtrema.SBA.runSup p t :=
      max_eq_right (((Noba2021.Bridges.runningSupForCadlag p hp hp0).2.1 t).2)
    simp only [H]
    rfl
  have H := Noba2021.Bridges.stoppedDiscountRenewal M τ hτ D hDm q hq
  dsimp only at H
  have hProd : (fun ω => disc q (D (fun u => M.X u ω))) =ᵐ[P]
      fun ω => disc q (A (fun u => m*M.X u ω)) := by
    filter_upwards [hE] with ω ho
    have he : (fun u => m*M.X u ω) = fun u => Y u ω := by funext u; simp only [Y,ho]
    have h := hAeq (fun u => Y u ω) (hYC ω) (hY0 ω)
    change disc q (K (fun u => m*M.X u ω)) = _
    rw [he,h]
  have hFirst : (fun ω => disc q (T ω)) =ᵐ[P]
      (fun ω => disc q (if τ ω = ⊤ then ⊤ else τ ω+
        D (fun u => M.X ((τ ω).untopD 0+u) ω-M.X ((τ ω).untopD 0) ω))) := by
    filter_upwards [hPath,hE] with ω ho hp
    cases hs : τ ω with
    | top => simp [hInf ω hs,hs]
    | coe s =>
      have h := ho s hs
      let p (u : ℝ≥0) := Y (s+u) ω-Y s ω
      have ⟨hpC,hp0⟩ := Noba2021.Bridges.cadlagTimeShift (fun t => Y t ω) (hYC ω) s
      have hKp := hAeq p hpC hp0
      have he : (fun u => m*(M.X (s+u) ω-M.X s ω)) = p := by
        funext u
        simp only [p,Y,hp]
        ring
      dsimp only at h
      rw [he] at h
      change (T ω:ℝ≥0∞) = (s:ℝ≥0∞)+(show ℝ≥0∞ from A p) at h
      rw [← hKp] at h
      have hD : D (fun u => M.X (s+u) ω-M.X s ω) = (K p:WithTop ℝ≥0) :=
        congrArg (fun y : (ℝ≥0 → ℝ) => (K y:WithTop ℝ≥0)) he
      have hh : T ω = (s:WithTop ℝ≥0)+D (fun u => M.X (s+u) ω-M.X s ω) :=
        h.trans (congrArg (fun r : WithTop ℝ≥0 => (s:WithTop ℝ≥0)+r) hD.symm)
      have hs' : (s:WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      change disc q (T ω) = disc q (if (s:WithTop ℝ≥0) = ⊤ then ⊤ else
        (s:WithTop ℝ≥0)+D (fun u =>
          M.X ((s:WithTop ℝ≥0).untopD 0+u) ω-M.X ((s:WithTop ℝ≥0).untopD 0) ω))
      rw [if_neg hs',WithTop.untopD_coe,hh]
  rw [integral_congr_ae hFirst,H,integral_congr_ae hProd]
