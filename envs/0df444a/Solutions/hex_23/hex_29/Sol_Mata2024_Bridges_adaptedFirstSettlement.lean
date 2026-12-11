-- Prove2me | solution 1 for Mata2024.Bridges.adaptedFirstSettlement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:40:47.748722+00:00
-- url     : https://prove2.me/submissions/77d24720-f39a-4dab-9013-c649935e6bbf

import Theorems.hex_f7.hex_9d.Thm_Mata2024_Bridges_switchClippedObservation
import Theorems.hex_32.hex_a4.Thm_Mata2024_Bridges_switchEpochStoppingTime
import Theorems.hex_14.hex_ac.Thm_Mata2024_Bridges_stoppedTimeClippedMeasurability
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Theorems.hex_dc.hex_b7.Thm_Mata2024_Bridges_switchFirstVisibleAtHold
import Theorems.hex_e7.hex_46.Thm_Mata2024_Bridges_adaptedMAPVersionAt
import Theorems.hex_d6.hex_e0.Thm_Mata2024_Bridges_rawObservedLeftLimitBefore
import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hLocalL : ∀ X Y T t, t<T → (∀ s<T,X s = Y s) → L (t,X) = L (t,Y))
    (hLocalR : ∀ X Y T t, t<T → (∀ s<T,X s = Y s) → R (t,X) = R (t,Y))
    (hPath : ∀ᵐ ω ∂S.Pmap i,
      let A (t : ℝ≥0) := L (t,S.driver (0,i) ω)
      let B (t : ℝ≥0) := R (t,S.driver (0,i) ω)
      Monotone A ∧ Monotone B ∧ 0 ≤ A 0 ∧ 0 ≤ B 0 ∧
        (∀ t, ContinuousWithinAt A (Ici t) t) ∧ (∀ t, ContinuousWithinAt B (Ici t) t)) :
    let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
    Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) := by
  dsimp only
  let T := S.hold 0
  let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (T ω:ℝ)
  let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (T ω:ℝ)
  let y (ω : Ω) := x+S.X (T ω) ω-l ω+r ω
  let F := S.Fmap i
  have hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) := by
    simpa [T,epoch] using Mata2024.Bridges.switchEpochStoppingTime S hS i 1
  obtain ⟨L0,hmL0,hL0⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore L hmL
  obtain ⟨R0,hmR0,hR0⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore R hmR
  intro t
  obtain ⟨O,hmO,hO⟩ := Mata2024.Bridges.switchClippedObservation S hS i t
  let τ (ω : Ω) := min t (T ω)
  let X (ω : Ω) (s : ℝ≥0) := (O (s,ω)).1
  let l' (ω : Ω) := L0 ((τ ω:ℝ),X ω)
  let r' (ω : Ω) := R0 ((τ ω:ℝ),X ω)
  let H (ω : Ω) := O (τ ω,ω)
  let Z (ω : Ω) := if T ω ≤ t then (l' ω,r' ω,x+(H ω).1-l' ω+r' ω,(H ω).2) else (0,0,0,i)
  have he : MeasurableSet[F t] {ω | T ω≤t} := by
    simpa only [WithTop.coe_le_coe] using hT t
  have hmτ : Measurable[F t] τ := Mata2024.Bridges.stoppedTimeClippedMeasurability F T hT t
  have hmZ : Measurable[F t] Z := by
    letI : MeasurableSpace Ω := F t
    have hmX : Measurable X := measurable_pi_lambda _ (fun s =>
      measurable_fst.comp (hmO.comp (measurable_const.prodMk measurable_id)))
    have hmH : Measurable H := hmO.comp (hmτ.prodMk measurable_id)
    have hmy (I : ℝ×(ℝ≥0→ℝ)→ℝ) (hI : Measurable I) :
        Measurable (fun ω => I ((τ ω:ℝ),X ω)) :=
      hI.comp ((measurable_coe_nnreal_real.comp hmτ).prodMk hmX)
    have hl := hmy L0 hmL0
    have hr := hmy R0 hmR0
    exact Measurable.ite he (hl.prodMk (hr.prodMk ((((measurable_const.add
      (measurable_fst.comp hmH)).sub hl).add hr).prodMk (measurable_snd.comp hmH)))) measurable_const
  refine Mata2024.Bridges.adaptedMAPVersionAt S hS i t Z _ hmZ ?_
  filter_upwards [hO,hPath,Mata2024.Bridges.switchFirstLegObservation S hS i,
    Mata2024.Bridges.switchFirstVisibleAtHold S hS i,hS.2.2.2.2.2.2.1 i] with ω ho hp hF hV hStep
  change Z ω = (if T ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i))
  by_cases h : T ω ≤ t
  · have hτ : τ ω = T ω := min_eq_right h
    have hpX (s : ℝ≥0) (hs : s < T ω) : X ω s = S.driver (0,i) ω s := by
      change (O (s,ω)).1 = _
      rw [ho s,min_eq_right (hs.le.trans h)]
      exact congrArg Prod.fst (hF s hs)
    have hTp : 0 < (T ω:ℝ) := by exact_mod_cast (hStep.2.1 0).1
    have hl : l' ω = l ω := by
      obtain ⟨U,hU0,hU,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes (fun s => L (s,S.driver (0,i) ω))
        hp.1 hp.2.2.1 hp.2.2.2.2.1
      have h := hL0 (X ω) U hU0 (T ω:ℝ) (fun s hs =>
        (hU s).trans (hLocalL (S.driver (0,i) ω) (X ω) (T ω) s (by exact_mod_cast hs)
          (fun v hv => (hpX v hv).symm)))
      exact (by rw [show l' ω = L0 ((T ω:ℝ),X ω) by simp only [l',hτ]]
                exact h.trans (Mata2024.Bridges.stieltjesCoordinateLeftLimit U _ hU _ hTp).symm)
    have hr : r' ω = r ω := by
      obtain ⟨U,hU0,hU,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes (fun s => R (s,S.driver (0,i) ω))
        hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
      have h := hR0 (X ω) U hU0 (T ω:ℝ) (fun s hs =>
        (hU s).trans (hLocalR (S.driver (0,i) ω) (X ω) (T ω) s (by exact_mod_cast hs)
          (fun v hv => (hpX v hv).symm)))
      exact (by rw [show r' ω = R0 ((T ω:ℝ),X ω) by simp only [r',hτ]]
                exact h.trans (Mata2024.Bridges.stieltjesCoordinateLeftLimit U _ hU _ hTp).symm)
    have hH : H ω = (S.X (T ω) ω,S.state 1 ω) := by
      change O (τ ω,ω) = _
      rw [hτ,ho (T ω),min_eq_right h,hV.1]
    simp only [Z,if_pos h,hl,hr,hH,y]
  · simp only [Z,if_neg h]
