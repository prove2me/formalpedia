-- Prove2me | solution 1 for Mata2024.Bridges.switchPolicyFirstLegAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:28.13194+00:00
-- url     : https://prove2.me/submissions/b2aa1545-4222-453f-a8fd-d7879b4972c9

import Theorems.hex_5f.hex_96.Thm_Mata2024_Bridges_switchPolicyFirstLegRegularization
import Theorems.hex_cd.hex_20.Thm_Mata2024_Bridges_switchFirstIndependentObservation
import Theorems.hex_ce.hex_9a.Thm_Mata2024_Bridges_independentStoppedCashTransfer
import Theorems.hex_e8.hex_34.Thm_Mata2024_Bridges_switchStoppedCashBelowTotal
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (π : Policy Ω) (hp : switchAdmissible S i x π) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable L ∧ Measurable R ∧
      let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
      let ρ : Policy Ω := ⟨fun t ω => L (t,X ω),fun t ω => R (t,X ω)⟩
      Admissible (S.single i) (S.q i+exitRate S i) x ρ ∧
      stoppedNPV (S.Pmap i) (S.q i) π.L (S.hold 0) = dividendNPV (S.Psingle i) (S.q i+exitRate S i) ρ ∧
      stoppedNPV (S.Pmap i) (S.q i) π.R (S.hold 0) = injectionNPV (S.Psingle i) (S.q i+exitRate S i) ρ ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) := by
  obtain ⟨L,R,hmL,hmR,hP,hC,hMatch⟩ :=
    Mata2024.Bridges.switchPolicyFirstLegRegularization S hS i x π hp
  let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
  let ρ : Policy Ω := ⟨fun t ω => L (t,X ω),fun t ω => R (t,X ω)⟩
  let W := S.driver (0,i)
  let T := S.hold 0
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.2.2.1 i).2.1
  obtain ⟨hInd,hT⟩ := Mata2024.Bridges.switchFirstIndependentObservation S hS i
  have hmX : Measurable X := measurable_pi_lambda _ (fun t =>
    ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
  have w (A B : ℝ≥0→Ω→ℝ) (g : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hg : Measurable g)
      (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
        (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧ ∀ t < T ω,A t ω = g (t,W ω))
      (hB : ∀ᵐ ω ∂S.Psingle i, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
        (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧ ∀ t,B t ω = g (t,X ω)) :
      stoppedNPV (S.Pmap i) (S.q i) A T =
        ∫⁻ ω,discountedIntegral (S.q i+exitRate S i) (fun t => B t ω) ∂S.Psingle i :=
    Mata2024.Bridges.independentStoppedCashTransfer (S.Pmap i) (S.Psingle i) W X T
      (hS.2.2.2.2.1 0 i) hmX (hS.2.2.2.1 0).2 hInd
      (hS.2.2.2.2.2.2.2.2.2.1 i 0 i)
      (S.q i) (exitRate S i) (hS.2.2.1 i).2.2.1 (hS.2.2.1 i).2.2.2.1 hT A B g hg hA hB
  have eL := w π.L ρ.L L hmL
    (by filter_upwards [hp.1.2.2,hMatch] with ω ho h; exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1,fun t ht => (h t ht).1⟩)
    (hP.2.2.mono (fun _ hw => ⟨hw.1,hw.2.2.1,hw.2.2.2.2.1,fun _ => rfl⟩))
  have eR := w π.R ρ.R R hmR
    (by filter_upwards [hp.1.2.2,hMatch] with ω ho h; exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2,fun t ht => (h t ht).2⟩)
    (hP.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2,fun _ => rfl⟩))
  have hFin : injectionNPV (S.Psingle i) (S.q i+exitRate S i) ρ < ⊤ := by
    unfold injectionNPV
    rw [← eR]
    exact (Mata2024.Bridges.switchStoppedCashBelowTotal S hS i π.R).trans_lt hp.2.2
  exact ⟨L,R,hmL,hmR,⟨hP,hC,hFin⟩,eL,eR,hMatch⟩
