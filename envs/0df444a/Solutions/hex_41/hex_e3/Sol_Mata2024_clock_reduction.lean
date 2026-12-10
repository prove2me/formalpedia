-- Prove2me | solution 1 for Mata2024.clock_reduction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:13:58.249575+00:00
-- url     : https://prove2.me/submissions/c62cca34-627b-4afd-a6b6-69cae712bca5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_37.hex_4b.Thm_Mata2024_Bridges_completedObservationJointVersion
import Theorems.hex_f7.hex_d4.Thm_Mata2024_Bridges_independentStoppedRegulatorCash
import Theorems.hex_df.hex_2e.Thm_Mata2024_Bridges_clockRealHorizonLaw
import Theorems.hex_a6.hex_f4.Thm_Mata2024_Bridges_clockSignedReward
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (x : ℝ)
    (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : Ω → ℝ≥0) (hT : IsClock M r T) :
    stoppedNPV P q π.L T = dividendNPV P (q+r) π ∧
    stoppedNPV P q π.R T = injectionNPV P (q+r) π ∧
    stoppedReward M q x π w T = (r : EReal)*terminalReward M (q+r) x π w := by
  let U := ℝ≥0 → ℝ
  let X (ω : Ω) : U := fun t => M.X t ω
  have hX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hI : IndepFun T X P := hT.2.2.2
  have hF (t : ℝ≥0) : F t ≤ (inferInstance : MeasurableSpace U).comap X ⊔
      MeasurableSpace.generateFrom {S : Set Ω |
        ∃ B : Set Ω, MeasurableSet[mΩ] B ∧ P B = 0 ∧ S ⊆ B} := by
    rw [M.natural t]
    apply sup_le_sup_right
    unfold PerfCorrMSQ.natFiltr
    refine iSup_le (fun s => iSup_le (fun _ => ?_))
    change MeasurableSpace.comap ((fun u : U => u s) ∘ X) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
  have obs (A : ℝ≥0 → Ω → ℝ) (hA : Adapted F A)
      (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
      ∃ g : ℝ≥0×U → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, ∀ t, A t ω = g (t,X ω) :=
    Mata2024.Bridges.completedObservationJointVersion P X A
      (fun t => (hA t).mono (hF t) le_rfl) hR
  obtain ⟨L,hL,hLe⟩ := obs π.L hp.1.1 (hp.1.2.2.mono (fun _ h => h.2.2.2.2.1))
  obtain ⟨R,hR,hRe⟩ := obs π.R hp.1.2.1 (hp.1.2.2.mono (fun _ h => h.2.2.2.2.2))
  obtain ⟨D,hD,hDe⟩ := obs M.X M.adapted (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  have hl := Mata2024.Bridges.independentStoppedRegulatorCash P X T hX hT.2.1 hI
    q r hq hT.2.2.1 π.L L hL (by
      filter_upwards [hLe,hp.1.2.2] with ω he h
      exact ⟨he,h.1,h.2.2.1,h.2.2.2.2.1⟩)
  have hrc := Mata2024.Bridges.independentStoppedRegulatorCash P X T hX hT.2.1 hI
    q r hq hT.2.2.1 π.R R hR (by
      filter_upwards [hRe,hp.1.2.2] with ω he h
      exact ⟨he,h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)
  refine ⟨hl,hrc,?_⟩
  let W (a : ℝ) := w (max a 0)
  have hmW : Measurable W :=
    (hw.1.comp_continuous (continuous_id.max continuous_const) (fun a => le_max_right a 0)).measurable
  let G (z : ℝ≥0×U) := W (x+D z-L z+R z)
  have hmG : Measurable G := hmW.comp (((measurable_const.add hD).sub hL).add hR)
  have he : ∀ᵐ ω ∂P, ∀ t, w (reserve M x π t ω) = G (t,X ω) := by
    filter_upwards [hLe,hRe,hDe,hp.2.1] with ω eL eR eD h0
    intro t
    change w (reserve M x π t ω) = w (max (x+D (t,X ω)-L (t,X ω)+R (t,X ω)) 0)
    rw [← eL t,← eR t,← eD t]
    change w (reserve M x π t ω) = w (max (reserve M x π t ω) 0)
    rw [max_eq_left (h0 t)]
  have hLaw := Mata2024.Bridges.clockRealHorizonLaw P T hT.2.1 r hr hT.2.2.1
  exact Mata2024.Bridges.clockSignedReward P X T hX hT.2.1 hI q r hr hLaw
    (fun t ω => w (reserve M x π t ω)) G hmG he
