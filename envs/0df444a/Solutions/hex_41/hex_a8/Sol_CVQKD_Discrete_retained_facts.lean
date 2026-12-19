-- Prove2me | solution 1 for CVQKD.Discrete.retained_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:40:22.767982+00:00
-- url     : https://prove2.me/submissions/56c96444-274d-4908-b7f3-b8859c3cdcc3

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted

noncomputable section

/-! The retained probabilities are computed by the diagonal blocks of the
instrument. After the disk charge and rotation, all flags are evaluated on
the same unprojected continuous vector. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H)
    (R : J → H →L[ℂ] H) (hR : ∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) :
    Measurable (retainedDensity T L Φ U ψ) ∧ (∀ y, 0 ≤ retainedDensity T L Φ U ψ y) ∧
      ∀ y, ENNReal.ofReal (retainedDensity T L Φ U ψ y) =
        ∑ j, branchDensity T L (U j) ψ (R j) y := by
  let f (j : J) (r : Fin n → Fin m) :=
    (T.accepted r).indicator (fun z => ‖R j (sampleVector L (U j) ψ r z)‖ ^ 2)
  have he (y : Outcome n) : retainedDensity T L Φ U ψ y = ∑ j, ∑ r, f j r y := by
    simp only [retainedDensity, ← hR, f]
  have hp (j : J) (r : Fin n → Fin m) (y : Outcome n) : 0 ≤ f j r y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
  have hn (j : J) (y : Outcome n) : 0 ≤ ∑ r, f j r y :=
    Finset.sum_nonneg fun r _ => hp j r y
  refine ⟨?_, fun y => (Finset.sum_nonneg fun j _ => hn j y).trans_eq (he y).symm, ?_⟩
  · rw [show retainedDensity T L Φ U ψ = _ from funext he]
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun r _ =>
      (((R j).continuous.comp (continuous_sampleVector L (U j) ψ r)).norm.pow 2).measurable.indicator
        (T.measurable_accepted r)
  · intro y
    rw [he, ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j y)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hp j r y)]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : y ∈ T.accepted r <;> simp [h, f, mass]
