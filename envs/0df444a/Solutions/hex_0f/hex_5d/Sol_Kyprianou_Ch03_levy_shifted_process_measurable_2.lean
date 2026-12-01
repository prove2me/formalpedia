-- Prove2me | solution 2 for Kyprianou.Ch03.levy_shifted_process_measurable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:20:36.533039+00:00
-- url     : https://prove2.me/submissions/d2552344-5725-414e-a155-f4fc95f11410

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

namespace LevyCE
open Classical

/-- σ-algebra on `Fin 3` whose measurable sets cannot separate `1` from `2`. -/
def g (ω : Fin 3) : Bool := decide (ω = 0)

instance msp : MeasurableSpace (Fin 3) := MeasurableSpace.comap g ⊤

noncomputable def P : Measure (Fin 3) := Measure.dirac 0

instance : IsProbabilityMeasure P := by unfold P; infer_instance

lemma P_apply (S : Set (Fin 3)) : P S = if (0 : Fin 3) ∈ S then 1 else 0 := by
  unfold P
  split_ifs with h
  · exact Measure.dirac_apply_of_mem h
  · have hm : MeasurableSet ({0}ᶜ : Set (Fin 3)) := ⟨{false}, trivial, by
      ext ω; fin_cases ω <;> simp [g]⟩
    apply measure_mono_null (t := ({0}ᶜ : Set (Fin 3)))
    · intro ω hω; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; rintro rfl; exact h hω
    · rw [Measure.dirac_apply' _ hm]; simp

noncomputable def X : ℝ≥0 → Fin 3 → ℝ := fun t ω => if ω = 1 then (t : ℝ) else 0

lemma ae_zero (f : Fin 3 → ℝ) (hf : f 0 = 0) : f =ᵐ[P] (fun _ => (0:ℝ)) := by
  rw [Filter.EventuallyEq, ae_iff, P_apply]
  simp [hf]

lemma isLevy : IsLevyProcess X P where
  start_zero := by funext ω; simp [X]
  indep_increments := by
    intro n t _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    simp only [P_apply, Set.mem_iInter, Set.mem_preimage]
    rw [Finset.prod_boole]
    congr
  stationary_increments := by
    intro s h
    have h1 := ae_zero (increment X s (s + h)) (by simp [increment, X])
    have h2 := ae_zero (increment X 0 h) (by simp [increment, X])
    refine ⟨⟨_, measurable_const, h1⟩, ⟨_, measurable_const, h2⟩, ?_⟩
    rw [Measure.map_congr h1, Measure.map_congr h2]
  cadlag_ae := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hc : Continuous (fun t : ℝ≥0 => X t ω) := by
      unfold X; split_ifs <;> fun_prop
    intro t
    exact ⟨hc.continuousWithinAt, ⟨_, (hc.tendsto t).mono_left nhdsWithin_le_nhds⟩⟩

lemma not_meas_one : ¬ MeasurableSet ({1} : Set (Fin 3)) := by
  rintro ⟨T, -, hT⟩
  have h1 : (1 : Fin 3) ∈ g ⁻¹' T := by rw [hT]; rfl
  have h2 : (2 : Fin 3) ∈ g ⁻¹' T := by
    simpa [g] using h1
  rw [hT] at h2
  exact absurd h2 (by decide)

lemma X1_not_meas : ¬ Measurable (fun ω => X 1 ω) := by
  intro hm
  apply not_meas_one
  have := hm (measurableSet_singleton (1 : ℝ))
  convert this using 1
  ext ω; fin_cases ω <;> simp [X]

end LevyCE

theorem solution : ¬ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (t u : NNReal),
    Measurable (fun ω : Omega => X (t + u) ω - X t ω)) := by
  intro h
  have hm := h LevyCE.P LevyCE.X LevyCE.isLevy 0 1
  have e : (fun ω => LevyCE.X (0 + 1) ω - LevyCE.X 0 ω) = fun ω => LevyCE.X 1 ω := by
    funext ω; simp [LevyCE.X]
  rw [e] at hm
  exact LevyCE.X1_not_meas hm
