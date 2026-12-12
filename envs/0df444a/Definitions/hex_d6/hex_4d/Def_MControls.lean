-- Prove2me | Definitions.hex_d6.hex_4d.Def_MControls
-- name    : MControls
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:59:53.618328+00:00
-- url     : https://prove2.me/theorems/d64d2622-e9d0-51e2-ae81-ba634ad92007
-- title:
--   Matroid prophet module Submission.Controls
-- statement:
--   Module `Submission.Controls` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/Controls.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_81.hex_e9.Def_MMatroidProphetStatement

open MeasureTheory ProbabilityTheory

namespace OAI.MatroidProphet

private theorem independent_constant_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    iIndepFun (fun (_ : Fin 1 × Bool) (_ : Ω) => (1 : ℝ)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases h : ∀ i ∈ s, (1 : ℝ) ∈ sets i
  · have hpre (i) (hi : i ∈ s) :
        (fun _ : Ω => (1 : ℝ)) ⁻¹' sets i = Set.univ := by ext; simp [h i hi]
    have hinter : (⋂ i ∈ s, (fun _ : Ω => (1 : ℝ)) ⁻¹' sets i) = Set.univ := by
      ext ω
      constructor
      · exact fun _ => Set.mem_univ _
      · intro _
        exact Set.mem_iInter₂.mpr fun i hi => by rw [hpre i hi]; exact Set.mem_univ _
    rw [hinter, measure_univ, Finset.prod_eq_one]
    intro i hi
    simp [hpre i hi]
  · push Not at h
    obtain ⟨i, hi, hnot⟩ := h
    have hpre : (fun _ : Ω => (1 : ℝ)) ⁻¹' sets i = ∅ := by ext; simp [hnot]
    have hinter : (⋂ j ∈ s, (fun _ : Ω => (1 : ℝ)) ⁻¹' sets j) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      intro ω hω
      exact hnot (Set.mem_iInter₂.mp hω i hi)
    rw [hinter, measure_empty, Finset.prod_eq_zero hi (by simp [hpre])]

/-- On the one-element free matroid, a rule cannot achieve more than the optimum. -/
theorem not_bound_of_one_lt {c : ℚ} (hc : 1 < c) : ¬ Bound c := by
  classical
  intro hb
  let M := Matroid.freeOn (Set.univ : Set (Fin 1))
  obtain ⟨bits, ν, hν, A, _, hA⟩ := hb 1 M Matroid.freeOn_ground
  let := hν
  let W : Seed bits → Weights 1 := fun _ _ => 1
  have hopt : optimum M (fun _ => 1) = 1 := by
    unfold optimum
    simp only [M, Matroid.freeOn_indep_iff, Set.subset_univ, ite_true, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro I _
      exact_mod_cast I.card_le_univ
    · simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_one] using
        (Finset.le_sup' (fun I : Finset (Fin 1) => (I.card : ℝ))
        (Finset.mem_univ (Finset.univ : Finset (Fin 1))))
  have hpaired : pairedCoordinates W W = (fun (_ : Fin 1 × Bool) (_ : Seed bits) => (1 : ℝ)) := by
    funext i ω
    simp [pairedCoordinates, W]
  have hconstant : Measurable W := measurable_const
  have hpos : ∀ᵐ ω ∂ν, ∀ e, 0 ≤ W ω e := Filter.Eventually.of_forall (by simp [W])
  have hoptInt : Integrable (fun ω => optimum M (W ω)) ν := by
    simp [W, hopt]
  let π : Seed bits → ArrivalOrder 1 := fun _ => Equiv.refl _
  obtain ⟨hint, hineq⟩ := hA ν W W id hconstant hconstant measurable_id hpos hpos
    (hpaired ▸ independent_constant_coordinates ν) (fun _ => rfl)
    (show IndepFun (fun ω => (W ω, W ω)) id ν from
      indepFun_const_left ((fun _ : Fin 1 => (1 : ℝ)), (fun _ : Fin 1 => (1 : ℝ))) id)
    Measure.map_id hoptInt π measurable_const
  have hle ω : reward A ω (W ω) (W ω) (π ω) ≤ 1 := by
    simp only [reward, W, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (accepted A ω (W ω) (W ω) (π ω)).card_le_univ
  have hInt := integral_mono hint (integrable_const (μ := ν) (1 : ℝ)) hle
  have hcle : (c : ℝ) ≤ 1 := by
    calc
      (c : ℝ) = (c : ℝ) * (∫ ω, optimum M (W ω) ∂ν) := by simp [W, hopt]
      _ ≤ _ := hineq
      _ ≤ 1 := by simpa using hInt
  exact (not_le_of_gt hc) (by exact_mod_cast hcle)

end OAI.MatroidProphet


