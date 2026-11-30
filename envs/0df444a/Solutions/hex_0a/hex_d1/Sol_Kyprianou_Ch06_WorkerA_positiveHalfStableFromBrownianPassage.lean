-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveHalfStableFromBrownianPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:06:22.282339+00:00
-- url     : https://prove2.me/submissions/2ae45106-78e9-4475-a71f-85bc872e497d

import Theorems.hex_c0.hex_0d.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcessZeroBoundaryV2
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_fd.hex_b5.Thm_Kyprianou_Ch02_levyMonotoneOfNonnegativeMarginalsV1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Brownian first passage, divided by two, has the normalised half-stable Laplace transform. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : NNReal → Omega → Real)
    (hB : Kyprianou.Ch01.IsLinearBrownian P B 1 0)
    (hMeas : ∀ t, Measurable (B t))
    (hContinuous : ∀ w, Continuous (fun t => B t w)) :
    ∃ X : NNReal → Omega → Real, IsLevyProcess X P ∧
      (∀ w t, 0 ≤ X t w) ∧
      (∀ᵐ w ∂P, Monotone (fun t => X t w)) ∧
      (∀ (t : NNReal) (q : Real), 0 ≤ q →
        Integrable (fun w => Real.exp (-q * X t w)) P ∧
        (∫ w, Real.exp (-q * X t w) ∂P) =
          Real.exp (-(t : Real) * (q ^ (1/2 : Real)))) := by
  let T : NNReal → Omega → Real := fun s w =>
    if s = 0 then 0 else match Kyprianou.Ch01.firstUpperPassage B (s : Real) w with
      | none => 0
      | some t => (t : Real)
  obtain ⟨_,hT,hLap⟩ :=
    Kyprianou.Ch01.brownianPassageHalfStableLevyProcessZeroBoundaryV2 P B hB hMeas hContinuous
  change IsLevyProcess T P at hT
  let X (s : NNReal) (w : Omega) := (1/2 : Real) * T s w
  have hX : IsLevyProcess X P := Kyprianou.Ch01.isLevyProcess_realScale P T (1/2) hT
  have hnon (w : Omega) (s : NNReal) : 0 ≤ X s w := by
    dsimp [X]
    apply mul_nonneg (by norm_num)
    dsimp [T]
    split
    · exact le_rfl
    · split
      · exact le_rfl
      · exact NNReal.coe_nonneg _
  refine ⟨X,hX,hnon,Kyprianou.Ch02.levyMonotoneOfNonnegativeMarginalsV1 P X hX
    (fun t => Eventually.of_forall fun w => hnon w t),?_⟩
  intro t q hq
  by_cases ht : t = 0
  · subst t
    simp [X,T]
  obtain ⟨hi,he⟩ := hLap t (q/2) (pos_iff_ne_zero.mpr ht) (by positivity)
  change Integrable (fun w => Real.exp (-(q/2)*T t w)) P at hi
  change (∫ w, Real.exp (-(q/2)*T t w) ∂P) =
    Real.exp (-(t : Real)*Real.sqrt (2*(q/2))) at he
  have hfun : (fun w => Real.exp (-q * X t w)) =
      (fun w => Real.exp (-(q/2)*T t w)) := by
    funext w
    congr 1
    dsimp [X]
    ring
  rw [hfun,he,show (2*(q/2) : Real) = q by ring,Real.sqrt_eq_rpow]
  exact ⟨hi,rfl⟩
