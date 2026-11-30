-- Prove2me | solution 1 for Kyprianou.Ch05.pairWholePathLawEqOfMarginalsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:30:08.526578+00:00
-- url     : https://prove2.me/submissions/87246824-9745-4291-9ab4-7b420a124205

import Mathlib
import Theorems.hex_33.hex_43.Thm_Kyprianou_Ch05_pairIncrementVectorLawEqV1
import Theorems.hex_1b.hex_67.Thm_Kyprianou_Ch05_pairGridLawEqOfIncrementLawV1
import Theorems.hex_43.hex_46.Thm_Kyprianou_Ch05_genericWholePathLawEqV1
import Theorems.hex_6f.hex_65.Thm_AvramDividend_Classical_finite_time_set_has_monotone_zero_started_grid
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hzX : X 0 = fun _ => 0) (hzY : Y 0 = fun _ => 0)
    (hsX : ∀ s t : NNReal, P.map (fun w => X (s+t) w - X s w) = P.map (X t))
    (hsY : ∀ s t : NNReal, Q.map (fun w => Y (s+t) w - Y s w) = Q.map (Y t))
    (hiX : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => X (t i.succ) w - X (t i.castSucc) w) P)
    (hiY : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => Y (t i.succ) w - Y (t i.castSucc) w) Q)
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (hpX : AEMeasurable (fun w t => X t w) P)
    (hpY : AEMeasurable (fun w t => Y t w) Q) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w) := by
  apply genericWholePathLawEqV1 P Q _ _ hpX hpY (by simp)
  intro J
  obtain ⟨t, ht, ht0, n, henum⟩ :=
    AvramDividend.Classical.finite_time_set_has_monotone_zero_started_grid J
  have hInc := pairIncrementVectorLawEqV1 P Q X Y hX hY hsX hsY hiX hiY hLaw t ht n
  have hGrid := pairGridLawEqOfIncrementLawV1 P Q X Y hX hY hzX hzY t n ht0 hInc
  choose ind hind using henum
  let g : (Fin n → ℝ × ℝ) → (J → ℝ × ℝ) := fun v j => v (ind j)
  have hg : Measurable g := measurable_pi_iff.mpr (fun j => measurable_pi_apply (ind j))
  have hx : AEMeasurable (fun w => fun i : Fin n => X (t (i.val+1)) w) P :=
    aemeasurable_pi_iff.mpr (fun _ => hX _)
  have hy : AEMeasurable (fun w => fun i : Fin n => Y (t (i.val+1)) w) Q :=
    aemeasurable_pi_iff.mpr (fun _ => hY _)
  have heX : (fun w => fun j : J => X j.1 w) =
      g ∘ (fun w => fun i : Fin n => X (t (i.val+1)) w) := by
    funext w j
    simp [g,hind j]
  have heY : (fun w => fun j : J => Y j.1 w) =
      g ∘ (fun w => fun i : Fin n => Y (t (i.val+1)) w) := by
    funext w j
    simp [g,hind j]
  rw [heX,heY,← hg.aemeasurable.map_map_of_aemeasurable hx,
    ← hg.aemeasurable.map_map_of_aemeasurable hy,hGrid]
