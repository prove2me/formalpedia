-- Prove2me | solution 2 for Kyprianou.Ch05.creepingWindowRegenerationBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:34:26.466869+00:00
-- url     : https://prove2.me/submissions/75be237e-b58a-46d0-a7e0-80e10a95bb72

import Theorems.hex_e4.hex_52.Thm_Kyprianou_Ch05_killedBackwardWindowMarkedIntervalAEV1
import Theorems.hex_77.hex_b4.Thm_Kyprianou_Ch05_killedCreepingVisitsLowerWindowV1
import Theorems.hex_b4.hex_97.Thm_Kyprianou_Ch05_killedCreepingMarkedRegenerationV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Every upper creeping path belongs to the lower marked window. The residual positive spatial gap is less than epsilon, so regeneration bounds its probability by the backward-window mass times the local supremum. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r x ε : ℝ) (hr : 0 < r) (hrx : r < x) (hε : 0 < ε) (hgap : x-r < ε) :
    creepingProbability P Y death x ≤
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal *
        sSup (creepingProbability P Y death '' Ioo (0 : ℝ) ε) := by
  classical
  let p := creepingProbability P Y death
  let S := sSup (p '' Ioo (0 : ℝ) ε)
  let A : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
  let W : Set Omega := {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}
  let B : Set ℝ := Ico r x
  let L : Set Omega := {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B}
  have he := killedBackwardWindowMarkedIntervalAEV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r x hr
  have hs := killedCreepingVisitsLowerWindowV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r x hr hrx
  have hAL : (A ∩ L : Set Omega) =ᵐ[P] A := by
    filter_upwards [he,hs] with w hw hv
    change (w ∈ A ∩ L) = (w ∈ A)
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,by
      change PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ Ico r x
      exact Eq.mp hw (hv h)⟩⟩
  obtain ⟨s,hlo,hup⟩ := killedCreepingMarkedRegenerationV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r hr
  let D : Omega → ENNReal := fun w =>
    if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0
  have hB : B ⊆ Iio x := fun y hy => hy.2
  have hL : P W = ∫⁻ w, D w ∂P := by
    calc
      P W = P L := measure_congr he
      _ = _ := by
        refine (hlo B measurableSet_Ico).trans ?_
        apply lintegral_congr
        intro w
        unfold D
        split_ifs <;> rfl
  have hU : P A = ∫⁻ w, if Y (s w) w ∈ B then
      ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) * ENNReal.ofReal (p (x-Y (s w) w))
      else 0 ∂P := by
    calc
      P A = P (A ∩ L) := (measure_congr hAL).symm
      _ = P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} := by
        apply congrArg P
        ext w
        simp only [A,L,mem_inter_iff,mem_ofPred_eq,and_assoc]
      _ = _ := by
        refine (hup x hrx.le B measurableSet_Ico hB).trans ?_
        apply lintegral_congr
        intro w
        split_ifs <;> rfl
  have hbd : BddAbove (p '' Ioo (0 : ℝ) ε) := ⟨1,by
    rintro z ⟨y,hy,rfl⟩
    exact (creepingProbabilityRangeV1 P Y death y).2⟩
  have hS : 0 ≤ S := by
    have hm : ε/2 ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε,half_lt_self hε⟩
    exact (creepingProbabilityRangeV1 P Y death (ε/2)).1.trans
      (le_csSup hbd ⟨ε/2,hm,rfl⟩)
  have hle : P A ≤ P W * ENNReal.ofReal S := by
    calc
      P A = ∫⁻ w, if Y (s w) w ∈ B then
          ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
            ENNReal.ofReal (p (x-Y (s w) w)) else 0 ∂P := hU
      _ ≤ ∫⁻ w, D w * ENNReal.ofReal S ∂P := by
        apply lintegral_mono
        intro w
        by_cases hw : Y (s w) w ∈ B
        · have hv : x-Y (s w) w ∈ Ioo (0 : ℝ) ε :=
            ⟨sub_pos.mpr hw.2,(sub_le_sub_left hw.1 x).trans_lt hgap⟩
          have hbnd : ENNReal.ofReal (p (x-Y (s w) w)) ≤ ENNReal.ofReal S :=
            ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨_,hv,rfl⟩)
          simp only [D,if_pos hw]
          exact mul_le_mul_right hbnd _
        · simp only [D,if_neg hw,zero_mul,le_refl]
      _ = (∫⁻ w, D w ∂P) * ENNReal.ofReal S :=
        lintegral_mul_const' (ENNReal.ofReal S) D ENNReal.ofReal_ne_top
      _ = P W * ENNReal.ofReal S := congrArg (fun z => z * ENNReal.ofReal S) hL.symm
  have hf : P W * ENNReal.ofReal S ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top P W) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hf hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS] at hreal
  change (P A).toReal ≤ (P W).toReal * S
  exact hreal
