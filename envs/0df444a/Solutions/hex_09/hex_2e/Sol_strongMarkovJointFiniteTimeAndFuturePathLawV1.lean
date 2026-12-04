-- Prove2me | solution 1 for strongMarkovJointFiniteTimeAndFuturePathLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:38:04.512845+00:00
-- url     : https://prove2.me/submissions/91d21b0a-ba18-4f0c-9c23-d930e55ddddb

import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (S : Ω → NNReal) (hS : Measurable S)
    (hSτ : ∀ w, τ w ≠ ⊤ → τ w = (S w : WithTop NNReal))
    (hShift : AEMeasurable (fun w u => X (S w + u) w - X (S w) w)
      (P.restrict {w | τ w ≠ ⊤}))
    (hOrig : Measurable (fun w u => X u w)) :
    (P.restrict {w | τ w ≠ ⊤}).map (fun w => (S w, fun u => X (S w+u) w-X (S w) w)) =
      ((P.restrict {w | τ w ≠ ⊤}).map S).prod (P.map (fun w u => X u w)) := by
  have stoppedTimeFutureJointLawOfCumulativeRectanglesV1
      {Y : Type} [MeasurableSpace Y] (U : Measure (NNReal × Y)) [IsFiniteMeasure U]
      (W : Measure Y) [IsFiniteMeasure W]
      (h : ∀ (t : NNReal) (B : Set Y), MeasurableSet B →
        U (Iic t ×ˢ B) = U (Iic t ×ˢ univ) * W B) :
      U = (U.map Prod.fst).prod W := by
    apply Measure.ext_prod
    intro A B hA hB
    let L := (U.restrict (Prod.snd ⁻¹' B)).map Prod.fst
    let R := W B • U.map Prod.fst
    have he (S : Set NNReal) (hS : MeasurableSet S) : L S = U (S ×ˢ B) := by
      rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS)]
      rfl
    have he' (S : Set NNReal) (hS : MeasurableSet S) : R S = U (S ×ˢ univ) * W B := by
      simp only [R, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hS]
      rw [mul_comm]
      congr 2
      ext p
      simp
    have hLR : L = R := by
      have hcover : ⋃ n : ℕ, Iic ((n:ℕ):NNReal) = univ := by
        apply iUnion_Iic_of_not_bddAbove_range
        rintro ⟨r,hr⟩
        obtain ⟨n,hn⟩ := exists_nat_gt r
        exact hn.not_ge (hr ⟨n,rfl⟩)
      refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n:NNReal))
        (by rw [← borel_eq_generateFrom_Iic NNReal]; exact BorelSpace.measurable_eq) isPiSystem_Iic hcover (fun n => ⟨(n:NNReal),rfl⟩)
        (fun n => measure_ne_top _ _) ?_
      rintro _ ⟨t,rfl⟩
      rw [he _ measurableSet_Iic,he' _ measurableSet_Iic]
      exact h _ _ hB
    calc
      _ = L A := (he _ hA).symm
      _ = R A := congrArg (fun m : Measure NNReal => m A) hLR
      _ = _ := by
        rw [he' _ hA,Measure.prod_prod, Measure.map_apply measurable_fst hA]
        congr 2
        ext p
        simp


  let Q := P.restrict {w | τ w ≠ ⊤}
  let Z (w : Ω) := fun u => X (S w+u) w-X (S w) w
  let W := P.map (fun w u => X u w)
  let U := Q.map (fun w => (S w,Z w))
  have hU : AEMeasurable (fun w => (S w,Z w)) Q := hS.aemeasurable.prodMk hShift
  letI : IsFiniteMeasure U := Measure.isFiniteMeasure_map Q _
  letI : IsFiniteMeasure W := Measure.isFiniteMeasure_map P _
  have hfin : MeasurableSet {w | τ w ≠ ⊤} := (hτ.measurableSet_eq_top).compl
  have hπ : U.map Prod.fst = Q.map S := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hU]
    rfl
  change U = (Q.map S).prod W
  rw [← hπ]
  apply stoppedTimeFutureJointLawOfCumulativeRectanglesV1
  intro t B hB
  let D := {w | τ w ≤ (t : WithTop NNReal)}
  let I : Ω → ℝ := D.indicator (fun _ => 1)
  have hD : MeasurableSet D := F.le t _ (hτ t)
  have hI : Measurable I := measurable_const.indicator hD
  have hI1 : I ⁻¹' {1} = D := by
    ext w
    by_cases hw : w ∈ D
    · simp [I,indicator_of_mem hw,hw]
    · simp [I,indicator_of_notMem hw,hw]
  have ha : ∀ s : NNReal, MeasurableSet[F s]
      (D ∩ {w | τ w ≤ (s : WithTop NNReal)}) := by
    intro s
    have he : D ∩ {w | τ w ≤ (s : WithTop NNReal)} =
        {w | τ w ≤ ((min t s : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [D,mem_inter_iff,mem_setOf_eq,WithTop.coe_min,le_min_iff]
    rw [he]
    exact F.mono (min_le_right t s) _ (hτ (min t s))
  have hSM := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F X hX hF τ hτ S (fun w hw => hSτ w (bne_iff_ne.mp hw)) D ha
  rw [show {w : Ω | τ w != ⊤} = {w | τ w ≠ ⊤} from Set.ext (fun w => bne_iff_ne)] at hSM
  change Q.map (fun w => (I w,Z w)) = (Q.map I).prod W at hSM
  have hComp : ∀ᵐ w ∂Q, (S w ≤ t) ↔ w ∈ D := by
    filter_upwards [ae_restrict_mem hfin] with w hw
    change S w ≤ t ↔ τ w ≤ (t:WithTop NNReal)
    rw [hSτ w hw,WithTop.coe_le_coe]
  have hComp' (B' : Set (NNReal → ℝ)) (hB' : MeasurableSet B') :
      U (Iic t ×ˢ B') = Q (D ∩ Z ⁻¹' B') := by
    rw [show U = Q.map (fun w => (S w,Z w)) from rfl,
      Measure.map_apply_of_aemeasurable hU (measurableSet_Iic.prod hB')]
    apply measure_congr
    filter_upwards [hComp] with w hw
    apply propext
    change (S w ≤ t ∧ Z w ∈ B') ↔ (w ∈ D ∧ Z w ∈ B')
    exact and_congr_left' hw
  have hRect : Q (D ∩ Z ⁻¹' B) = Q D * W B := by
    have htest := congrArg (fun m : Measure (ℝ × (NNReal → ℝ)) => m ({1} ×ˢ B)) hSM
    rw [Measure.map_apply_of_aemeasurable (hI.aemeasurable.prodMk hShift)
        ((measurableSet_singleton 1).prod hB),
      Measure.prod_prod, Measure.map_apply hI (measurableSet_singleton 1), hI1] at htest
    convert htest using 2
    ext w
    change (w ∈ D ∧ Z w ∈ B) ↔ (I w = 1 ∧ Z w ∈ B)
    exact and_congr_left' (by rw [← hI1]; rfl)
  rw [hComp' B hB,hComp' univ MeasurableSet.univ,preimage_univ,inter_univ]
  exact hRect
