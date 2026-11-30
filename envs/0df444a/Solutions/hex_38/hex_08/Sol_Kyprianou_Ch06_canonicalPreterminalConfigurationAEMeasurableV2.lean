-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalPreterminalConfigurationAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:05:25.083297+00:00
-- url     : https://prove2.me/submissions/84f6b397-d641-4d66-aee2-a705f5e3f35d

import Theorems.hex_61.hex_2a.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionDenseEnumerationV2
import Theorems.hex_b4.hex_c7.Thm_Kyprianou_Ch06_Bridges_optionalMarkedDiracMeasurableV2
import Theorems.hex_0c.hex_05.Thm_Kyprianou_Ch06_Bridges_countableMeasureSumMeasurableV2
import Theorems.hex_bf.hex_d6.Thm_Kyprianou_Ch06_Bridges_randomLabelIndexedExcursionAEMeasurableV2
import Theorems.hex_d1.hex_11.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeAEMeasurableV2
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

/-- Measurability of the preterminal excursion configuration. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    AEMeasurable (preterminalExcursionConfigurationV2 X L) P := by
  classical
  have hv := canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  rcases hLocal with ⟨hF,hR,hA,hGood,hNontriv,hReg,hRegular,hIrregular⟩
  letI : P.IsComplete := Measure.isComplete_iff.mpr
    (fun A h => hF.2 0 A (hComplete 0 A h))
  have hL (t : NNReal) : Measurable (L t) := (hA t).mono (hF.2 t) le_rfl
  have hm : ∀ᵐ w ∂P, Monotone (fun t => L t w) := hGood.mono fun _ h => h.2.1
  have hk := Bridges.totalLocalTimeAEMeasurableV2 P L (fun n => (hL n).aemeasurable) hm
  let q := TopologicalSpace.denseSeq NNReal
  let s (n : Nat) := L (q n)
  let E (n : Nat) := {w | 0 < s n w ∧
    (s n w : WithTop NNReal) < totalLocalTimeV2 L w ∧
    (∀ j : Nat, j < n → s j w ≠ s n w)}
  have hE (n : Nat) : MeasurableSet (E n) := by
    have hfirst : MeasurableSet {w | ∀ j : Nat, j < n → s j w ≠ s n w} := by
      have he : {w | ∀ j : Nat, j < n → s j w ≠ s n w} =
          ⋂ j : Nat, if j < n then {w | s j w ≠ s n w} else univ := by
        ext w
        simp only [mem_ofPred_eq,mem_iInter]
        constructor
        · intro h j
          by_cases hj : j < n
          · exact (if_pos hj).symm ▸ h j hj
          · rw [if_neg hj]; exact mem_univ _
        · intro h j hj
          have hh := h j
          rwa [if_pos hj] at hh
      rw [he]
      apply MeasurableSet.iInter
      intro j
      split
      · exact (measurableSet_eq_fun (hL (q j)) (hL (q n))).compl
      · exact MeasurableSet.univ
    exact (measurableSet_lt (α := NNReal) measurable_const (hL (q n))).inter
      ((measurableSet_lt (WithTop.measurable_coe.comp (hL (q n)))
        (aemeasurable_iff_measurable.mp hk)).inter hfirst)
  let mark (n : Nat) (w : Omega) := indexedExcursionV2 X L (s n w) w
  have hm' (n : Nat) :
      @Measurable Omega (Option ExcursionMarkV2) _ instMeasurableOptionExcursionV2 (mark n) :=
    (@aemeasurable_iff_measurable Omega (Option ExcursionMarkV2) _
      instMeasurableOptionExcursionV2 _ P _).mp
      (Bridges.randomLabelIndexedExcursionAEMeasurableV2 P X hX L (s n) hL
        (hL (q n)).aemeasurable hm (hv.mono fun w h => h (s n w)))
  let Q (n : Nat) (w : Omega) : Measure (NNReal × ExcursionMarkV2) :=
    if w ∈ E n then
      match mark n w with
      | some m => Measure.dirac (s n w,m)
      | none => 0
    else 0
  have hQ (n : Nat) : Measurable (Q n) :=
    Bridges.optionalMarkedDiracMeasurableV2 (s n) (hL (q n)) (mark n)
      (hm' n) (E n) (hE n)
  apply (Bridges.countableMeasureSumMeasurableV2 Q hQ).aemeasurable.congr
  filter_upwards [hm] with w hw
  exact (Bridges.preterminalExcursionDenseEnumerationV2 X L w q
    (TopologicalSpace.denseRange_denseSeq NNReal) hw).symm
