-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.separatedLevyPathClockProductLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:28:45.75838+00:00
-- url     : https://prove2.me/submissions/0be8ce0c-8f64-4a0d-83c3-ff3ddb30b2b4

import Mathlib
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A finite raw-history variable is independent of the entire fresh shifted path. -/
private theorem rawIndep {Omega E : Type} [mOmega : MeasurableSpace Omega]
    [MeasurableSpace E] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a : NNReal) (H : Omega → E)
    (hH : Measurable[PerfCorrMSQ.natFiltr X a] H) :
    IndepFun H (fun w u => X (a+u) w-X a w) P := by
  let W (w : Omega) (u : NNReal) := X (a+u) w-X a w
  have hW : Measurable W := measurable_pi_iff.mpr fun u => (hX.1 _).sub (hX.1 _)
  have hLaw := Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX a
  have hbase : P.map W = P.map (fun w u => X u w) := by
    simpa [W] using hLaw univ MeasurableSet.univ
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have h := hLaw (H ⁻¹' A) (hH hA)
  change (P.restrict (H ⁻¹' A)).map W = _ at h
  rw [← hbase] at h
  have hh := congrArg (fun m : Measure (NNReal → Real) => m B) h
  rw [Measure.map_apply hW hB,Measure.restrict_apply (hW hB),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hW hB] at hh
  simpa only [Set.inter_comm] using hh

private theorem rawMono {Omega : Type} (X : NNReal → Omega → Real)
    {a b : NNReal} (hab : a ≤ b) :
    PerfCorrMSQ.natFiltr X a ≤ PerfCorrMSQ.natFiltr X b := by
  unfold PerfCorrMSQ.natFiltr
  refine iSup_le fun t => iSup_le fun ht => ?_
  exact le_iSup_of_le t (le_iSup_of_le (ht.trans hab) le_rfl)

private theorem rawEval {Omega : Type} (X : NNReal → Omega → Real)
    {a t : NNReal} (ht : t ≤ a) : Measurable[PerfCorrMSQ.natFiltr X a] (X t) := by
  apply measurable_iff_comap_le.mpr
  unfold PerfCorrMSQ.natFiltr
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

/-- The gap increment, past variable, fresh shifted path and independent clock have a product law. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a b : NNReal) (hab : a ≤ b)
    (H : (NNReal → Real) → Real) (hH : Measurable H)
    (hRaw : Measurable[PerfCorrMSQ.natFiltr X a] (fun w => H (fun u => X u w)))
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let U := fun w => H (fun u => X u w)
    let V := fun w => X b w-X a w
    let W := fun w u => X (b+u) w-X b w
    P.map (fun w => (((U w,V w),W w),(e w : Real))) =
      (((P.map U).prod (P.map (X (b-a)))).prod (P.map (fun w u => X u w))).prod
        (expMeasure p) := by
  dsimp only
  let path (w : Omega) (u : NNReal) := X u w
  let U := H ∘ path
  let V (w : Omega) := X b w-X a w
  let W (w : Omega) (u : NNReal) := X (b+u) w-X b w
  have hpath : Measurable path := measurable_pi_iff.mpr hX.1
  have hUm : Measurable U := hH.comp hpath
  have hVm : Measurable V := (hX.1 b).sub (hX.1 a)
  have hWm : Measurable W := measurable_pi_iff.mpr fun u => (hX.1 _).sub (hX.1 _)
  have hUV : IndepFun U V P := by
    have hi := rawIndep P X hX a U hRaw
    have hh := hi.comp measurable_id (measurable_pi_apply (b-a))
    change IndepFun U (fun w => X (a+(b-a)) w-X a w) P at hh
    simpa only [add_tsub_cancel_of_le hab] using hh
  have hVlaw : P.map V = P.map (X (b-a)) := by
    have hh := hX.2.2.1 a (b-a)
    simpa only [add_tsub_cancel_of_le hab] using hh
  have hWlaw : P.map W = P.map path := by
    simpa [W,path] using Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX b univ MeasurableSet.univ
  let K (w : Omega) := (U w,V w)
  have hKraw : Measurable[PerfCorrMSQ.natFiltr X b] K :=
    (hRaw.le (rawMono X hab)).prodMk ((rawEval X le_rfl).sub (rawEval X hab))
  have hK : Measurable K := hUm.prodMk hVm
  have hKW : IndepFun K W P := rawIndep P X hX b K hKraw
  let T (f : NNReal → Real) := ((H f,f b-f a),fun u => f (b+u)-f b)
  have hT : Measurable T :=
    (hH.prodMk ((measurable_pi_apply b).sub (measurable_pi_apply a))).prodMk
      (measurable_pi_iff.mpr fun u => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hclock := Bridges.finiteCylindersImplyPathIndependence P X e hX.1 he hind
  have hCT := hclock.symm.comp hT NNReal.continuous_coe.measurable
  have hJoint := hCT.map_prod_eq_prod_map_map (hT.comp hpath).aemeasurable
    he.coe_nnreal_real.aemeasurable
  change P.map (fun w => ((K w,W w),(e w : Real))) =
    (P.map (fun w => (K w,W w))).prod (P.map (fun w => (e w : Real))) at hJoint
  rw [hKW.map_prod_eq_prod_map_map hK.aemeasurable hWm.aemeasurable,
    hUV.map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable,
    hVlaw,hWlaw,exponentialClockRealMeasureLaw P e he p hp hExp] at hJoint
  exact hJoint
