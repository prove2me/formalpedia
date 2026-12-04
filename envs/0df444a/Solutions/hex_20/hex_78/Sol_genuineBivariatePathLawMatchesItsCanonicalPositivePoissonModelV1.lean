-- Prove2me | solution 1 for genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:01:53.934953+00:00
-- url     : https://prove2.me/submissions/84d9061b-6e09-451c-a073-a55c353979fe

import Theorems.hex_e9.hex_f4.Thm_Kyprianou_Ch05_canonicalBivariatePoissonProjectionLinearV1
import Theorems.hex_bc.hex_ac.Thm_Kyprianou_Ch05_canonicalPositivePoissonStationaryIncrementsV1WeightedV1
import Theorems.hex_6f.hex_94.Thm_Kyprianou_Ch05_pairStationaryOfProjectionStationarityV1
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Theorems.hex_be.hex_21.Thm_Kyprianou_Ch05_canonicalPositivePoissonCadlagMonotoneV1WeightedV1
import Mathlib.MeasureTheory.Measure.Map
import Theorems.hex_7b.hex_75.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarginalsV1
import Theorems.hex_8c.hex_37.Thm_Kyprianou_Ch05_bivariateWholePathAEMeasurableV1
import Theorems.hex_54.hex_da.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarkJumpV1
import Theorems.hex_32.hex_38.Thm_Kyprianou_Ch05_pairWholePathLawEqOfMarginalsV1
import Theorems.hex_d7.hex_8b.Thm_Kyprianou_Ch05_commonPoissonPairIndependentIncrementsV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure

open Set Filter MeasureTheory ProbabilityTheory Topology Complex Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
open Set Topology Kyprianou.Ch05
open scoped Classical
open Complex

private theorem canonicalCommonPoissonPairStationaryIncrementsV1
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e : ℝ) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ s t : NNReal, Q.map (fun w => (C Prod.fst d (s+t) w-C Prod.fst d s w,
      C Prod.snd e (s+t) w-C Prod.snd e s w)) =
      Q.map (fun w => (C Prod.fst d t w,C Prod.snd e t w)) := by
  dsimp only
  let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
    c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hm (q : ℝ × ℝ → ℝ) (hq : Measurable q)
      (hqint : Integrable (fun z => min (1 : ℝ) |q z|) Pi) (c : ℝ) (t : NNReal) :
      Measurable (C q c t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 q hq Q Pi K Z hd hqint 0 t).const_add _
  have hmX : ∀ t, AEMeasurable (C Prod.fst d t) Q := fun t => (hm _ measurable_fst hi1 d t).aemeasurable
  have hmY : ∀ t, AEMeasurable (C Prod.snd e t) Q := fun t => (hm _ measurable_snd hi2 e t).aemeasurable
  have hmonoX := (canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 d hd0).mono (fun w h => h.1)
  have hmonoY := (canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 e he0).mono (fun w h => h.1)
  apply pairStationaryOfProjectionStationarityV1 Q (C Prod.fst d) (C Prod.snd e) hmX hmY hmonoX hmonoY
  intro s t a b ha hb u
  let q : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
  have hq : Measurable q := by fun_prop
  have hqi := bivariateTruncatedProjectionIntegrableV1 Pi hs hi a b ha.le hb.le
  let I := fun w => (C Prod.fst d (s+t) w-C Prod.fst d s w,C Prod.snd e (s+t) w-C Prod.snd e s w)
  let J := fun w => (C Prod.fst d t w,C Prod.snd e t w)
  have hI : AEMeasurable I Q := ((hmX (s+t)).sub (hmX s)).prodMk ((hmY (s+t)).sub (hmY s))
  have hJ : AEMeasurable J Q := (hmX t).prodMk (hmY t)
  change charFun ((Q.map I).map q) u = charFun ((Q.map J).map q) u
  rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hI,
      AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hJ]
  have hlin := canonicalBivariatePoissonProjectionLinearV1 Q Pi K Z hd hs hi d e a b ha.le hb.le
  have hleft : q ∘ I =ᵐ[Q] (fun w => C q (a*d+b*e) (s+t) w-C q (a*d+b*e) s w) := by
    filter_upwards [hlin] with w hw
    change a*(C Prod.fst d (s+t) w-C Prod.fst d s w)+b*(C Prod.snd e (s+t) w-C Prod.snd e s w) = _
    change ∀ t, C q (a*d+b*e) t w = a*C Prod.fst d t w+b*C Prod.snd e t w at hw
    rw [hw (s+t),hw s]
    ring
  have hright : q ∘ J =ᵐ[Q] C q (a*d+b*e) t := by
    filter_upwards [hlin] with w hw
    exact (hw t).symm
  rw [Measure.map_congr hleft,Measure.map_congr hright]
  have hstat := canonicalPositivePoissonStationaryIncrementsV1WeightedV1 q hq Q Pi K Z hd hqi (a*d+b*e) s t
  have heq := hstat.map_eq
  change Q.map (fun w => C q (a*d+b*e) (s+t) w-C q (a*d+b*e) s w) =
    Q.map (fun w => C q (a*d+b*e) t w-C q (a*d+b*e) 0 w) at heq
  have hz : ∀ w, C q (a*d+b*e) 0 w = 0 := by intro w; simp [C]
  simp only [hz,sub_zero] at heq
  rw [heq]

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta dX dY : Real) (Pi : Measure (Real × Real)) [SigmaFinite Pi]
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Lambda) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    let CX := C Prod.fst dX
    let CY := C Prod.snd dY
    (∀ t, Measurable (CX t) ∧ Measurable (CY t)) ∧
      P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (CX t w,CY t w)) ∧
      (∀ w, CX 0 w = 0 ∧ CY 0 w = 0) ∧
      (∀ᵐ w ∂Q, Monotone (fun t => CX t w) ∧ Monotone (fun t => CY t w) ∧
        ∀ t, ContinuousWithinAt (fun u => CX u w) (Ici t) t ∧
             ContinuousWithinAt (fun u => CY u w) (Ici t) t) ∧
      (∀ᵐ w ∂Q,
        (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
          let s := (Z i.1 i.2 w).1.toNNReal
          (CX s w-Function.leftLim (fun t => CX t w) s,
            CY s w-Function.leftLim (fun t => CY t w) s) = (Z i.1 i.2 w).2) ∧
        (∀ s : NNReal, 0 < s → 0 < CY s w-Function.leftLim (fun t => CY t w) s →
          ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ))) := by
  classical
  dsimp only
  have hb := hBivariate
  obtain ⟨_,_,heta,hdx,hdy,_,_,_,_,hs,hi,_⟩ := hb
  let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Lambda) =>
    c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  let CX := C Prod.fst dX
  let CY := C Prod.snd dY
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hmX (t : NNReal) : Measurable (CX t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 0 t).const_add _
  have hmY (t : NNReal) : Measurable (CY t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 0 t).const_add _
  have hzeroX (w : Lambda) : CX 0 w = 0 := by simp [CX,C]
  have hzeroY (w : Lambda) : CY 0 w = 0 := by simp [CY,C]
  have hregX := canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 dX hdx
  have hregY := canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 dY hdy
  have hLaw : ∀ t, P.map (fun w => (X t w,Y t w)) = Q.map (fun w => (CX t w,CY t w)) :=
    canonicalBivariatePoissonMarginalsV1 P Q X Y death eta dX dY Pi hBivariate K Z hd
  have hpath : P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (CX t w,CY t w)) := by
    apply pairWholePathLawEqOfMarginalsV1 P Q (fun t w => (X t w,Y t w)) (fun t w => (CX t w,CY t w))
    · intro t
      exact (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hBivariate.1.1 t).prodMk (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hBivariate.2.1.1 t)
    · exact fun t => ((hmX t).prodMk (hmY t)).aemeasurable
    · funext w
      simp [congrFun hBivariate.1.1.start_zero w,congrFun hBivariate.2.1.1.start_zero w]
    · funext w
      simp [hzeroX,hzeroY]
    · exact hJointStationary
    · exact canonicalCommonPoissonPairStationaryIncrementsV1 Q Pi K Z hd hs hi dX dY hdx hdy
    · exact hJointIndependent
    · exact commonPoissonPairIndependentIncrementsV1 Prod.fst Prod.snd measurable_fst measurable_snd Q Pi K Z hd hi1 hi2 dX dY
    · exact hLaw
    · exact bivariateWholePathAEMeasurableV1 P X Y hBivariate.1.1 hBivariate.2.1.1
    · exact (measurable_pi_iff.mpr (fun t => (hmX t).prodMk (hmY t))).aemeasurable
  refine ⟨fun t => ⟨hmX t,hmY t⟩,hpath,fun w => ⟨hzeroX w,hzeroY w⟩,?_,?_⟩
  · filter_upwards [hregX,hregY] with w h1 h2
    exact ⟨h1.1,h2.1,fun t => ⟨(h1.2 t).1,(h2.2 t).1⟩⟩
  · filter_upwards [canonicalBivariatePoissonMarkJumpV1 Q Pi K Z hd hs hi dX dY hdx hdy]
      with w h
    exact ⟨fun i hi ht => Prod.ext (h.1 i hi ht).1 (h.1 i hi ht).2,h.2⟩
