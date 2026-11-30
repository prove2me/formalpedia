-- Prove2me | solution 2 for Kyprianou.Ch06.wienerHopfCanonicalEpochLawsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:48:31.482398+00:00
-- url     : https://prove2.me/submissions/013ff10b-bdc8-46aa-8691-f394cacb8a5e

import Theorems.hex_f9.hex_d1.Thm_Kyprianou_Ch06_Bridges_noncompoundUniqueCompletedExtremaAtExpTimeV2
import Theorems.hex_55.hex_6c.Thm_Kyprianou_Ch06_Bridges_canonicalUniqueCompletedEpochContactV2
import Theorems.hex_e2.hex_17.Thm_Kyprianou_Ch06_Bridges_continuousSignedEpochPairsFromUniqueExtremaV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_02.hex_86.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochPairMeasurabilityV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set ProbabilityTheory

/-- Canonical extrema epochs, measurability and reversal law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    AEMeasurable positivePair P ∧ AEMeasurable negativePair P ∧
    AEMeasurable (fun omega => (D omega, low omega)) P ∧
    (∀ᵐ omega ∂P,
      G omega ≤ e omega ∧ D omega ≤ e omega ∧
      G omega = lastEpochAtRunningMaximum X (e omega) omega ∧
      D omega = lastEpochAtRunningMinimum X (e omega) omega) ∧
    Measure.map negativePair P =
      Measure.map (fun omega => (D omega, low omega)) P := by
  dsimp only
  let Y := fun t w => -X t w
  let high := fun w => runningMaximum X (e w) w
  let lowNeg := fun w => runningMaximum Y (e w) w
  let S (Z : NNReal → Omega → Real) (w : Omega) := {r : NNReal | r ≤ e w ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u : Real)-(r : Real)| < eps ∧ runningMaximum Z (e w) w-eps < Z u w}
  let G := fun w => sSup (S X w)
  let D := fun w => sSup (S Y w)
  have hD : (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real)-(r : Real)| < eps ∧ X u w < -lowNeg w+eps}) = D := by
    funext w
    change sSup _ = sSup (S Y w)
    congr 1
    ext r
    simp only [S,mem_setOf_eq,Y]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;> intro eps heps <;>
      obtain ⟨u,hu,hd,hx⟩ := h.2 eps heps <;> exact ⟨u,hu,hd,by linarith⟩
  have hpos : ∀ᵐ w ∂P, 0 < e w := by
    have hmeas : MeasurableSet {w | 0 < e w} :=
      measurableSet_lt measurable_const hExpMeas
    have hmass : P {w | 0 < e w} = 1 := by simpa using hExp 0
    rw [ae_iff]
    change P ({w | 0 < e w}ᶜ) = 0
    rw [measure_compl hmeas (measure_ne_top _ _),measure_univ,hmass,tsub_self]
  have hleft := Bridges.realLevyIndependentClockLeftContinuousV2 P X hX e
    hExpMeas hpos hExpIndependent
  have huniq := Bridges.noncompoundUniqueCompletedExtremaAtExpTimeV2 P X F
    Lup Ldown e p hp hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent
  have hgeom : ∀ᵐ w ∂P,
      0 < e w ∧ G w ≤ e w ∧ D w ≤ e w ∧
      G w = lastEpochAtRunningMaximum X (e w) w ∧
      D w = lastEpochAtRunningMinimum X (e w) w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r ∈ S X w, r = G w) ∧ (∀ r ∈ S Y w, r = D w) := by
    filter_upwards [hpos,hleft,huniq,hX.2.2.2.2] with w hwe hl hu hc
    have hr (t : NNReal) := (hc t).1
    have hl' (t : NNReal) : ∃ x : Real,
        Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (nhds x) := by
      by_cases ht : t = 0
      · subst t
        exact ⟨0,by simp⟩
      · exact (hc t).2.resolve_left ht
    have hB (c : Real) (t : NNReal) :
        BddAbove ((fun u => c*X u w) '' Icc 0 t) := by
      have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => c*X u w) (fun r => tendsto_const_nhds.mul (hr r).tendsto)
        (fun r => by
          obtain ⟨x,hx⟩ := hl' r
          exact ⟨c*x,tendsto_const_nhds.mul hx⟩) t
      convert hb using 1
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u,hu⟩,rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨u.val,u.property,rfl⟩
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      simpa only [one_mul] using hB 1 t
    have hbn (t : NNReal) : BddAbove ((fun u => Y u w) '' Icc 0 t) := by
      simpa only [Y,neg_one_mul] using hB (-1) t
    obtain ⟨hg,hgu,hgc⟩ := Bridges.canonicalUniqueCompletedEpochContactV2
      X w (e w) hwe hr hl hb hu.1
    obtain ⟨hd,hdu,hdc⟩ := Bridges.canonicalUniqueCompletedEpochContactV2
      Y w (e w) hwe (fun t => (hr t).neg) hl.neg hbn hu.2
    exact ⟨hwe,hg.1,hd.1,hgc.symm,hdc.symm,hb _,hbn _,hr,hl,hgu,hdu⟩
  have hm := wienerHopfCanonicalEpochPairMeasurabilityV2 P X F Lup Ldown
    e p psi kappa kappaHat hp hX hNonCompound hLup hLdown hExpMeas hExp
    hExpIndependent hPsi hKappa hKappaHat hKappaHolomorphic
    hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  have hgeom' : ∀ᵐ w ∂P,
      0 < e w ∧ G w ≤ e w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧ high w-eps < X v w) → r = G w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧ lowNeg w-eps < -X v w) → r = D w) := by
    filter_upwards [hgeom] with w hw
    rcases hw with ⟨ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hl⟩
    exact ⟨ha,hb,hg,hh,hi,hj,fun r hr hx => hk r ⟨hr,hx⟩,
      fun r hr hx => hl r ⟨hr,hx⟩⟩
  have hpair := Bridges.continuousSignedEpochPairsFromUniqueExtremaV2
    P X hX e G D hExpMeas p hp hExp hExpIndependent hgeom'
  let c : Real × Real → NNReal × Real := fun z => (z.1.toNNReal,z.2)
  have hc : Measurable c := by fun_prop
  have hid := hpair.2.2.2.2.comp hc
  have hmap : Measure.map (fun w => (e w-G w,X (e w) w-high w)) P =
      Measure.map (fun w => (D w,-lowNeg w)) P := by
    have hh := hid.map_eq
    change Measure.map (fun w => (Real.toNNReal ((e w-G w : NNReal) : Real),
      X (e w) w-high w)) P =
      Measure.map (fun w => (Real.toNNReal (D w : Real),-lowNeg w)) P at hh
    simpa only [Real.toNNReal_coe] using hh
  have hcontact : ∀ᵐ w ∂P, G w ≤ e w ∧ D w ≤ e w ∧
      G w = lastEpochAtRunningMaximum X (e w) w ∧
      D w = lastEpochAtRunningMinimum X (e w) w :=
    hgeom.mono fun w h => ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  let D0 := fun w => sSup {r : NNReal | r ≤ e w ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u : Real)-(r : Real)| < eps ∧ X u w < -lowNeg w+eps}
  have hD0 : D0 = D := hD
  change AEMeasurable (fun w => (G w,high w)) P ∧
    AEMeasurable (fun w => (e w-G w,X (e w) w-high w)) P ∧
    AEMeasurable (fun w => (D0 w,-lowNeg w)) P ∧
    (∀ᵐ w ∂P, G w ≤ e w ∧ D0 w ≤ e w ∧
      G w = lastEpochAtRunningMaximum X (e w) w ∧
      D0 w = lastEpochAtRunningMinimum X (e w) w) ∧
    Measure.map (fun w => (e w-G w,X (e w) w-high w)) P =
      Measure.map (fun w => (D0 w,-lowNeg w)) P
  refine ⟨hm.1,hm.2.1,hm.2.2,?_,?_⟩
  · rw [hD0]
    exact hcontact
  · rw [hD0]
    exact hmap
