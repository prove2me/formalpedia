-- Prove2me | solution 1 for Kyprianou.Ch06.wienerHopfCanonicalEpochPairMeasurabilityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:48:53.435741+00:00
-- url     : https://prove2.me/submissions/90d4f26c-966d-418a-a140-a628158dd382

import Theorems.hex_0c.hex_e0.Thm_Kyprianou_Ch06_Bridges_completedMaximumEpochAEMeasurableV2
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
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

open Kyprianou.Ch06

/-- Measurability of the three canonical exponential-time extremum pairs. -/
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
    AEMeasurable (fun omega => (D omega, low omega)) P := by
  dsimp only
  let high := fun w => runningMaximum X (e w) w
  let Y := fun t w => -X t w
  let lowNeg := fun w => runningMaximum Y (e w) w
  have hpos : ∀ᵐ w ∂P, 0 < e w := by
    have hmeas : MeasurableSet {w | 0 < e w} :=
      measurableSet_lt measurable_const hExpMeas
    have hmass : P {w | 0 < e w} = 1 := by simpa using hExp 0
    rw [ae_iff]
    change P ({w | 0 < e w}ᶜ) = 0
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hmass, tsub_self]
  have hY := Bridges.negRealLevyProcessV2 P X hX
  have hh : AEMeasurable high P :=
    (randomPositiveTimeMaximumMeasurable P X hX e hExpMeas hpos).1
  have hl : AEMeasurable lowNeg P :=
    (randomPositiveTimeMaximumMeasurable P Y hY e hExpMeas hpos).1
  have hRC : ∀ᵐ w ∂P, ∀ t,
      ContinuousWithinAt (fun u => X u w) (Set.Ici t) t :=
    hX.2.2.2.2.mono (fun _ hw t => (hw t).1)
  have hRCY : ∀ᵐ w ∂P, ∀ t,
      ContinuousWithinAt (fun u => Y u w) (Set.Ici t) t :=
    hY.2.2.2.2.mono (fun _ hw t => (hw t).1)
  have hend := Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
    P X hX.1 hRC e hExpMeas
  have hendY : AEMeasurable (fun w => Y (e w) w) P := hend.neg
  have hne (Z : NNReal → Omega → Real) :
      ∀ᵐ w ∂P, ∀ eps : Real, 0 < eps →
        ∃ u : NNReal, u ≤ e w ∧ runningMaximum Z (e w) w - eps < Z u w := by
    filter_upwards [] with w
    intro eps heps
    unfold runningMaximum
    have hS : ((fun u => Z u w) '' Set.Icc 0 (e w)).Nonempty :=
      ⟨Z 0 w, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hS
      (show sSup ((fun u => Z u w) '' Set.Icc 0 (e w)) - eps <
        sSup ((fun u => Z u w) '' Set.Icc 0 (e w)) by linarith)
    exact ⟨u, hu.2, hv⟩
  have hg := Bridges.completedMaximumEpochAEMeasurableV2
    P X e high hExpMeas hX.1 hh hend hRC (hne X)
  have hd := Bridges.completedMaximumEpochAEMeasurableV2
    P Y e lowNeg hExpMeas hY.1 hl hendY hRCY (hne Y)
  refine ⟨hg.prodMk hh, (hExpMeas.aemeasurable.sub hg).prodMk (hend.sub hh), ?_⟩
  have hdeq : (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real) - (r : Real)| < eps ∧ lowNeg w - eps < Y u w}) =
      (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real) - (r : Real)| < eps ∧ X u w < -lowNeg w + eps}) := by
    funext w
    congr 1
    ext r
    simp only [Set.mem_setOf_eq, Y]
    constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> intro eps heps <;>
      obtain ⟨u, hu, hd, hx⟩ := h.2 eps heps <;> exact ⟨u, hu, hd, by linarith⟩
  rw [hdeq] at hd
  exact hd.prodMk hl.neg
