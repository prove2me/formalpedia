-- Prove2me | solution 1 for actualAscendingHeightExponentPositiveFromNoncompoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:24:36.325186+00:00
-- url     : https://prove2.me/submissions/466f14b6-95c3-443a-bccc-a7a54f5cecc7

import Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_nonzeroUnkilledLaplaceExponentPositiveV1
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ b : ℝ, 0 < b → 0 < phiUp b := by
  classical
  have positiveLadderExponentOfNontrivialBoundaryV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : NNReal → Set Ω) (H : NNReal → Ω → ℝ)
      (a : ℝ) (k : ℝ → ℂ) (ha : 0 ≤ a)
      (hNonzero : ∃ ξ, k ξ ≠ 0)
      (hHeight : ∀ t : NNReal, ∀ᵐ w ∂P, 0 ≤ H t w)
      (hReal : ∀ t : NNReal, (∫ w, if w ∈ A t then Real.exp (-H t w) else 0 ∂P) =
        Real.exp (-(t : ℝ)*a))
      (hComplex : ∀ t : NNReal, ∀ ξ : ℝ,
        (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) =
          Complex.exp (-(↑(t : ℝ) : ℂ)*k ξ)) : 0 < a := by
    by_contra hn
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha
    obtain ⟨ξ,hξ⟩ := hNonzero
    apply hξ
    symm
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    let t := r.toNNReal
    let f (w : Ω) := if w ∈ A t then Real.exp (-H t w) else 0
    have hIf : (∫ w, f w ∂P) = 1 := by simpa [f, ha0] using hReal t
    have hf : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hIf
      norm_num at hIf
    have hs : ∀ᵐ w ∂P, 0 ≤ 1 - f w := by
      filter_upwards [hHeight t] with w hw
      by_cases hA : w ∈ A t
      · simp only [f,hA, if_true, sub_nonneg]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
      · simp [f,hA]
    have hInt : (∫ w, 1-f w ∂P) = 0 := by
      rw [integral_sub (integrable_const _) hf, integral_const, hIf]
      simp
    have hh := (integral_eq_zero_iff_of_nonneg_ae hs ((integrable_const (1 : ℝ)).sub hf)).mp hInt
    have hAH : ∀ᵐ w ∂P, w ∈ A t ∧ H t w = 0 := by
      filter_upwards [hh] with w hw
      change 1-f w = 0 at hw
      by_cases hm : w ∈ A t
      · have hf1 : Real.exp (-H t w) = Real.exp 0 := by
          simp only [f,hm,if_true] at hw
          rw [Real.exp_zero]
          linarith
        exact ⟨hm, neg_eq_zero.mp (Real.exp_injective hf1)⟩
      · simp [f,hm] at hw
    have hC := hComplex t ξ
    have he : (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) = 1 := by
      calc
        _ = ∫ _w : Ω, (1 : ℂ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hAH] with w hw
          simp [hw.1,hw.2]
        _ = _ := by simp
    rw [he] at hC
    simpa [t, Real.coe_toNNReal _ hr] using hC
  classical
  let τ (r : NNReal) (w : Omega) := inverseLocalTime Lup r w
  let H (r : NNReal) (w : Omega) := runningMaximum X ((τ r w).untopD 0) w
  let A (r : NNReal) := {w | τ r w ≠ ⊤}
  let Fv (r : NNReal) (w : Omega) := if w ∈ A r then Real.exp (-(H r w)) else 0
  have hH (r : NNReal) : ∀ᵐ w ∂P, 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hpath
    let t := (τ r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hpath s).1) (fun s => by
        rcases (hpath s).2 with (rfl | h)
        · exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
      ⟨b,fun y ⟨s,hs,hy⟩ => hy ▸ hb ⟨⟨s,hs⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hF (r : NNReal) : (∫ w, Fv r w ∂P) = Real.exp (-(r:ℝ)*phiUp 1) := by
    simpa only [Fv,A,mem_setOf_eq,τ,H,ite_not,neg_one_mul] using hAscendingLaw r 1 zero_le_one
  have ha0 : 0 ≤ phiUp 1 := by
    obtain ⟨he,hd,_,_,h⟩ := hHTriplet
    rw [h 1 zero_le_one]
    have hi : 0 ≤ ∫ z in Ioi 0, 1-Real.exp (-(1:ℝ)*z) ∂PiH := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := PiH) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp; exact (le_of_lt hz)))
    linarith
  have hk : ∃ ξ : ℝ, kappaUp (-(Complex.I*(ξ:ℂ))) ≠ 0 := by
    obtain ⟨ξ,hξ⟩ := noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound Psi hPsi
    exact ⟨ξ,fun h => hξ (by rw [← hWienerHopfNormalization ξ,h,zero_mul])⟩
  have ha : 0 < phiUp 1 := positiveLadderExponentOfNontrivialBoundaryV1 P A H (phiUp 1)
    (fun ξ : ℝ => kappaUp (-(Complex.I*(ξ:ℂ)))) ha0 hk hH (fun t => by
      calc
        _ = ∫ w, Fv t w ∂P := by
          apply integral_congr_ae
          filter_upwards with w
          by_cases hw : w ∈ A t <;> simp [Fv,hw]
        _ = _ := hF t) (fun t ξ => by
      simpa only [A,mem_setOf_eq,τ,H,ite_not] using hUpCharacteristic t ξ)
  intro b hb
  rcases eq_or_lt_of_le hHTriplet.1 with he|he
  · subst etaUp
    exact Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1 driftUp PiH phiUp hHTriplet ha b hb
  · exact he.trans_le (Kyprianou.Ch05.passageExponentGeKillingV1 etaUp driftUp PiH phiUp hHTriplet b hb.le)
