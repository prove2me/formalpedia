-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertIndependentSignedCutoffWeakApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:54:00.404453+00:00
-- url     : https://prove2.me/submissions/035d828a-2b3c-495f-a19e-ac023a9f44cb

import Theorems.hex_ea.hex_84.Thm_Kyprianou_Ch06_WorkerA_bertSignedIntensityRestrictionIdentity
import Theorems.hex_27.hex_26.Thm_Kyprianou_Ch06_WorkerA_bertUncompensatedFiniteRegionWeakLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The two signed cutoffs can decrease independently in the compound Poisson weak approximation. -/
theorem solution (nu : Measure Real) (t : NNReal)
    (hzero : nu {0} = 0)
    (hfin : ∀ x > 0, nu (Ici x) < ⊤ ∧ nu (Iic (-x)) < ⊤)
    (e d : Nat → Real) (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (he0 : Tendsto e atTop (𝓝 0)) (hd0 : Tendsto d atTop (𝓝 0))
    (M : ProbabilityMeasure Real)
    (hint : ∀ q : Real, Integrable
      (fun x : Real => Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) nu)
    (hchar : ∀ q : Real, charFun (M : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu)) :
    ∃ Q : Nat → ProbabilityMeasure Real,
      (∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
        (((t : ENNReal) • nu.restrict (Ioi (0 : Real))).restrict (Ici (e n)) +
        ((((t : ENNReal) • (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)).restrict (Ici (d n))).map (fun x : Real => -x)))) ∧
      Tendsto Q atTop (𝓝 M) := by
  let B (n : Nat) := Ici (e n) ∪ Iic (-d n)
  have hB (n : Nat) : MeasurableSet (B n) :=
    measurableSet_Ici.union measurableSet_Iic
  have hBfin (n : Nat) : nu (B n) < ⊤ :=
    (measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(hfin _ (he n)).1,(hfin _ (hd n)).2⟩)
  have hae : ∀ᵐ x ∂nu, x ≠ (0 : Real) := by
    rw [ae_iff]
    simpa using hzero
  have hcover : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∈ B n := by
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hneg|hpos
    · have h := hd0.eventually (Iio_mem_nhds (neg_pos.mpr hneg))
      filter_upwards [h] with n hn
      exact Or.inr (by change x ≤ -d n; linarith)
    · have h := he0.eventually (Iio_mem_nhds hpos)
      filter_upwards [h] with n hn
      exact Or.inl hn.le
  obtain ⟨Q,hQ,hlim⟩ := Kyprianou.Ch06.WorkerA.bertUncompensatedFiniteRegionWeakLimit
    nu t B hB hBfin hcover M hint hchar
  refine ⟨Q,?_,hlim⟩
  intro n
  rw [Kyprianou.Ch06.WorkerA.bertSignedIntensityRestrictionIdentity nu (e n) (d n)
    (he n) (hd n) (t : ENNReal)]
  exact hQ n
