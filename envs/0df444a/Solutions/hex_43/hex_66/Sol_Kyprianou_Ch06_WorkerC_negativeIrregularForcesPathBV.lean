-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.negativeIrregularForcesPathBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:29:46.752628+00:00
-- url     : https://prove2.me/submissions/d2a10201-092d-40e7-9242-fd43df6e9534

import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_d6.hex_23.Thm_Kyprianou_Ch02_levyFiniteVariationMonotoneJordanRepresentationV1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    IsIrregularFor P X 0 (Set.Iio 0) →
      (∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) := by
  intro hirr
  let Z : NNReal → Omega → Real := fun t w => -X t w
  have hZ := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨b, sigma2, nu, hTrip⟩ := Kyprianou.Ch06.WorkerA.realLevyTripletExists P Z hZ
  have hnot : ¬ IsRegularFor P Z 0 (Set.Ioi 0) := by
    intro h
    have he : firstEntranceTime Z 0 (Set.Ioi 0) =
        firstEntranceTime X 0 (Set.Iio 0) := by
      funext w
      unfold firstEntranceTime
      congr 2
      ext t
      simp [Z]
    unfold IsRegularFor at h
    unfold IsIrregularFor at hirr
    rw [he, hirr] at h
    exact zero_ne_one h
  have hBV : sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ := by
    by_contra h
    exact hnot (Kyprianou.Ch06.WorkerA.positiveRegularityUBV P Z hZ b sigma2 nu hTrip h)
  obtain ⟨Q, hQb, hQs, hQnu, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P Z b sigma2 nu hZ.1 hTrip
  have hsmall : IntegrableOn (fun x : Real => |x|) (Set.Ioo (-1) 1) nu :=
    ⟨(by fun_prop : Measurable (fun x : Real => |x|)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => abs_nonneg x))).mpr hBV.2⟩
  have hsq : Integrable (fun x : Real => min 1 (x^2)) nu :=
    ⟨(by fun_prop : Measurable (fun x : Real => min 1 (x^2))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => by positivity))).mpr hTrip.2.1⟩
  have hdom := (hsmall.integrable_indicator measurableSet_Ioo).add hsq
  have hint : Integrable (fun x : Real => min 1 |x|) nu := by
    apply hdom.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hx : x ∈ Set.Ioo (-1 : Real) 1
    · simp only [Pi.add_apply, Set.indicator_of_mem hx]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
    · simp only [Pi.add_apply, Set.indicator_of_notMem hx, zero_add]
      have hx' : 1 ≤ |x| := by
        by_contra! hh
        exact hx (abs_lt.mp hh)
      have hxx : 1 ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      rw [min_eq_left hx', min_eq_left hxx]
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else Z t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P Z hZ
  have heq : ∀ᵐ w ∂P, ∀ t, Y t w = Z t w := by
    filter_upwards [hZ.2.1] with w hw
    intro t
    by_cases ht : t = 0 <;> simp [Y, Z, ht, hw]
  have hnu : ProbabilityTheory.IsLevyMeasure nu := by
    rw [← hQnu]
    exact Q.levyMeasure_isLevyMeasure
  let Q' : ProbabilityTheory.LevyKhintchineTriple := ⟨-(-b), (0 : NNReal)^2, nu, hnu⟩
  have hQ : Q = Q' := by
    rcases Q with ⟨d,v,m,hm⟩
    change d = b at hQb
    change v = sigma2 at hQs
    change m = nu at hQnu
    subst d
    subst v
    subst m
    simp [Q', hBV.1]
  have hcharY (t : NNReal) (xi : Real) :
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent Q' xi) := by
    have he : Y t =ᵐ[P] Z t := by filter_upwards [heq] with w hw using hw t
    rw [Measure.map_congr he, hchar]
    exact congrArg (fun R : ProbabilityTheory.LevyKhintchineTriple =>
      Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent R xi)) hQ
  have hj := Kyprianou.Ch02.levyFiniteVariationMonotoneJordanRepresentationV1
    (-b) 0 nu hnu P Y hY hcharY ⟨rfl, hint⟩
  filter_upwards [hj, heq] with w hw hwy
  obtain ⟨f, g, hf, hg, hfg⟩ := hw
  have hrep (t : NNReal) : X t w = g t - f t := by
    have h := hfg t
    rw [hwy t] at h
    change -X t w = f t - g t at h
    linarith
  intro T
  refine ⟨g T - g 0 + (f T - f 0), by
    have := hg (show (0 : NNReal) ≤ T from zero_le)
    have := hf (show (0 : NNReal) ≤ T from zero_le)
    linarith, ?_⟩
  intro n times ht hT
  have hsum (k : NNReal → Real) (hk : Monotone k) :
      (∑ i : Fin n, (k (times i.succ) - k (times i.castSucc))) ≤ k T - k 0 := by
    let a : Nat → Real := fun j => k (times ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    have htel : (∑ i : Fin n, (k (times i.succ) - k (times i.castSucc))) =
        a n - a 0 := by
      rw [← Finset.sum_range_sub]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      simp [a, min_eq_left (Nat.succ_le_of_lt i.isLt), min_eq_left i.isLt.le] <;> rfl
    rw [htel]
    have h1 := hk hT
    have h0 := hk (show (0 : NNReal) ≤ times 0 from zero_le)
    dsimp [a]
    simp only [min_self, Nat.zero_min]
    change k (times (Fin.last n)) - k (times 0) ≤ _
    linarith
  calc
    _ ≤ ∑ i : Fin n, ((g (times i.succ) - g (times i.castSucc)) +
        (f (times i.succ) - f (times i.castSucc))) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hrep, hrep]
      have hle : times i.castSucc ≤ times i.succ := ht.monotone (by change i.val ≤ i.val + 1; omega)
      have hf' := hf hle
      have hg' := hg hle
      rw [abs_le]
      constructor <;> linarith
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (hsum g hg) (hsum f hf)
