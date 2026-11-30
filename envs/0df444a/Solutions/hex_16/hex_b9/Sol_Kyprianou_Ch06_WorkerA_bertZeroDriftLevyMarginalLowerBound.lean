-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:57:48.588343+00:00
-- url     : https://prove2.me/submissions/acd06723-c26b-413b-a2b8-92fd09209023

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_ea.hex_84.Thm_Kyprianou_Ch06_WorkerA_bertSignedIntensityRestrictionIdentity
import Theorems.hex_27.hex_26.Thm_Kyprianou_Ch06_WorkerA_bertUncompensatedFiniteRegionWeakLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Theorems.hex_91.hex_3b.Thm_Kyprianou_Ch06_WorkerA_bertSignedWeakLimitLowerBound
import Theorems.hex_67.hex_94.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftUncompensatedExponent
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The positive and reflected negative signed Lévy measures have finite tails and finite capped moments. -/
theorem local_signed_data (nu : Measure Real) (hnu : IsLevyMeasure nu)
    (hBV : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    (∀ x > 0, U (Ici x) < ⊤ ∧ V (Ici x) < ⊤) ∧
    (∀ x > 0, (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂U) < ⊤ ∧
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V) < ⊤) ∧
    (∀ᵐ x ∂U, 0 < x) ∧ (∀ᵐ x ∂V, 0 < x) := by
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  have htail (x : Real) (hx : 0 < x) :=
    levy_foundations_finiteTail nu (IsLevyMeasure.isLevyMeasure_iff.mp hnu) hx
  have hU : ∀ᵐ x ∂U, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hV : ∀ᵐ x ∂V, 0 < x := by
    rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
      ae_map_iff measurable_neg.aemeasurable measurableSet_Ioi]
    filter_upwards [ae_restrict_mem (μ := nu) measurableSet_Iio] with x hx
    exact neg_pos.mpr hx
  have hm := Kyprianou.Ch05.bvMinAbsIntegrableV1 nu hnu hBV
  have hmoment (x : Real) (hx : 0 < x) :
      (∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu) < ⊤ := by
    have hbound : Integrable (fun u : Real => min x |u|) nu := by
      apply (hm.const_mul (max 1 x)).mono'
      · exact (by fun_prop : Measurable (fun u : Real => min x |u|)).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx.le (abs_nonneg u))]
        rcases le_total |u| 1 with h|h
        · rw [min_eq_right h]
          exact (min_le_right x |u|).trans
            (le_mul_of_one_le_left (abs_nonneg u) (le_max_left 1 x))
        · rw [min_eq_left h,mul_one]
          exact (min_le_left x |u|).trans (le_max_right 1 x)
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun u => le_min hx.le (abs_nonneg u))).mp hbound.2
  refine ⟨?_,?_,hU,hV⟩
  · intro x hx
    have hp : U (Ici x) ≤ nu {u : Real | x ≤ |u|} := by
      rw [show U = nu.restrict (Ioi (0 : Real)) from rfl,
        Measure.restrict_apply measurableSet_Ici]
      exact measure_mono fun u hu => hu.1.trans (le_abs_self u)
    have hn : V (Ici x) ≤ nu {u : Real | x ≤ |u|} := by
      rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
        Measure.map_apply measurable_neg measurableSet_Ici,
        Measure.restrict_apply (measurable_neg measurableSet_Ici)]
      exact measure_mono fun u hu => hu.1.trans (neg_le_abs u)
    exact ⟨hp.trans_lt (htail x hx),hn.trans_lt (htail x hx)⟩
  · intro x hx
    have hp : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂U) ≤
        ∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu := by
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (min x |u|) ∂U := by
          exact lintegral_mono' Measure.restrict_le_self
            (fun u => ENNReal.ofReal_le_ofReal (min_le_min_left x (le_abs_self u)))
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    have hn : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V) ≤
        ∫⁻ u, ENNReal.ofReal (min x |u|) ∂nu := by
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (min x u) ∂V := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ u in Iio (0 : Real), ENNReal.ofReal (min x (-u)) ∂nu := by
          rw [show V = (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x) from rfl,
            lintegral_map (by fun_prop) measurable_neg]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self
          (fun u => ENNReal.ofReal_le_ofReal (min_le_min_left x (neg_le_abs u)))
    exact ⟨hp.trans_lt (hmoment x hx),hn.trans_lt (hmoment x hx)⟩

/-- The two signed cutoffs can decrease independently in the compound Poisson weak approximation. -/
theorem local_signed_approx (nu : Measure Real) (t : NNReal)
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

/-- The original bounded-variation zero-drift Lévy marginal obeys the signed lower bound. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (t : NNReal) (a c : Real) (ha : 0 < a) (hc : 0 < c) (hca : c < a) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    (1-Real.exp (-(t : Real)*U.real (Ici a))) *
      (1-(t : Real)*(∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min c u) ∂V).toReal / c) ≤
      P.real {w | 0 < X t w} := by
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  have hnu : IsLevyMeasure nu := IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hTriplet.1,hTriplet.2.1⟩
  obtain ⟨hf,hA,hU,hV⟩ := local_signed_data
    nu hnu hBV.2
  let M : ProbabilityMeasure Real :=
    ⟨P.map (X t),Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable⟩
  obtain ⟨T,hb,hsigma,hmeasure,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hint (q : Real) := (Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
    b nu hnu hBV.2 (sub_eq_zero.mp hDrift) q).1
  have hch (q : Real) : charFun (M : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu) := by
    have hT : T = ⟨b,0,nu,hnu⟩ := by
      cases T
      simp_all
    change charFun (P.map (X t)) q = _
    rw [hchar,hT,(Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
      b nu hnu hBV.2 (sub_eq_zero.mp hDrift) q).2]
  have htfin (x : Real) (hx : 0 < x) : nu (Ici x) < ⊤ ∧ nu (Iic (-x)) < ⊤ := by
    have h := levy_foundations_finiteTail nu (IsLevyMeasure.isLevyMeasure_iff.mp hnu) hx
    exact ⟨(measure_mono (fun u hu => hu.trans (le_abs_self u))).trans_lt h,
      (measure_mono (show Iic (-x) ⊆ {u : Real | x ≤ |u|} from fun u hu => by
        have h' : x ≤ -u := by linarith [show u ≤ -x from hu]
        exact h'.trans (neg_le_abs u))).trans_lt h⟩
  let e (n : Nat) : Real := 1 / ((n : Real)+1)
  have he (n : Nat) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Q,hQ,hlim⟩ := local_signed_approx
    nu t hTriplet.1 htfin e e he he he0 he0 M hint hch
  have hsf (x : Real) (hx : 0 < x) :
      ((t : ENNReal) • U) (Ici x) < ⊤ ∧ ((t : ENNReal) • V) (Ici x) < ⊤ := by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (hf x hx).1,
      ENNReal.mul_lt_top ENNReal.coe_lt_top (hf x hx).2⟩
  have hcap : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min c u) ∂((t : ENNReal) • V)) < ⊤ := by
    rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hA c hc).2
  have hl := Kyprianou.Ch06.WorkerA.bertSignedWeakLimitLowerBound
    ((t : ENNReal) • U) ((t : ENNReal) • V) e e he he hsf Q M hQ hlim
      a c ha hc hca (he0.eventually (Iio_mem_nhds ha) |>.mono fun _ h => h.le) hcap
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.coe_toReal] at hl
  change _ ≤ (P.map (X t)).real (Ioi 0) at hl
  rw [measureReal_def,Measure.map_apply (hX.1 t) measurableSet_Ioi] at hl
  simpa only [measureReal_def,neg_mul,Set.preimage,Set.mem_Ioi] using hl
