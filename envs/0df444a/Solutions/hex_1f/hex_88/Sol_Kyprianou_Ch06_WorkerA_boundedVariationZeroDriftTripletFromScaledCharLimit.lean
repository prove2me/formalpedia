-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.boundedVariationZeroDriftTripletFromScaledCharLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:42:53.568361+00:00
-- url     : https://prove2.me/submissions/454dd5c7-6fef-429b-a9e0-c4a6014c2d84

import Theorems.hex_6d.hex_eb.Thm_Kyprianou_Ch04_bvPathRepV1
import Theorems.hex_8a.hex_72.Thm_Kyprianou_Ch04_bvCompactPathDerivativeV1
import Theorems.hex_b2.hex_71.Thm_Kyprianou_Ch04_rationalSlopeAtInteriorV1
import Theorems.hex_c8.hex_0d.Thm_Kyprianou_Ch04_stationaryRationalDriftAtOriginV1
import Theorems.hex_43.hex_aa.Thm_Kyprianou_Ch04_rationalRightLimitBridgeV1
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_e5.hex_78.Thm_Kyprianou_Ch02_levyBVForcesZeroGaussianV1
import Theorems.hex_6f.hex_36.Thm_Kyprianou_Ch02_levyBVForcesFirstJumpMomentV1
import Theorems.hex_25.hex_79.Thm_Kyprianou_Ch02_realCharFunLimitOfAETendstoV1
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem bv_slope_general
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (hLevy : ProbabilityTheory.IsLevyProcess X P)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hTriplet : forall (t : NNReal) (xi : Real),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
      (∫⁻ y in Set.Ioo (-1 : Real) 1,
        ENNReal.ofReal |y| ∂triplet.levyMeasure) < ⊤)
    (drift : Real)
    (hDrift : drift =
       triplet.drift -
         ∫ y in Set.Ioo (-1 : Real) 1, y ∂triplet.levyMeasure)
    :
    ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => X t omega / (t : Real))
        (nhdsWithin (0 : NNReal) (Set.Ioi 0))
        (nhds drift) := by
  have hrep := Kyprianou.Ch04.bvPathRepV1 P X hLevy triplet hTriplet hBV drift hDrift
  have hA : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun r : ℚ =>
        (X (Real.toNNReal s + Real.toNNReal (r : ℝ)) ω - X (Real.toNNReal s) ω) /
          (Real.toNNReal (r : ℝ) : ℝ))
        (nhdsWithin (0 : ℚ) (Ioi 0)) (nhds drift) := by
    filter_upwards [hrep] with ω hr
    filter_upwards [Kyprianou.Ch04.bvCompactPathDerivativeV1 (fun t => X t ω) drift hr,
      ae_restrict_mem measurableSet_Ioo] with s hs hm
    exact Kyprianou.Ch04.rationalSlopeAtInteriorV1 (fun t => X t ω) drift s hm.1.le hs
  have h0 := Kyprianou.Ch04.stationaryRationalDriftAtOriginV1 P X hLevy drift hA
  filter_upwards [h0, hLevy.cadlag_ae] with ω hω hc
  apply (Kyprianou.Ch04.rationalRightLimitBridgeV1 (fun t => X t ω / (t : ℝ)) drift ?_).mp hω
  intro t ht
  exact (hc t).1.div continuous_subtype_val.continuousWithinAt (by exact_mod_cast ht.ne')


theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hPath : ∀ᵐ w ∂P, LocallyBoundedVariationOn (fun t => X t w) univ)
    (r : Nat → NNReal) (hr : Tendsto r atTop (𝓝[>] (0 : NNReal)))
    (hlim : ∀ xi : Real, Tendsto (fun n => charFun
      (P.map (fun w => X (r n) w / (r n : Real))) xi) atTop (𝓝 1)) :
    ∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
      IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
      (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
      b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0 := by
  have hsource := WorkerA.publishedLevyToChapterSixSource P X hX hm
  obtain ⟨b,sigma2,nu,hT⟩ := WorkerA.realLevyTripletExists P X hsource
  obtain ⟨T,hb,hs,hn,hchar⟩ := Bridges.tripletToPublished P X b sigma2 nu hm hT
  have hnu : IsLevyMeasure nu := IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hT.1,hT.2.1⟩
  let s := NNReal.sqrt sigma2
  have hsq : s^2 = sigma2 := NNReal.sq_sqrt sigma2
  have he : T = ⟨-(-b),s^2,nu,hnu⟩ := by
    cases T
    simp_all
  have hc : ∀ t : NNReal, ∀ xi : Real, charFun (P.map (X t)) xi =
      Complex.exp (((t : Real) : Complex)*Kyprianou.Ch01.levyTripleExponent
        ⟨-(-b),s^2,nu,hnu⟩ xi) := by
    intro t xi
    rw [← he,hchar]
  have hsz := Kyprianou.Ch02.levyBVForcesZeroGaussianV1 (-b) s nu hnu P X hX hc hPath
  have hsig : sigma2 = 0 := by rw [← hsq,hsz]; simp
  have hi := Kyprianou.Ch02.levyBVForcesFirstJumpMomentV1 (-b) s nu hnu P X hX hc hPath
  have hfin : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ := by
    have hi' := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun x : Real => le_min zero_le_one (abs_nonneg x)))).mp hi.2
    apply lt_of_le_of_lt _ hi'
    calc
      _ = ∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal (min 1 |x|) ∂nu := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        change ENNReal.ofReal |x| = ENNReal.ofReal (min 1 |x|)
        rw [min_eq_right (abs_lt.mpr hx).le]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  let d := b - ∫ x in Ioo (-1 : Real) 1, x ∂nu
  have hsl := bv_slope_general P X hX T hchar
    (by simpa [hs,hn] using And.intro hsig hfin) d (by simp [d,hb,hn])
  have hsl' : ∀ᵐ w ∂P, Tendsto (fun n => X (r n) w/(r n : Real)) atTop (𝓝 d) := by
    filter_upwards [hsl] with w hw
    exact hw.comp hr
  have hd (xi : Real) : charFun (Measure.dirac d) xi = 1 := by
    have hh := Kyprianou.Ch02.realCharFunLimitOfAETendstoV1 P
      (fun n w => X (r n) w/(r n : Real)) (fun _ => d)
      (fun n => (hm (r n)).div_const _) measurable_const hsl' xi
    rw [Measure.map_const,measure_univ,one_smul] at hh
    exact tendsto_nhds_unique hh (hlim xi)
  have hdir : Measure.dirac d = Measure.dirac (0 : Real) := by
    apply Measure.ext_of_charFun
    funext xi
    rw [hd]
    simp [charFun_dirac]
  have hd0 : d = 0 := by
    by_contra hne
    have heq := congrArg (fun mu : Measure Real => mu {d}) hdir
    simp [hne,Ne.symm hne] at heq
  exact ⟨b,sigma2,nu,hT,hsig,hfin,hd0⟩
