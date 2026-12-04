-- Prove2me | solution 1 for realSourceBoundedVariationExactInitialSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:06:23.456543+00:00
-- url     : https://prove2.me/submissions/5ce4d772-7187-46bb-bcef-a12595bcdffe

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
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology

/-- Complete the general bounded-variation small-time drift limit. -/
private theorem bv_slope_general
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

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal |x| ∂nu) < ⊤) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w / (t : ℝ))
      (nhdsWithin (0 : NNReal) (Ioi 0))
      (nhds (b - ∫ x in {x : ℝ | |x| < 1}, x ∂nu)) := by
  have hSets : {x : ℝ | |x| < 1} = Ioo (-1 : ℝ) 1 := by ext x; simp [abs_lt]
  rw [hSets] at hBV ⊢
  let d := b - ∫ x in Ioo (-1 : ℝ) 1, x ∂nu
  obtain ⟨T, hb, hs, hn, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hnorm := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hcharN (t : NNReal) (xi : ℝ) :
      charFun (P.map (fun w => if t = 0 then 0 else X t w)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    have heq : (fun w => if t = 0 then 0 else X t w) =ᵐ[P] X t := by
      filter_upwards [hnorm] with w hw using hw t
    rw [Measure.map_congr heq, hchar]
  have hsl := bv_slope_general P (fun t w => if t = 0 then 0 else X t w)
    (Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX)
    T hcharN (by simpa [hs, hn] using hBV) d (by simp [d, hb, hn])
  filter_upwards [hsl, hnorm] with w hw hnw
  have heq : (fun t : NNReal => (if t = 0 then 0 else X t w) / (t : ℝ)) =
      (fun t : NNReal => X t w / (t : ℝ)) := by
    funext t
    rw [hnw t]
  rwa [heq] at hw
