-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:32:52.314335+00:00
-- url     : https://prove2.me/submissions/1090b994-f3c2-4abc-b2ab-fef0eb2176f3

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds

set_option Elab.async false


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal
section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _























end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false







@[simp] private theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] private theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] private theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]


@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl


@[simp] private theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] private theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] private theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private def tail310Escape (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool)
    (i : Fin 3) : Row 16 :=
  asRow ((fun t => ρ*signedPairForm s i (o i 0) t)-signedPairForm s i (o i 1))

private theorem tail310Escape.sound {p : ℝ} {X : Matrix3} (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3)
    (s : Fin 3 → Fin 3 → Bool) (i : Fin 3)
    (bound : (ρ:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1)) :
    (tail310Escape ρ o s i).eval (chartPoint p X)≤(tail310Escape ρ o s i).bound := by
  simpa only [tail310Escape,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_signedPair,
    Rat.cast_zero] using sub_nonpos.mpr bound


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP19883D6400N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231269620096, 10231269620099), (10464234352583, 10464234352586), (10698880655499, 10698880655502),
  (10935195296315, 10935195296318), (11173165340396, 11173165340399), (11412778140065, 11412778140068), (11654021324208, 11654021324211),
  (11896882788406, 11896882788409), (12141350685547, 12141350685550), (12387413416898, 12387413416901), (12635059623595, 12635059623598),
  (12884278178543, 12884278178546), (13135058178691, 13135058178694), (13387388937656, 13387388937659), (13641259978691, 13641259978694),
  (13896661027959, 13896661027962), (14153582008109, 14153582008112), (14412013032131, 14412013032134), (14671944397480, 14671944397483),
  (14933366580442, 14933366580445), (15196270230744, 15196270230747), (15460646166386, 15460646166389), (15726485368688, 15726485368691),
  (15993778977530, 15993778977533), (16262518286795, 16262518286798), (16532694739986, 16532694739989), (16804299926012, 16804299926015),
  (17077325575147, 17077325575150), (17351763555138, 17351763555141), (17627605867460, 17627605867463), (17904844643717, 17904844643720),
  (18183472142171, 18183472142174), (18463480744405, 18463480744408), (18744862952100, 18744862952103), (19027611383937, 19027611383940),
  (19311718772602, 19311718772605), (19597177961902, 19597177961905), (19883981903977, 19883981903980), (20172123656614, 20172123656617),
  (20461596380652, 20461596380655), (20752393337468, 20752393337471), (21044507886560, 21044507886563), (21337933483200, 21337933483203),
  (21632663676168, 21632663676171), (21928692105564, 21928692105567), (22226012500686, 22226012500689), (22524618677975, 22524618677978),
  (22824504539031, 22824504539034), (23125664068690, 23125664068693), (23428091333155, 23428091333158), (23731780478194, 23731780478197),
  (24036725727388, 24036725727391), (24342921380431, 24342921380434), (24650361811489, 24650361811492), (24959041467596, 24959041467599),
  (25268954867112, 25268954867115), (25580096598211, 25580096598214), (25892461317429, 25892461317432), (26206043748240, 26206043748243),
  (26520838679681, 26520838679684), (26836840965016, 26836840965019), (27154045520433, 27154045520436), (27472447323782, 27472447323785),
  (27792041413347, 27792041413350)
]

private def supportGrid310SharedP19883D6400N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP19883D6400N64[i.val]!⟩

private theorem supportGridValid310SharedP19883D6400N64 : supportGrid310SharedP19883D6400N64.Valid (19883/13483:ℚ) (19883/13483:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal
end

section


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[989242592896356288457046850157450827983944586635292711162987501906827389634379522910040605925232131985888944834108404904652848353675592842065638220970866974393248734505112615510943870322296009813505500549857211785485726939629297014443591381100242622581481285524991172196233024481367694171755124996422488620308577495366037201717614040059814844615950886669678111129532028156618237328258172124779547121678478307479287,
  1013328804234962692378872665302600653956043620466057311383813043602897859753993742997931874591711668123257572958285366482517888164958953660840762673264786462982000055585124261841636779627988624368628136416134356457970818301762899470657099766691083405495041475971866831827481041620171009573425654618082746421529392246867203589357006076829516323056170431631306465452398464359588774288181362424726379822827347466927316,
  998848954312291040000211822910789228333122895840673146697891801662918724219980074790894597658536852686530179058388611943283951536103833336531256977410025466805914817983024155557907164528959999208668606057964866514420187397145580978580930499447996255679894974282721229488836251083963123396602773190658512996771270554208965567604366140731117222604604993160725704656202496017270297486057675024459955360952896593135439,
  946179550230468274235559972732009705597746816450147038694423190228773991650226232805248874000684416778556436419396243166636498882877650121903447076354573571674634237986834057467254784751527024163684561113037418568133402231689278376806664552315132794724477318876746163728547158273237723536238543720114495674871927438719404183201799993909262258450523660053016171925971738664332674278407881036783925204788551867385019,
  1041509058580755807250531614209796353307581222676976607747183298941589545078249866697433438298318031450093033363542797539491117477665965171304070443400113244198641851335547076507462135950665861906930214715676380925684990807061734571041318506435301125103352195663409372547536764153027098915895835757726269531882341505498989930279822734567461657972956050783903268995255813603189277980656785984678767271979027374704170,
  744705001421357041049169090004792150436700411550420189817751555364912735497380755529288529908318325408467382289809590154625785621757821184780150252912492052545072258535154207267035914027181978747757709133391981783926491594234286121190739169416746824306029701615017468028925318749364830862442371511609282851566427889076597364916708513920935278373594986583667741167328580958139754109940707319647468217545871929386765,
  875179134878484611314581593896744049936255672283054711844746501561018786145794799010820278994287847441836091426132643748009224013821146033455951470800957209760969241926452764321346583390888917292865344166724833236682528769681654227156797978004826733535603578284808903088140503847294602525866588938206110746941609524947859704422668395398267969050451472992489890018296032910714188046188571196771965849945725659433364,
  959526946331707470821829017957723889444730265675853131616699135801179767089135034604127055292700055977683719709553570106028801649107941350816783820646593040808924809280926454550107406701470594113695029914521124232099271042924131959711919801595942859281465632069571475220277443287307761834458817949013459218443404565729502520594716213174351047124543492806815613352682800214230585309729216843517120648122810694190309,
  880580081845074622984260073642426078085903441843998043101152653079673100195508298825587178863918251551664072562928657435454224852880171769587031559454324280336904098947659364827404932366435949286857190579917045183278779759842238635388388590131570062473584552444478203446020417036710259296261644030580813495780578012725308007151926185149909410834324735149441678309759194420313680585885232750984975565277226216801732,
  1171813021624758642828059869703156764942049342067847644229207403439655801385975756932032303559746391786829382055887737062628328960722020207435842592798616777034449911555502677125173683834891987603338171619388496455549457629073265671130831357791009680626127533512835019921323500218055819975590957024514387259070134131510989553714050972244031377139374733560866053894813334439490116578168551691893510077256406476000412,
  700931340689808233815811879870966003412291426375690284134115240308288809565006651645980248456303318670362908277366475109503108128306747919975953376358710872933952031493475566322125164803817936119162847969760121960504795405420817412609901918616070848529672947013251280033706130711738875381529095848673928761279151302404933302431901776817364875445120410013640418654538282862900752187713693233721995037685724440120453,
  690709809085634301524760145472136077221715587614660876461447409082554410583685375512383496387986616803341921081337520513564397253969794939834357404588956646191743235211484162493443466716401194812280123893202904258285542759780680755384354908537303553550513917230744001289367787258082169443945825187504831591283950985781651304091434951317505955695333818061545970999161826516737687832452570613858260594305399486107479,
  777471658770054397131705690014301102097451116813244995012588316532385016962178075210785480730760323176170197917886808837726975526097051755823398026667709488261352650331295080348704995119851149520691120817837573173902764228301990219598964310442945152040211240188480421588266432611285003981278503799319963376231206661936950564717592557404356298221228575737639329108296195443674268870796494174126843359366726511949029,
  826030213489241744883222359434061703436102210316986611708474453990498130368134608442238644059328504934499569864089006260619219880436980709896295394905643430044436152389049215949206783774090012520826149878864912497389588797099931673665439455391566219912287906000239659591991834709195282807190730567690417052449045739090702693973909060597037876884871213594216665017180487149064432097924028071639343238746102214358494,
  856563244918708732108967573598052831133243574070147272131976745853779311977419299723990472293033729070137495167471352091306111986667955767442950364297084385147201524167938908691613242424463526284437888201618151724589842354218485659321325884533345445011462369688382946901644019643689299729698957973322520593731297348707373518565086209402343815574430840190386202001776397945784540041754794346471716501514164418821758,
  1100652555070258177758129869785976921776428203041178768565566617936745799448267247030377149482993413094733489283681925033696481691019140971012665509247422862433109341504841479460589490521723141626341583354763159644492516443071579561707234727187201606552221439834493036859786134304948555685716076979586160687764993133516495974618767590442934915957546259068092105757776564452993141269469597307236906537567494098060983,
  694108501306694955273053866093751213132685436317701366630080200539139292354277435390114549813625896781634015587885549641938582195268098295394831324403846509615179622294688610638142122339834644228888953215539132999746560337771293410770813503875651222054186485236917071538566681082983175419088951151347998641338149119611516040063634356501375054272549006477435081138236488942815334168714555208091265466937311225386658,
  1099755903907756598190030003865149605388683965028983541559116579548548022006228523482078309146392877543316641617271399322702479726228924431778462813249832296976299448837167052557765036132851404736414016631265347337457011856296801801919357707706274018341809511621130241989523369703538098599758029225013412632715769277785707129435007696402185119142181718195073560356350594890452664239557164952980632297073872753706428,
  582658634130506448469624899176390282884047966702857160706503854624342453214893079065786401634823984046374577373070934161854725222603623937114068565809155069899611814248825381842643908180650870237297580873549149971059660287839457929907042800564243598501787336304248716496683553309900951431766640909576528861219207542078145341035949976886912393393000150714550896967376766220289144565206556668136630834478976390359634,
  662063908087418881207261788140879939160518895119950714267476281158515084680915925156795009705494567365953500198981459328253991155051534737581190698498532166478781617638024714181955404317438409197047101975444630916143994072882884993369926197782623549071273919838340487297063830963070207195829057837231432720662884949197713554552726993910472007615757888348267292581029958605268869210089243178915094505685831043485249,
  553605745343929455244258763287674840701677746237238017077291228614368659658786698786455539513780828116788691353430031440765099841254615573990657560757278645077065460931067195188145212004290452911138913572111229033517910440476361511994682312286979133495647982147479620217949165701808322389360198707442678808452248341308836642340020524800825561891472421681087145314283286606700001183985129293357726318501010638786215,
  592968831910999358407946930640604026021715151151340491420976872742450310695277438187886959767446415582103119947040108556359781152726121594145401667694325099464614433541677122194400970522569390402379564362049285414378353547526629786772749770047614008369822028107961344272666204634815690220904414322982991876785536080103277819277504483601968441173659070403235553695533533081404681834228429271402369017394467384258842,
  899209052058818649412868870312157936073350078440036784082003258046894733486298140124859349878436477260101094438604466652616847518926473597176530480092245969248794004214131264920512308199513693981709752730807129773523826998301990246932877212680916606399618550226669797799791950069147565078042768022401018393463395336460999359301916891129828089803313752927063566112145733432572707014421091256867365382479266183045508,
  1006456563589333884826770811816251266904728547941619468449896128009967939431096449437201894767782998294326567543057422095464331928466464460185271982945197675592675927696434764001665161824382858462460065058385703835228357738356193114189400496297828991148312620790318082138386365224790452083282974599776827619257190777722684280595067305867504572460485691444028363383644868164751480213610280241663383033868911872626621,
  716567999930393339080773078575284056989846178064782195565116111581346269393341187289898279419190690876361829717638080860563445243634148986470453541458702131606223563059448354102428508670846389169599317423158585456580936241684338951153762210649777437019908408702010824498757665766663986098125301626002375720581564646701758721877560895491152351345410563458434229719739595966880075658912060017113391819652950738642780,
  1156172081229649528497754009124371678260208650419046320577882873389805025031996545395647274677790094652647799389596844704444310937955774951623644270887222854357324631593681546424920583962978778319181837913151905558926705561330820384567583314227157296972159527466650562099693200691565680540731781448268728034832453633799210239420615582897270314121269807511696516579740195097580088969003698138878598622577805704689189,
  877236378458999584489391788532611424160142129916963357559547399050511454594323672273333912977821014338645401607718152711836775774419823977615713165271286615035241766062552038761169873891946587704502171136505392013902860224704301239398741000468172006653680350621452290040413067476759752048575713332974968714390159389686665123120164066292641603465978642429253651298450920464792987442001172819279429416694431863969773,
  803356905132990523833978323277748783790276367213475106631551237513564470367432458142020310757265556197692830591073365483648432461147455609369826372815504755552257462840204310943885871716009794881313732536510484488236170476283168952927378317316147109434670846802184258766112846655823491875654068996176242226606980755975033642028316674871028734769880653689735567171254850885537060268409111766271578610618104828320396,
  1031758202384904743375320193734549233930883259284628377057995246984293635989832082668774397414140075519783894218550917003971437429204482264024260290656015506145844496877791815210388804700074412369938901433334159629482594951734192370627474257996705164546931148436439583735209907059639595647642520561478074925206864265853583629475999634892544363873665244075920782547040539012236487167056791400874770221631005629913647,
  560887481881537636750478800237651067919753510323855282018843758541847233668796049283450359528549015195739311185804919060412328147561513621661560635522017049065468454362445838973299774715788979548975818306731481557587987347111035212286459164617437704033772027337017973136744367581175720011478406244053703050201281817327814857611859967164027328973037490093898741367425898590438749944138624436718319677263579794041541,
  627268490875642316197784612265287479072494123520197629394144917277846201509652207195502244295589218889983242832090930276479753111691963134213509384827455465530344196447607416805408661448505457557114812028654588928622551325929744003340673349606773169198411489844431086490802128614843632671813179616659782561325658686424264407441840976541946070658454818050909089231724265207303457533459109829086246999069674480038185,
  1097546215260549861649127046574610052101886953372866235485203231721368741347623723454958922487892681872543201775748912183780010398146658389159130537260042008986163890136049657861745337586565497473211977286247033706889024939149535785957297495898722735960796225890903669344298172546605867381273438870228084479469254782126866371952269605253583878538330411048769529514724448525410419249598168014237057353844122974682880,
  1045597294348294860960680750644845160435026211742177942780623302765272477922148361297309642879877560700305663158193009208366370842497945141780740739912819025260734861234565693019228748584958164353456701845308733852189537198891772854116894769765939740082296909257671143907287933355699839472743932606405648225601362704116518092069498604075331584314889033594221130332403753160737405469166312908273923146506210068390843,
  686014798595952427314444920913312811215654937209283054967410594818903536640214890360837603840011780248821109510812290582257256140040294260984549920600489546237782778114766663876982361299112131002678424607493187624846263375016893133026084932798901399630804386992774806130698971744597202603151122977476863551494434897472736072453769290928956008369577413669042950534465406781245598594539453953120590986016711641716457,
  931530482805807005865229579646936492554646386806999435610051712118759965115459971111848817864411118210159862410796203255178785108845964617989343887722640600722093637856870416296256780532159519497247822109956171177252122206428529904206846494273024163583332400424706235348258209571440403228592346068067374336800174633471691790854020258546344246226994941441917739457067884819646506409365262322978162425375361493024876,
  483248304482323800536122778816427457857312990315552877711759495452795794521884049960202901012562878852023695554679437444309032169135563152455513435873528380795033856498475963352097621249606105606081324738174318020229080925839539326710435041452410327153038005141408823933270815265987625026725637819164014104745092099067581559143653867517695301380293260710530734750680463688521080219718192575797295912359344728753020,
  478443098807339081008314319396560172350004453354539740760396587781646126903716323486945913516587685355479274524575524293743009731862721039698342297193229176493987001196589080894082513919930822902641866834636267458278634410063076001806610564664647245283579290992615694997565413193086251584464738652469274104122632734469726453715852929632022105348647953448424693016137403889243614798874003780492254246577830175939122,
  469649315388549993133497831076673723740388983035498670968836159766274138659198935516336148349102031804661647831362896940011918458829157274972563123262781543354031456010448603174119397535479529939628178485916038690077095254280655846026884155995892833788011881060737100624827104732084645282507276299253466797986737377515487238061437726206459759460608078381002395773252908928786162373351702146910214672304709984351993,
  997428107378488890234726603355999315126409433382090310655787570383125816629445595389294783132385197869560798564837882635937256648672173751797308116835698828878858026194899525241159081875905156236852957880845314766201467454548135276635996364751366951334952808219138630335689261527274630188355407833604662278413132393473824945499929340157611319427996298978409731019671445475529073075288125094616202506575918490183448,
  1100002779087069824470759829853817902465158819903117932234528134008558224917864048076088045983599319928472640614039402055617581655588491276879820481790779604620777170829383465383320779991535579297281002563710502365005259741889137080837425935060045905276318392918649322360359163753189580117408052849068369619375738369523523539228435442139354031613546433977858381632540743592021790344493273496369391902112679147189198,
  1096528661358068612196619985965606603225058042352405793838143276679116873250204110525206471459248226877574725291806744153413375750067414789127586852972094107366658917819919876312150031876978800058692686476182182253009098527470469499565624505327749286160591190321838139462769402692968441548431597126277923908497996065803923026432541425329442467330171994453267053812540617189283002046877543902649173155838099264480048,
  822395590707997437291943571195457396976563186298579790221968343029773026527617661317680186498602617992666886650642441321104670625958778270097494026472629001480941044990791914687466299737498181995623614814856525737075162368299535611101056353628518460394464403298967609381989113188888953713080428509228284913976098581945304457262797327350937330355957053468152055163455997912563309443305256682817734767734431421096807,
  436228312038937747236153783977195674074610516679649371007655044498364112259644030783854969024283196135977685454558507410137005919453106184457779928200989843269118468921471489273922153926219052482813424781528385007508603409357952858433960808387004046428795025399175312934685533531296215573270872452737131287770952043583501369760959990663190069276357877115862466069106918706336316116795047102267461471413825954973322,
  1032796675135565639855550125718945549314143101580362339228597736627120669876185155549383445888713423312518543222843245834699266758203892695690141274218323622175744964837125767191202067624222495536226449119058533987477329294542836156431631947534530769635646907691354254826057237393798221710971219690185554224596011130246566868871991102629843855109749158903041922693629437873744595173743845867424654855823965593443463,
  387933931968634470358462850445226029861495740969969881642886242259232582475972707852962576581297385205250789978855499167145369808734437952465072771211204200736369877691368981742868488412927120748356333912560258109080952880525570411638882997837752990187978069004196569288161937494236899015083990061906693604466428213224086411471507078067610497557965678000336180291072658583690794187109012840569557882185339378550336,
  1043219346739595474178511835153258357822596756427566606346187312716916434868355773121936072368238980178988134642727421525127563049231311416790969487610848884101896388627106770074537735984149247637564365457021494446198592662749246056489999088485031133688929081722813098118769520802043471743587163542644374213640758903928480476179699711234086678805368651316810974117752612627993530769872083267927354501877420445902208,
  574311152476998465316471919911298128087914533625004266393712720603506607509151620920655656243958105315181422023779554894692889671539960415375788900180929537077199213709185540172450034955279973623326821750936370776116021838448211160441758359463912990474267642058146138088849619851278259791685500551769091348361237322329460504586641919206602160240532826986876588019346639375251822790558531285570296253204289451621850,
  1071008003503108149154382835665707756169480128057576694489853649585768043822783151977640363459845926016047526457799489762254749086059378082136511198825217296089668831165091853367917002773893530684055760568666635907736439285047652085828216933659098940824650492869122430732421777799098074185381852629419644993736254284907510133434532421446779966982900503237729052353926619283789584486473853794593911997695827001800036,
  566207682092375944225283091920420773714850943878809942229756501732558175215845151286287882550970512400642101261267441012742769988075561018734538602295890068582222877029449372032864829627577041771125625587701701534241551295783146926477749873788220034338666420806268033147345812949386486266070722081065144509732616698741126836898666410185898414876114567184022518276465875702070495681747879493989130177129809898665678,
  601024798988431485045814356960849786269763440793842304057882777890413293820797374263020742134170084176077845651949988108462329117303397227389625908236665604122586164489898878324548170180243026410466526955008299430273429565849189259855736047214988691281228817273555807119002611052425558889965625992441753782051265289632529906214469543370568050553854580739001913832811478049609155222956096328392758475052017858248129,
  601623582061172813080590959115149393745993496926936747687271582319834397826290558496750510592732702787759935182324738464591313756805072597240438465486028631779192670102927027680627100495655150884182586731985710342008860434353750829729482291463667508553207012473845161216238981713831253211757813785546771973767560801557639538690019238419830598168391962980583315561453273786463005797335274450435157046494699742593598,
  772640992403515017977376650898516280257445827789139999999789743828077035518740275292843432558178639041577761609826851653708117151995270773849399594330360115354523953203857823366089962242806368198585298465208822560876586695421188275470988787969726930258495981555349964148976397924412037964922361181952332725955379045720881058754796115831308435596079479574433152866904967405155025761636927232961301154290328960603962,
  593662376464948734390670699667792387378137921310696202327334986036658904326195469242282833584152768362785120280547097818385734583348845407840994870639469130139855319353304002453098688220135881788276564317296547403178797541752488170723151501407647866755112983342943835177367271120156060245887470033352734217819596100115714966472193181252350962366818650017176018388798805717046355500265129356216904453619956363107071,
  463621698484408471912786027330812246104061302130370581439502400186162808934549904034599757405148056617909487383244885165513422750276735816960160166149956749219208860006231727540303467487279977816401638061388660638049826641670837946846461989636777069533271593423259995504763087209943050035942738923153352943743345000157959969208050992269531930218177449857995624603909498562147031090883852824849252755100340050670642,
  433942594210380372749038897184886831813969624989707546725791210308420235412317075903196476495232370191381438152780271974129297851348815950949631629292294372753684249451437812149800811730669323413903321248957622925255464981246673419907097376685738967716059823681704171233250307490654052434432399287639966929340670474132186341459438695268960889491161783777120656466360930224879819837671020863710084433253776580381327,
  629157199840346397025998544967003544784332811533978669886347445006985780273011821408600486567147240827225334994684552280547031079799724679179998083589890951866010288238458404368749934517232778565238415375736869777010011367335125754885699870598098083245060918174319899057309998003899499386356101365205215530152673390309659661362670938785157736106143475442059300948454691422222552474036463317554216067650659770466698,
  729283633635944794171217501634151279917495203538656448335702567079150343413439685341866588606227743937189293696675215507254386705225270572157172703172295974812398002878441984149567947422566485125980135766444375734611964462569745554268250487545878245030860011995288676463451743837537557197590422453528787958053167032565325665884897881926109366091336453812297469460057624514787742076024136485423736021170889215704097,
  1068524868560948365974921769486270377155245554214707720243326954049933058528737427559122210424964380207557268995153605546743747043089934603853444658275353986679361954253122054129553052934007771254150025291772631569856079859660474970335230386080220178543532865882577887576894803952262180544492586479527948218556683571942629358600858191378866593413042222753667653127619616659779644508957590108306581270186408957328074,
  882492842962496477682694915772369206168025872052905274876007339196127548407517388647020388733019101691641300366523882191679250399534977289887701187402064323018879757297933727766488132679168317990249079593061068463583211561367043845295105046724431201976072427904469526453006970403708097800729961849266571297604723956719831177497855715702369637687861774020532629335246893258049070293040225200188697092695645118185451,
  613615658864379381700084889715106693070069049099679793901952491351312147112694836323737928713553330002451416872370064350263553129774750818288161057039098147493415631596434020704966775705902228422438621950178371352082134668210234145403735412268431743495955913969681076538397612948693796832393771237252101643821829654002276331066991005145028799790169181434398517050139000344206197672113573319311963875465940208796799,
  460386775672540112862903988702463506753481795182483777420353993280625301288180510057426694368466630248548103002560860713969960314841447718139290090477346742991222239697658398921269429436399960841071966400437850365818777041815805937113407688938295788269670367491559346683514619125444891644683610311859138970699666068110568688816306904150501987480476543988830071660240374315069211921754227948107204978326239403416997,
  891276187735288282059255226286830769031407188070062768310826253364288282638848150248857096625806591175200949379758694170363301274592476809034736800765910801555984638420405263154499368320756504581527821791131011377760185465622638996315747962401164321478132370831008661373195695430642731460376883756044799676316369470011597882813811783044689888533481734773658611476832030855539948533221506931955406655962817925760119,
  463996117502189300914417815380842610144456408311257696038599401369299140607978592191066066369793504358417659979672436749049354708458494485701202536148467602376019600318225551179572141595521263479015357517872975207934843924825594291388140299357825663050085877287064709327880783434753273729805840872584763142074591946548764015809991746470615658637499105180184954515921916206300097030371775404867819928228137599234455,
  58817875032036007404001701212314520024665490702274958690017358900003829532040413594308044702221369851125314165391887444033727999660615026944440951553359137860599551795280300708398185507340407568032198172691979002408614236577618354785722494308890668978194162609891979226625309180245156502775923133648199546403115902366378867890443543948385568464873008169366557100]

private def model : ClippedChartReplay 64 1022 31 4 where
  core := ⟨⟨(7226999213/6407700000:ℚ),(25723389271/10679500000:ℚ),(877/1250:ℚ),(501040854989/2000000000000:ℚ),(109194111721/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP19883D6400N64 (by decide) (19883/13483:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(174563/10000000:ℚ),(174563/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4862600772213/5000000000000:ℚ),(398049/3125000:ℚ),(1729841/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(174563/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2431300390613/2500000000000:ℚ),(448697/6250000:ℚ),(398049/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4109477795223/5000000000000:ℚ),(42862487/100000000:ℚ),(421617/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(174563/10000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2431300390613/2500000000000:ℚ),(398049/3125000:ℚ),(448697/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4371587020223/5000000000000:ℚ),(16189059/50000000:ℚ),(421617/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(71705186869/100000000000:ℚ),(6668357/12500000:ℚ),(2899833/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109477795223/5000000000000:ℚ),(421617/6250000:ℚ),(42862487/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8218955595449/10000000000000:ℚ),(23737451/100000000:ℚ),(42862487/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138636745449/10000000000000:ℚ),(15242853/50000000:ℚ),(4072903/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819959795449/10000000000000:ℚ),(25486177/50000000:ℚ),(36372597/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218955589609/10000000000000:ℚ),(42862487/100000000:ℚ),(1620737/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4727731784713/5000000000000:ℚ),(789279/6250000:ℚ),(789279/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3987934020223/5000000000000:ℚ),(42599103/100000000:ℚ),(11871007/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6626470545449/10000000000000:ℚ),(4072903/10000000:ℚ),(4072903/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(25052043/100000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(25052043/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(25052043/100000000:ℚ),(25052043/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1792629670543/2500000000000:ℚ),(6668357/12500000:ℚ),(43283/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3485809894791/5000000000000:ℚ),(6631971/12500000:ℚ),(2553569/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3825401470223/5000000000000:ℚ),(15242853/50000000:ℚ),(15242853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6301792945449/10000000000000:ℚ),(13367967/50000000:ℚ),(25486177/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301792945449/10000000000000:ℚ),(25486177/50000000:ℚ),(13367967/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(261426276289/500000000000:ℚ),(2300463/5000000:ℚ),(2300463/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743174039609/10000000000000:ℚ),(16189059/50000000:ℚ),(1620737/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249350670223/5000000000000:ℚ),(32142437/100000000:ℚ),(11871007/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7138636745449/10000000000000:ℚ),(4072903/10000000:ℚ),(15242853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819959795449/10000000000000:ℚ),(36372597/100000000:ℚ),(25486177/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263006121336408445616880298909493255055393292815915037715602941187741273634154994344808520221018227480815634720870361898760284304524938180958196182917795368842298550617834657194425806510820871784369937727482463033077744010734180646732515123360000 (-802718922815033918049/213590000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257491204555652273908413321604175712382421072696148967535029934621205454787297513193397223964199289185575542685691608825114264458794529757936404005239233954692481893459051699841140183047650588465389329945279809359187312885423997430358620951769344 (-40068111297294030133977141/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263178499928271427582869298058021951852882963570070093517433997579684399926273843647125149132258326033721164259137998740632735977744624701796843025255639141603085613082738196863377361039758599401426868881349785067317975262545710147199871164051712 (-40138067066394281801522859/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3262988748033179032138379647677791786984314401212751064865202256374396249696366840689962384925309190187527948101509861985277537811831153594115786233594627122595411575666464285846027457058816790091447131928754646023225046821739876199880093750988928 (-10033933139830467598732413/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257575648707181086948810201500180570712874945105307875076950529241180046345888809367823884783188180926685960288244320963238371333930786478771961734925220990344931083225324760850602894069456531327897631750913385392962455852950931125610995744993537 (-10017287842025607909933033/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263147816643107628871623169558018470020416602582201323532255303652476431947924284089655062782053684293459836202036054840673052174873310349045735800457332220476394975648752161912055068630039866949047664932192212737214463967490855124001423095160960 (-40137689072711339118440727/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3252275098171669455324892346805212231481063516030054630780378928078111916107892739502357747565075278647923866331230515907641288942854414760951332433436820573545455546868446407996847037083742504150275918314969189317675187292122846514449990575681794 (-40003951675477571606972859/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268423622593810030368145545856069626821587051391182506536131503962674123634234733224421544940681355650404938609713564390239108355813133667889670186719468666146223007328312056338919946816480049351990185665600663499693063556713214781538365038620930 (-40202583336968133101813127/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264091366732291236751695923898095113055533185894804585909105841641352680276938105906293269732721051982076373547383130846767464553975092092303733261884408788533531166895112053487809510630683733256966894421334701193412893769386965756526489876848770 (-40149294994885987475513127/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257225187245483781911778196535618896512636632928918737420145427751403782041613091060555694933546960118148562149563635130934451954786361357774808796453396346717953365126912919805021449024711734961213833516775606792035347978327121748498745776586882 (-10016209856171309054402433/2669875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259062329409468037957452457325210891118591809636336148446786800020254219384509819850423803474868766663022286687083197945501827506708685439185198778194797674183719345602443512510681005355923666878710347215569361789454583800863634240618063285154051 (-20043718436487694153912101/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253811294090506209747028446374523355823896955429144587126526885605213489513123266776379503232235998680225893465450704708856698871790435359436877749093495781487987657224752394253890090068937644140863995816036451236224457417652215201573920144584963 (-20011423849774331214496833/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3241247608833980442317163738602033715422995481737071515523436183633163443612445789748964621392997632157718425563161861399055901913949059011622951043356628587547054471992448009465931476853612867305654477472101091260807826861124703146224842752094467 (-9967077634006727658560067/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254879061995434479139910553430892217375366413166573588739368207750000414369008996950535198571922530569953188562507725469035215849363449353359192089861600736451432573394617840957378156432218076113057986256931029402725092627504748079788493312127106 (-40035980649668648438707677/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268631685481660387528096215721567001526321230825671107495581951973203887474679969705674701023889353391712064202558893214875696054194167094121772244034030814521150268757777405409743032698945485392927000103933137507822153718726879752418358679531780 (-2512821379829269553459427/667468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3270380242032026713935110783404170558107964283178622475975029069170111318171091819725970417428010125439023470047852403639554499406613065322140203269377379412671390858321516376430812671058303910081762939443356897645521633527777027697982221390409988 (-2514165671864037954603177/667468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231359724837960693797189479091668134296564056621632396269541895198616003383401134996056005906189161993369021535628376892379515898637790259007364819992926354814672472121152282579776125644458361151130883128074811294411680897676976975478968852693121 (-39746687917914645774183087/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3242350826612514180827397690060860489029646015897286516884077245583552959779972465950930182283572139876828319806353480958214805492446517628772543880047238351947900366974383285391525317345177003015012594705812224688747844221399691019908578398683399 (-19940940215160244865844811/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2621153418706082634892421876986968931207137912800834074755110387874251727369888394350124941644665598077724614659096782753655142052912201635173259947595946863456034641355803181122663259399263800560090753903652724050337215866859692364264101869277447 (-10053824886384901339462891/2669875000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3199612865325186219180246065204343611144766880678758415818054533619146789941618157178222073872688250510716181365446624118169838152478123998934553533941777561239364117665007623937382733953216280588203275020479279395391841328337001557586721716748418 (-39356190568734670880627973/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3194594559338090925651851792252694680212313354232187814800688980230022395276206044267594786918340394470915039613650588625379873535885580492848166996773226878539818772757235922249754342426938275708767422995104468044223386666850785501460962532085889 (-39294464497589666505872859/10679500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215113524423151116274970747019108136868981282594185601283137566119483775407816367958803694152225455751926797830324781549475743560825368973812205760745865413273297891643563130366595042293399641429886301079177095441186305234965210396591834804465793 (-39546852662371743142377141/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283470295027229626847443468094687508019590391150338413222471958755681487738175660116958001824497332367213698746707631658763789220596249089716882241149526157080730290150445405136417607599462787847380012953970326083408811495371270075632605194444929 (-10033121298106202380237013/2669875000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3259292454048196256164430444816400483530568868414564419575754823837947614785715822357369471548094487095884361162266170085455123045289006992701564843756063278530193624496547519049562541896276275907186388552162464322589750637927820613012039358443780 (-40090267518705844200818691/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3208676858834774419651109283898765513680371427709742915359898061744929083504055966727118425209986426422928377353513587657190829476401254123668466259677141294646505769650139074264287388429880056128807867981367366673726309932324089140360265394516228 (-39467680686976851118577973/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263326759061677459646060088869544931397522448141894317137815329729148660407160228524305133793429469147565487303998597935492907847274563773866302710473528642699145613108047919885354534417717055777823859044081650883470441246527514279644751120609540 (-20069945448085108960727557/5339750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3200730122399732833431993474371704674039273490667397979136733281483214904903743022476297551818060428384964374815127313035638689146333088382595538241131781698704168803853456229466234725830439611802661254545142674117962721029070517077005149068726401 (-9842483296238454704457897/2669875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2673360950271491668418338050642138877820936143268312851431056320837304736742680941355788288909093990853366454952368163719348101081092098846671388710854620413938149517108439314459390007045366015737141760490265513144511630618658668527910425847783681 (-39919427132697979112966847/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429718865800190739228413138414624166663656504293788300717640992478868220553477242567190868225268924703505895874779246812982061902589945448009451089190265639585371344762254880337694945396966418569311123913832302898803476281124765180728820468269327 (-4999966453711640508648871/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252807757918358071516215903315066262375394375856684376486178629257255277847908408947217442930457098654253407639908745726781428103392083178237486343759692457147746961610088123623692000518994081954942906593749252168591178713281998509199978154958977 (-160042014662500817219/42718000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3196666384353795035269269808350915428644042424366206034606560087708042278952230477675153649331139828022130532354910985411282020205879447514726572662328705289758588566062575721448981301169414267232788766972803754356679722273386225133506896555556993 (-7914093335128340887586451/2135900000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3192137109503329566652431279524489440000022263519131544475722940770423942404429721947506861689056288241877049947571617261274447926023350048660317225160969815092430451360907287623564571491152414664232437655965150400985676058776355371947961375551617 (-785284730369785603053/213590000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2197829130719909671441395908400991890294600273478879169398969713444084032741969813639562763798870253598150957786489526713846544224484899508740552551293796135999686484841649318219637799902889532907782339355177006605655191494898421685220769698291841 (-40117253307510416179491489/10679500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3234274610881590004449904417075700019127985241019169787785192895157701775311507599811735109616726816768539912723864952614652279678655133590633296356969269238119635054839850110042988345616990211486331397736632759550986572510586644706255794636550404 (-1989127044236421312156603/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3156641497485776458127461387053825180081559429647463526036013783643599474197383255327943026246758754266523201757701318100365275443217070684864615450701960396509375294230656853150087651297638453619891329491234067587708079065759560306293484998672513 (-38827630147407651104792559/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3182949106553448622818889194964772697076219824025573114328089126909320020977741122856116702312698264318062545620161979672956676496204691990264954041487102981501685163720065597735120235826744810283038567644763685319840644972664185616456692942827649 (-7830244444608494818954761/2135900000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3204169619688255868203434527089922061912275124953934338727197309384574865234746638115995541957250746355248272976575949306513304064288019290998779779235167790306955722987851717501819159746430180924589053213078958148391559623888952358215664337383684 (-19706119776597659611882083/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2918332470120347839878515148278800223596141019982021059396242245728609107518177769916604204327756001937739175503970582979006521341814969156647508021039685476444167356157659043999055196650345431035644353321385662429211558977789940553204500431597828 (-39397791874509160999022859/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3110667986382619385170428402299248976799138123793774496903171139046835282355070194540495563405963095002009689354856993160460057475275765633350439122011372139161275461725360208093855118469863819101018594959173010702406330702561649232150664163692673 (-3911738017256153521900401/1067950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956009877297884482082072790922781954553693233902901555634944031770314420591750293106209190987279697209296888348681915742693853620214478500398797203785447195624034464103393579884314538153869969581646647529609614190495268523394773744100683786403969 (-10017422854446413702391451/2669875000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3267779820590928983641986467820174958975206960953428346091218219367027700997653325023115448527002276074262404484813162628848330018707384868432432304556111008903196960897024930208126273182970142787962654551450481962078427630688299233170596524159237 (-2512166596849054683378177/667468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3187317176945612800555553223814422340039807032785624012227898649248583335126044275943159005779502127281282871946185730859907661264450988181335205642804579351623769638729885897395103447454276201493083593863108127938670848317966677261404506346713349 (-19602475236024877996702557/5339750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268806434344278205300792662755347718392144106116392026777195246487495510214638452115666480244113669955337199747536306528479881758630421518529171695220156705437702309806144878432370460260359925250936522766650646637836793339814759067895987799290120 (-40207291433733422104833087/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2933799190066726433438875204636400184368808057865546181862337063758155289091502812336839304376729860525256591234289665988469193354120896818800408182236384352391942679890922281486700213464042608799323168389942652066944897662449655440185377899901057 (-19972161686826136048891557/5339750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1551005840080773144335620596952608022644666142139110442991916215844538834446506723755248394260281768388700944071036122631901039590459511750462586546371903970516592558978798458137881134447827239574530986105164662572096031016572252070201254206206229 (-20042920036552351129066189/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1369481258968710665851988796642293687828267007286847858862130087375421410104390730696176926811099166585722905474777723053423478595969069827704092507191374117584698771554249961391906155805759395142974307297066450378937269280545058967780549792760086 (-2500212810065506630596327/667468750000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2798053549480423609332087440972739216228314365088881618429175286965185079811966231798199388674386592133350224543290048143133382289834571043877922837319731736612413356100166192024238011909233918023183340553144578528757318349772015523120305654427909 (-10057586779142446568065057/2669875000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3224373416903636481530389921720152758312682187279674071753565164893982104548441680338982915942457319826828347165166226525530210733425476290222642214169089691575810886447132019617986470390277101373889639280632725575421983458394301170907696493195532 (-39660752728348189684172859/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250665580141001701705171199877605811029188234001099055027490121902690963540535806595963787266385533716563091432787807760901579986684234343750232455027752273470732620388752676746501123668165799002663583513182631592442734222045807647953398724120705 (-2499009706143164573389809/667468750000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2837767800644822417251657804729179173235176987772992794522154319234009017211107722934945778253459281597026516904258203936142212860390107061777688472028816932379061321895524104599084552035166373074839012734270829517571238520455230742942784740213015 (-997169965996568324721149/266987500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2424890051238874073653002115434798542531410492935461563267000400741549957058529199450454081680965937421217142443662819546107305908708095250890116630580596900073626097153076672342668364921060205297253205875037678746261313954144862801231681810747521 (-19813879340175435785640259/5339750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1523287008271017588611040266888300333009601363607562626315950530579773621077495931414210703496764742466787761461637124330745430934804157201120877368398886472985124352104742973305148484845547247704155432041070480316653220008266767863504677351633177 (-4018689913304463260769559/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1284405834010929999855818151787004694314765546104716457556579262062448646272256979143105783167617580340481222813681251441170165156914077940975615929265212232196221329015462510635602816078320708741117972965566329972683698805466071698318089069052186 (-40125563058566454226389997/10679500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3232600183897927168670403578671528961097037424087669997061804507230589591063767262624945384283195095280723711742698958617751494974367714899299095330391664044672996343505104735750143731107858962921813883024695403886049084397629512144299059696541969 (-3976194504077408728839317/1067950000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3152061170649810183507684938366554792365607550190905677869501150206324310233847936591353006242807936451079690103916165446352514334127740935348622158782245738948105548975737698892418304424433732799299648500808538885070623888967960872898086337921153 (-3021195705132943301217793/821500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135590940578214533861205160523799118987160943425929494170543668579078948578277132361270646509900104453089099657971678083764734825381829508236411224192574453416612684005169818927535716361623156908508161551597322341517252290195788575329514952499329 (-7974599583043558699190407/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477106881558785685187797285509740283976709775300163878589775305511901567806651320544572062501931620290156415672846309622203453226436221013472118076327422831956434206450456949236644931107391333553444692124588030017532079853756461161482250405818497 (-39841420322547932925250381/10679500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2546781433212712000926336141426681954278752626332758163183822607928606453408844217341452592382033468388054894810295306351314692427931911316974023838698562027174555608149204580091006605886153120108959375498821665294208688842508840561164507600089349 (-40052030367991051998641817/10679500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3094974996743356816545072524525118778782098246316344633723766633055426509128664355224224701857020779711401342069938084234995964343526697971225636844551252721771401874011782061984832519589430670722158309004660421520682696204403686648205898286280965 (-40045304532738954364411701/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230758144910844493133044324223407981411054925260253971036713164429309607233867005197534864870730822096740264781882971931111866535955570187807556908793404606963655660059834133940259144885574791358838437084582499852275513247980443717681175859540098 (-9934821664069301689092243/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895259771044601914904045169266106152426071654729920608420958469333564665589702826082847581716933445085347479400925168999948850846167944813250447974189839774166251708642859254307355660795815438369155622498475705355470802184037662136382034108985474 (-39897398526354508603841129/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2221221150476804878326085959163044650120548004408669694421546791921954439553953146832127396555969203090555839777853544827366222190408681160645535879305381639684126906480489428223109656593599426211621621081888919040179190009927883729665487861334288 (-20048797826012689242739561/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262933554585588151624108240941786253186148392944040536398112482977354514972042622458729489032537262964354628117846302266592974694932066341166362382635275706335880310870692466530782014117295322839947146574354649354987664065192013267190171929178373 (-40135053495213667329163577/10679500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252975734578818030480928212039385666757061654195264057572185191495868747584445867106558443641765440704253770270759066806770722036483196458127950062670008975728962383702304506926799300194495895728179066900314104008385831469684153480090868084293905 (-20006284778846848796708061/5339750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2951185412574107391599381898661941051425503032552587029518635379176825150372503350127660968128865008257154194540315321992199952163650447175394367940293214491672093863131553621633938853298990580046719662296246125298469610434700819839174331539452033 (-2006056420294811734993761/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052747019674868704865048256488211495107500994021969243291400364904219181848249478353475340059278443705139642903666742944455334063346285286592008811114343922053047982514673828623286918896210744224294940041203457749310323419203277655635878209261837 (-20115333054898999591448249/5339750000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3186688951007696627549816260286411745795428431619362903859473963281590984759465340959777201496487333332161563650410358726132635087978092815877343235716863516097257604810313499717696157186104585213127083111299508057598409375376703513567815621570833 (-1567888893429666846283989/427180000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3158035763675533291137748248644814790121936402485391516927062224012802910551836816537951358642311877638149464533426865960824910509299503870124290922568321219842322115276352215431111340650476873441158451755057593055717017200272985218948092454154369 (-19422390262847784580777557/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066180452714602743744710402986974613189455366703996574029674467034057295452126039852513361221885272665286069301617298766692247246290799649728445629738384235577633155041917438916247877946961818627074775939369734553730864681269613032501852466356353 (-39978748407072502427789217/10679500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3247287110812698749957593993102357053053701310205755510518260510884491011540035026688735251338574627338960741492175068922450694662668716386826260383687450211208136452065684680618207666074089687710367078909329433991200456358486029170173566069342339 (-9985649377195568326440147/2669875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3246711890380137203032674710943802328633534897371029515247299440243961344290701983423056535518355278521788657747380976188598034031960468206292778574227256961335810978581669619628833459375148129420866913177692385854542146237411995743188466326798467 (-19967761398081484172152557/5339750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231083731553075087421662526226595735138280708267399917268681459547636360707085950683366520765719908669604045834633675499685395603241874842512741595188865906896066259768293526361920656837161784397276854801615228400585056585645845357259768318488860 (-794865823182533189402661/213590000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2612913836621553058459393140308609994545710411737292566750678292643344601623207405196778400624359271963266212960691782170116907451625227507776285658575717951578080417064018223873682668424702923978016973341811682895516244564611146091735417703321878 (-39894795454800264536534727/10679500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2816538275271758713377004329880017489838626913636025238556261989993836324814642913090593371027067223638147912382666733774721665085426581150569303418911686646096317800458902002894962968676230183883940249184997746366547001865970872379679188493504643 (-9971436036841794517166589/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1833420709381799609752515777743677056313417021180168160759622431129287656606213887827849296917931464745589747235119588719262803172380314314904126743717968606854476240808654771608348517416712358851419567445762073254330360634351574464346525648257301 (-20105631534096680312185541/5339750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2023692240754712768564498359351339061253420932588024483393085735573069450522367007407386691315395131374140799613459296771228430724166354441001496137718279899878611241676454482765178976377463635040300675490339725309873018640047570541966890056093979 (-8027552981669784095434973/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1027933578128170021722117425496650115853542316334148304086379933462530130866188315325936634871713943436994661520495892034660384346491891466992484523609605699394785461112174857829010414069250994897490796146570569799143427476298313468006439799288085 (-10025227726578524290649827/2669875000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2768120337799529630459064226057770666526116556968087281621194297186401219209847035843522096343964773319439094505253547156829350115438344231490826783225174254379586123746272781734195953177853716500505762307168277192537052711891970856197932834844956 (-20113543599112479108296709/5339750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1908180090885561818933852915666095059586735926935464183090707918068329025717354678328978879495310394489717677017304030421634444567723306782317007027987257212598070227451646973605909344084172391311925959832383961338339897221026307712656559907115292 (-40217944133532921233507473/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2855680535823087458269847489243274585133055575341248321888148274213783335009911217223908348438746327627631619681171902411587863065259138042660917962791282527817154021204759193391420262018498460449248921884523644687116264543429048144314829983437084 (-4993999910127083175823239/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1953696660671546706609781973446964061932645019719452046751059668995806517026973643441974063230840055375878465194963870521969948873688715551925376879251134601926263506314785930012413172374105589376233337646713823349176316172839915792793353045442844 (-19997718512286799415709349/5339750000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1602386798325819488480988268176718630808667234396588197978144703391783609874391852950086025732844998081662127705284953150588042539076677923311798129640828021925957263617547925327065409767744434842809391938262934355259729684111971170113812839342358 (-40113684960652610866550353/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1005248810698993098497095205660877307768645354234691314174390945044500522902532805885668311499252057262467956804901577232087025722456326575730404395783796674285607250599897482882428553303166026541216355641788927770939715688822307193801738231206166 (-4999757070569885205108363/1334937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2052513717310511869271208963677927139772397473460314855094927248232517589897365605094952375457111555649624818595227136534688812398823426365408504861864219150237028984788974693446368246330416789709362159133726176167817724545129348478779306562363670 (-19958353895312703931147443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180832555608399400422339296537853862503149439444632342879810197448394451539487459111215962199554021146294959034769608834646982448193566276105178363446835256168209377388530269941673978913092594420525744441459341832152034305778970667818909756121366 (-19934274208953238837103133/5339750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1825243692026441249729488038874902606936960286835462810072582182289396518849521544239240825688132528025352439947621234140630409877967523113316504801076777070391137708508955970975019070086094115036653406155615459927226988792223983453647272780587286 (-501255350211226901065549/133493750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1053393854471170419725761697260832164036924365741891720177294939035365515110149736348491840325938901734354321783329629345635713948880920159517187620241775207970058978802330398885631088911913603566175853344775948399573867275558568556647911889682710 (-1999088579755136682849757/533975000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3081465391126890829059289863558889369893333793384647928559514951068117274764772635337783794861528077903117502725393630375337508420849147994662915682032195503396114179987114620683349802768788906592132196250161562374941416247666848217674729244291333 (-798390774379521122469169/213590000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2736223291680427002739673141535705338073118906590901215672580264567579228637676879100694289206065860484279235160559653613384803869633400056585192786187766276935774481892518106635438791497414013200384229085973279283650400148183169539207832775393411 (-39587904169334887588413681/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2650798212715822792693897556036970142272069990502665060320796675924511219198031675764011652530661695524281712741839400755565575664788847998743880520580868300176286956484938979687729600792997031155748362680249553891246055669431990727533742236483715 (-40224910418401446511027973/10679500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2321266372024125951637073544696026509227497960048786950955400796900589607433788144398803891834238182756289737985404824541647354468580199661717330274389129174438481261822034028843837021466101421380361439502932755082453956767472095986649641033625870 (-40088269701480903409887047/10679500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2581833700411272542716314122712744695614126126401488783035062917801093665375861059115407815494022312090173379657836042601238616911416424483479586810931313231115967543525928355720329569618953810183996095759289195171568136480456528523662205172011137 (-246555487678860760750959/66746875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948106572446832191682651855868799392365002937125684779980150172888411883998684046638694700165047820594920882036493179317067166183721284922362080597443535591492148166848358148068118911856719109553201392076756343881220052668523337783255448144437377 (-40090900017522812834575051/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1794890629858658231218835564057396284508061785296094717448267993075057604711785826113611973548547507298459780365877855598730394810506706136679653845410990643358249956281403078743467463918641821664324552185895195572979326192158456251278706873430286 (-19695151544563949547095411/5339750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2399694750328786216617455355120035642000510961024137088293186120339364070228145221093710654862351621644581499760405797571009150999461794584249542845936673283252192272353908887533847359685551702948066010643331871720691275399892146130597732425904257 (-39855064696153627391268691/10679500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1954616924804078466830221152985560653649889220205208022331020739258938398363070669343144114234899755594076361330867047984564950822068921609623906149133885383590579855888745700770767733283543211254749255680712032421592728180379356286976070643577110 (-400070680371480566587/106795000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1735642456460069158694417915421025497745682188983797007507266876038660772762469557898689459940868561295773095758332189483713102441020538503414644570899249093988752773488114859738509032610564994770498522678510778209111884041275094201902401402413334 (-19992414474758687194198837/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131977081782875248866216205216045161677797571575740254742040325546730257106229533429645729753145234652673080526990370700688787272117028048442822162266919167821926402959065150601631597518317068652899816469325118579798257928575306779217293836964118 (-3986419599819665134514957/1067950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1416199243464525702418041433363679435953409021530384236304937731800680741182779876236512858924980495312384943857581632984680348048013926083257685293179234112623050163031447594803502624013593291956539335260736855279242305551446117579248422410322051 (-39017620993399881767028743/10679500000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3237221039759119023358246913122055440844914203622596387275398329814060082664162085452950039889483167970153897113493854637910062774798875555615720148035320648343063880721895366212276650618004175028228459778565826113469818986280864911499235343827075 (-39818782993557452635667981/10679500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3252671350138729103629525349718078610203178110497652867488060302672861574565143638867477434722710869222065209137118082903327616148706161734047951031400863415799939977287849460523861546125599054795267747214382952615125374866539652304076003458068752 (-40008825526204877627749307/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266928398498030536618689450612280679755068491825603576119239509409815173950280618182266210979230410611510353945256140304645686892974810668207465876601198719834989749713390877078126505401511679614544941787135490622422619348843800736528911367524483 (-4018419258243626698776861/1067950000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3242720015817871851015215859930245409444072055626177851785547758029341172263471846503138123461756589953870417199718865967228799817388915537880606653451104295494517749642541192105288955905318904898384352783284423058087119190339099047541704298660104 (-19943210765398602053923179/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177579349321264624139556929539159043664525915846949566755523921955281208581711963284695873082865505767644981983372664686289922496665474053151810670166452683741975231703578335309074085962518727839415682469590194789844149044499625932402995713757448 (-40156132106703080621605761/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2551262521240127071323210616852748796013652269811659544656310973564863306769181127498369382107734970193095685295974944042412722290000865157948976988706151943044261413112052163285315071395989970855050928948927034995133597762064227083149577371750664 (-8029763594205901666630621/2135900000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1774846656614215523367296066933573072576055986595590227429644838326877210256205027558538362401941756013513168686374513569722504120660174586608580014404879807695917074916838873440489823292503887369605559620977943900205398733392402427192854607802498 (-40181761046183984874952307/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1907379408214988549622725128838432518260528414285572338989402773130818141805733559659023858817975101527364506252987842688756845972644235672995274566985685532011624382212537570880599240557342666598597819509403893056578735240705249050419999543849244 (-5018421779020082036475837/1334937500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1881068178623854662280300490176915309131282654190144482786798463240574399339970892766914008477897871541168332271548334917280469594739608149398631534529064003714539835119611706460646105921887175910508199563003002878838582210088717017402086662349065 (-1256554243314888838584453/333734375000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2347301999034345147355387262863191598443561939269247993304543433143540972086217017615150377329935546986087948287227543166629656801726623761372877995475289076702487922019522490238011419473283356411489123788353186082488341553079038598006095414718729 (-20095893963993187267147321/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622567570053861500182925088930779842511618927481766057724264918824615545902611317244752070692067930321880617217249694718099312370254682159637811965135697945404660409417654494997437205038466607473025790919561217781021785085520328560357153893884169 (-40210547691376478757975281/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1978622219560279039674447401257587385937335443222138762999055727026235192132551321691032611809156886933890394278000781923358394702622857613844510842365955953477414751844220137271088065030370832840076084224725545670926562559866627750759065057059081 (-20048328858800940815546033/5339750000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2594578177418497037834822346128467362952465016029511328136880992538506293429254315663475559938157125691293133431697596065035890230099530996380032385288014338511250839528000288794439165041671699356371335815385156955767679845492664729275788877115523 (-2477262325848985674515371/667468750000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2953300501542831209596419961065195477764781764878172425707404924630451764272967597420782445229242802423893398063252201104992288302621636691297060355064943951223071416139635048491968877996724162146458916512493361220075184035042836141116075697651843 (-6172109718159425109/1643000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2123607331832867373154414221994112881244115917282385021180146126581552531655733548878370945897200271509745339716190276727779955499498438329090937893810324426780966993770975832425440232285528230457204794305333533728361720335676348562658435573707024 (-39303754471482212744408463/10679500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3207656340063367684911841029433149071671327944592513397803069023001370294417996627334685392594253907282677136811123710446130155397850759243915548369953465964764244140770246827680689208531956483612437683348908766037017883091457860811587844102287489 (-3950903227958203829284403/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792517493940768830874402755587839607859190826217583329174748645884464397519568838736419815794504821749298880049689411069067959583095255353827155433540065408327474110669908709186087413068030265962049827026342722381541272211549285509839648712409365 (-40189751679683217539068691/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637564533592830857429336620910448089637459729219889132668860796337294662748339835371087430690287115893093390221693719190924752728254119592246346997224581981794605300090611334066290025282568068222869624787102355075131235670949329321328107418775822 (-19838309338338235683820411/5339750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2298541153710518893395802131076622318639206914969272866677627618204910838061190523561261564175014180569314227545826773563658747235644827350008028050565009414042023099417177726939621349913534690847771831967684107348779501246058057423092659255017603 (-39907173025094344021007491/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1463413422003100680254859206214854891974400792793359782153144936470181535085754218233455564538252647270350076526397053553772205718577495233734529526827414913366878481696947653929838680382373219017371400551741382450007769174213522089896761370755349 (-3085642990905763376661729/821500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366373417257429699462022646944438679043729213997919688426770189918722648808992173554091154626933089427415661778838533269077661375565381149515841212252491987218714118586539546179491761494091656130214978432816239974862513445715049512507136495546638 (-39944909318074318351007249/10679500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2393467267646309764773256714298171384956324771064271714332723564774517167881459803999540278291255139300860162275600560203557810475443555658558244323522019311179753369094092252662764139545242504980202200993741554598839787922246523640943779597037852 (-20112417499518707314395313/5339750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2111490924481971184084048012644602066897727498619438455519235259416646842705287216740367497622968919403532328806029308528046873670138469979722556367628733855055008639845164578014709316106308842315682824797871277585086192169213454138412316214894870 (-9995326127447273286097587/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1853230286290767742073282002701158562952274402360789600196034251825714020879605349277526282688808594717237067426181445356654693536248724680506278879235267876754041179524287986393153636460691045263888080444549102951721464876650178511017602185740566 (-999076747225200524217677/266987500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1733668932563388141014568018173668694807231334820769173525741277598440914602532012379800382543679990279826404277670985873395230624092907511138168311452947106532918024792061600867380982754040041594843952222216063549598207422225634603892512864309526 (-3087420160596148502082649/821500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1560834363120181838421258504453770578223868609121656675646745514405046354404972214134642275617294471570211318073768546434364414166036392256294228518137148036897769541565242776323655472278732979575737181004945950542542378815154907350064092417061136 (-5028340802508776736647947/1334937500000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3202109385557015140475778245178848688552693877895097136765359857393128578858727192344493314741289981737677382016959323617293377564910212969772747163636851890721242852683450144122563262116278852189620884561387065092357946381089126546344746918560023 (-40108926941814467437891707/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926609649276237813248350422363497930712345244363598233965124564433587556412776672645098159605240390104099303087742855725873283297939789703934865231701511474976900187507823293268021348457244277993492187381030838595597183321389738700923319940317313 (-39814241090033610434756961/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3262692620470337993853350092099933931271545652913155521788295206940198251433172961335274842571780969134026020150781322788635819303956684596744058262856054625635377963424231170639046110696972030967293171101946428801256826799316402691037802076573825 (-40132090289345871072622859/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2546638253230924347514553793537435894822380028651032166791814913779029234808102314227233641349878184600468852861402172625988394762696128380258747910776589151768340220127438346130994849768332197545140579157353483574330973325357453434852823722610967 (-20013800239363929391687443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1995936630677850100879376690510196850454645086733979788183226329535813163963610288867813925218410213204549667855516158971897405055396061262955764201765925765513716936962461839365504921296144626371289267172823056558735404010885822182053152095936641 (-39716143473228544933909289/10679500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1755491442376213154033347776749994374884393195016747943793512002423437325582980382952628950624768196881307331995044359014025357421506426247147787213693308889457260384569778779167221411354950667804620091093504218187248524402207090070238545548374297 (-40055609401931418633428139/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1409109841775805404848818631224378956576863361651135786570749960434207448029874100679798746265022770057066467846934634797083671106241551602642000824785903701432066485577932206841448779189063439959988039314171148134589845524675821030489632030183706 (-40050016084964909379212999/10679500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238558419450744830229955633084397429326450882167948221218342938484353810453332175978062010907523306280158513365714867306834936492420919203549653230559383165113399373255767993784710474173939133306805930359097636814281375652143460790187639430484249 (-19917616558392095740707607/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090200839993452398985534506276392961188606892666710325518699910770728817210155117428489320406795837219409238002481799665402154465562265192369468176631544856892633553280244402887286589726061394358203720783857920357252110552416318780241623475941657 (-40048004999730634185253931/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2676910209328843337376658687540110826280931270098795230331193857895548451181883479409407400545502227230957413449567597872941755749228072513007371721012270101257225240869014087461142858455566645020187110881424452798229813080955624944631883879424282 (-40072625906492666147773071/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1176038565794335527827872299418868047906982695615934891602658804212295337064436748280997418470602092988328334115768387560355597805360974514095538286356879129734099674484975540638429452347504164234951832109222195279728654626027551390033018728345882 (-10012736834357967088568907/2669875000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2530619546714774353950389080071018972112610521153317607478522873626291660169958736472439018412587334816312248236216980293565419080329932853263972159177572886186948902060697984163854661328012887893539912207437261799826278550822668032307797044121879 (-1541612804833591093365533/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1470205732392518320907612702694651108655223084170356462694145509647598048328530566422222435924985873798232532188270869172098253805239407776722511284207122384090736826065584147018071673793712323768868272586750734908146137813205971995141977691345175 (-40124260429575060227173723/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2530073420704562372738752420930947339570860284626083288566665944758340531091331818394461521714048580866424113453032313311576243074377891760426697049564399973284951199710499333403157645928559801891358745114333882392373329918726144713823369946042647 (-19962686048565298900989171/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1613715963222733289515154705599544218646396328561285744738967396163310271735046244863934843808404769820744009645862792058943799904622150857898540087911471127071549755615193135839067559025465783977539716311703098179968051157485223336988011019051287 (-10014627584923657568623271/2669875000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1512220891334094449316548270906926091501332510545522565794381830311181940336618820721101937056539167211126042010990013684472947455917371848758319121410282184529987944074210532602717607004749818775843663922008985102020815607201428403025450640351513 (-10018635088391763869503971/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152776780694331886525231161818876765843019522777224920111331466581026590818786667261223265652136876665082331994972881200312678165353592445816053031778204454855761954209360066495807371398634533050498619936508964597319172681803800321667425658679577 (-9981353049738957931308963/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1253684337998799239587358938461020979587598859806862126216076050466111064072987462541209720991351596800231759207924489088164668099101093569909456388915841826081863506945305525310929676693063488110383064557520297522925520427143009097560914989396249 (-40027424652612049139835583/10679500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2275800802129779801199020068871334588538325193350927565389343461362533005664430114225506972031556722438114449707675486912541635804587451295961244305433993076481396903245298562978106829431957088850552977847721463806153953476952601988633937883386135 (-20073277056314175244786133/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1484138548550020805662176256337948206912745827962819237374495762940613021230404887243924474012253882071938873119816782324600887463215058665033643824451146485562068108427786192603710814925824320870871476941435299102384901052180833262017511858282775 (-20095191023831758460965829/5339750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1653276329116548566090377549287640097399521468225906706596015778014205532509502934202132619150210768300799315744829196107739204175315210384548701613224898130693431817877952371355513311024003211604464072382216348899957387366991152622752841639121177 (-40228294984729470912978141/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1678370776308338613013649676910939169087972554447252584186770916610682034223299282567275166266273858410994999570758341688524478746013297185672867673635942959795494655123394559387101944169292407724282165417038039580599235576720220794017536110227737 (-40136228876483553311217743/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1038210837701365914011074176769110019285560043054648944674340929561066034041169403206939253287884216232369259309709031039501402112985195601345499979975726405753288230072167191604262107219502149917855379855397814482083115842759092925683364887298329 (-1254709652852149461955367/333734375000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1030769489875860318028713658690672546373034360895030976005857619808275668750979692840678611378996314471717389337187727045125403913545723695338377234136697249207889343003659048239415718034829533459840784073428363937943709620517896191221858468835458 (-39956914125416835518743509/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 768155133151682675177861418757443733370330934158637774938222835842029699809183499964375649628642219745346084828061661630964636662676669806788941562775693171957340986732945965719422726458560622494596128189916374298141274029077859421926521075859738 (-1601688286490002124299161/427180000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1001813454872559730035172657877395646336522185846662456049650741366977266213872825151170939142335871891337313280730537885712859598530355717725177070546148797751089988650122554074263483447603861690252065153218252979992730188065826215048212087689345 (-8033724953109468067782877/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 957503795698925776989684194741172620144153707726637106128178433423697693958435801671865021384006967383015142528277026828220397649034853861669420043317152684078045974459011408468309624859099539556811665840423705708499614329065059623914003027243290 (-2010216233088346081567887/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 468750084934884321353942166206108207928505488859579029086574154759926923268325531519433947970565279569912773505028232383963545715911350529316389643696400478799667567521273632531926288549531206822217871779101359408008305607530174000417218504130842 (-19937122137836165889283989/5339750000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2836387964455050196347209130462341363654840947664950138038314977115521493245970127249007769067485058356014610186560840722755077988782764427696988348506033149823283499624498062090002210862392221063230311735843650772436690798176626668754787226710284 (-8030276962127023964755543/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3243601209553336171087139430208743315260327894710411227739590082846265635482242101729420100640840326102457996571214822149495070301548181317739527838421767659727982736582639264575182635218384594942296416396434952834351128860389373720169781584343169 (-9974315131950493645393127/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996490246854917837634059440393868762332459329028430795260841124063232509922956634110835003463429833326894589027945887577626632637962501695010034037303163772008540417101992196607314392574932457981683718350210766442132249637603250446527551023141132 (-40226307685641330950230523/10679500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2526144110871468653747485477297185101057450682403699197508917799410481239965154072353639886184249732776482242531896096277399693101264883335330452811899196407165426990176530171653973192631967848068799419067829079801759720564161668273832404760727821 (-795746936900691692923/213590000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2411280034701944246056660123420680530509716892571391411698565195327263489479739681375073676531081764522455340778932559138795585534048766789947298831637206533012166645279164913298915983197160587240900040080805060862762972375079771357133210912968985 (-19988173375336894411637363/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343301086186891416908686431694744487470815102570832623881408647606662456169691742280974343934166607218208616843715014593582177822489645795962238110346293498039751834259720342966769273131240147046642006253200853523864143780339070493227595657412890 (-802363667406301742253/213590000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2004438948159193342456279848311125790234824744093738451631529124608239097341442470575523528494728529300411385751241093262511880871713223140443326855073622363268961560639503301838533513114601801535721861322735583682717055379897622360820185446035735 (-8036840853471160050726541/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313823160168942795566530953561705595306570105459946975759917658924345743118990890077011748640277050447982183719767677482922156293010380294417266740590071004086429007992984362194653610013869989259908233868509325533326274933844275473042363941781634 (-7887559679336600940966447/2135900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479913475811124782202143905541714899513986702117786407040553984569503813839006480099296686951663870702030763537192328774774046020555640934314480739656812004261760739962290010936208454359514617597574438382229313876939517820013847058627393905611021 (-19986298515788159918689267/5339750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2340462986496965381068102553359591954396134899360697865709408260528021840251365027248087255300470619651003486983708277757590702054358354533551994987624557736667825050810341519581584394820215666472615027682589367799467173930119668857620454719955223 (-40031209001719230104078177/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776688695601299213661572986279145405759528711213975037830855270160312635898584617057916549243572732883007462852238857132199788936231177846935508930054814458778299761268042273155135973880720421056631193484921974037897091596245514581899867676938519 (-10026601755026990868893503/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1403759619742154899883577867584211418626834429883311490325373495711907824253727544975393879104066709673585934368073240305336248482229848229452888951331506759146321978678652222212569855863999118959744447230684278069005842037024349258107300206473345 (-10018120659636077785615537/2669875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1431511635342487427331533203992448075026803169357458564258983072629432152975324966966327814989047125075456617618144972060058719719679724753516109175921387201386785376315322454042810050850654531858526877883200250547470471948275117660688472642298137 (-4021235494656117471736669/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342313449992265374935470511541333336379488738740484447732655267989832281276425770145021644829627509974320813118266692933850463364171539681264335239842833557627585983293844541911137461190664749126708756681556499084153550765586006909460870086811929 (-19988501486823107880111619/5339750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1373834352375331611007348263164753745879988023799801360357434587015935782011133947557907103511064103366189671144570386347703879933281697734699799554143107838517657338008885439275979363865640472561787078684540091748621289183572928680071344294691098 (-19964874596326614882147849/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1028142604752482096177066828372736047641339114609947422561704947888188278909702584804472245373826377967176314780152516177837574019496513683402923583654835361845912907374200037897046321279660407172065536788290648851926425927635873235120996603244826 (-1985247466513866830221299/533975000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2738780318933848328527291060110986900753147357276696177065740709617856809244730222110537632880863222860275259032928456209450195909484522523246443376287792813502005053112129246762611977085402225491570963952796708996525347173454264734755400298844289 (-20086823740666161845331309/5339750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2529700793304262611110248109033019548221247764664937522196152164142789694574778227318772338880361057384262296050421592015158218044226241637215195908825522391686686252946991821125731225210932315210919021588961989463983834768077624881185791539114263 (-4989415864815974963899479/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396630120476661970022859693313995741007259229222351196670735402485902539951828221913394306103343949326395761170775284721659600059916887730351666481030006802699173355145885777266506922277113574025895594743364401284044447408065593276162300756037761 (-791710249438425782402169/213590000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2705447357581715351287563914999077809179607224979705787655598885169283332991144098123350930682282378900274844578544477330986513750718253134268796738265923175655687556523373191856154074282896335373910457098313418560256245295090521875881910209507457 (-9959341973112988483751337/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729209958380713440417619950007155219343822199646508946555336859502182041805967830377721310172951636435235105407154111661800870137722941511568808863096465702717715416902843856704895689639374794814604366169011053341830270466820982817888289112322329 (-8012830768470582912522191/2135900000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2153241654976193637825964844025682102671592141732296127900944418499705376807265556434862170094271279655724472796670770443142259818317901043025166400954579625709370059235240667947688459503611930842032615050773658470686668183885567555597038786281601 (-19988671076841869227321883/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 851805608634542725625050999504607526453277540083809674975515399706932784579889414777816074457283185257450950520504118181405870702551618481514139867956361646045787317342264009049694185115982960179720452111534757331428383892199388594612952210792730 (-1998633971979401909793477/533975000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2139064544649292953143358533169898830410725983393368938962771987973119152475321283317549616522679280752834097085474621185468453334870239460171948874983627968692057031369874880346334890611872694680680616207897222161163287536671870372015580794204289 (-160547055630047907503/42718000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2472373659235627394609442514078694233515582186448043793275813352378116385136256270054716295183204352545666160745352529327225054085927854715645129844834630532022802035904323404564856430925390785846010843279035147625985198309031979834439909288935553 (-39787835060557978264628919/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388361261641263817001350185828742935412630847060238725958315420540710301012521208800983463961809184343571947562907061165662300039045378556271157220751453887638212393248952308481532220304290446859312801289209498920183973594664398138774495166197889 (-9880956809541031845654433/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1947081078711531530394813317496250701158344690992060294675114450689809871341909937782593048452242352462302443307387841495560335591553307136475936173956060826937308131180589591965646558205323968280893281277831214904339194039506914667154801465245825 (-39100065236210259949263577/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1951084778580643013143724880634658701102474756536116546769295946472408362121447794972074548979453006193837123525292457858367679183693697236047486035230613962669819515634482843252014284499687173813264834185011069220916038486969120463418303216115993 (-20054476000137466182797443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1584354455638664992755249010334280784955080181170405553923154575137817905451020609002440894301396819242567839162774887643922234717057795973862058501598105616365450323273892058971636330152170606750855454844667239876102474520956637936783932939346202 (-40197020846895716527556969/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1487376937481370382001654970261544642335616546134492456739218858587770774712849582161887001200450478752656304573429191320414457814693090403079731146506053636866005015645675249230300760474829040518763555718993770052483033502125746888811575298465921 (-39420788697330815562668691/10679500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2243416157455273102241043316516731853171364233754790870924976044781021351789374414008704110205989956308881180486609935761018952211373957708957234066074114669412979096169063953505695410534968452649526714661900544810520774151711525356830300620845185 (-40023698179768181873678919/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2133630243121152379326056994162447802973275691984331492317827414277281022317517700589494611091224695663342231159256935966380603518740769883982099093450406670995740908207747267922908274513313745202217487015505251373163002891406610831296468392325249 (-19834064487864660449543691/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1916719759666501721174117736087132049041756898788341215070299952422450129678605576140363384485791270271806466715110753027481844435913387181789334606625788133022157588900546093801656360872842366109166586680845089611707303479011143301241531391082625 (-19560325775041790592552557/5339750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1354930531458117138889722840490740650392303876377182107488336148675473714824693417763864015870348968986436118521714722428713017232750006675208074376465380076344966061343459107663528508470948870278759438630141640870299039549604487195350061288485145 (-1004540224920120227113893/266987500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1765352341751324568001332034563982023362457804811115195185674373876917423079961241793819961239120443576647651037284464151699964142978446270168392066556225841514644474889083112457396231928178856688213529416060538834348872125755326873217787255472409 (-501014943339760733148271/133493750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1265532357768771543088612203418827095370209015401471574296233014019237590239141327624434767029865494909277986328262879908242086446102534435531738375362072901433036688522641642781156571975589713321417366840391212146381145702836460449494900995838233 (-19949003621153267389781197/5339750000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1352000590288151271736339788709220905743398699489137526416449200531802480723741010047013888337102074114290527208659526068362536034324982036003553462822937745596445033754809050378249140759626071022409946882409552150926510942492500150240913223147802 (-20031345161431728589773207/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351649567143345066418196488773712431648072667485114808603397284682235087903401016126660384378661319408935258061730693592475269956147625578544941932907741662124569339294005180377380369507467643447196048433529052183899777850356385080409146768892186 (-9923527565232827970350353/2669875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1483682336546927215249676145218051989781331946737509403013684769240002024513693806540937604202431973859125745328833041086137714740641421827443853241988743963091964915359350900213652805913528908925976673306699622455868261475414891370366456652931201 (-789324115481043765241/213590000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2668919297298183693403255938472877672814960696903137332123713485533312777779935294859537494986516777959353205486855925093412422396556990326041348028502590014252822903741784774773046871772324559814592645828952741506687972815092935775996019711766657 (-1528429590194359604097431/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778946704082495655118188423396587177500239921696047007926271420663472577463261542104765989231242683663837902077228100977839448314847297822742936413040616619466781561717678100017657578724138499309300118423556291869085813566774789300893179744145687 (-7986142016959280929642467/2135900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1860913948718887120385728167382902508695305832024155655694796897252374770386603336857328033421638003616167363657383506150518112784377862978569938048034580620238846307778000327319015024779189289205666153810029344072228338130873312771605149681918081 (-20020925882197123120101967/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2142886697406695742800521861662791801633832942134549311226897458254610724786414442383396350727991403659611438593108314047039902547251076963166305464933218137398370648992732129210573656922003619209219078898131683681770447207445570811089091158130817 (-39660698918940770979365953/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1905750276844992732090696052505218124661150079842573052065178689490255970180010755741246043279699824773194181349035007311886419548828055348452622859758207312166658229236520407634358134528267233376515854357830370945693274731833274530985378575274265 (-20065351513211886093725431/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355339572468484125961417775547668268892634739633172074412209843874927389110779779240786781854081238968525797058637783578344715938373280290821441801779094837321046531939050013576651282646356530043010214556952211416810278653827245578534839230730522 (-20055718484570938981977949/5339750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1197444507033625412655688325381988010735717901024209423693386134654758046450458681469322811152120820910224901710538825335944407920858559254276933843558455700755566375687796807254662567002208531709082576816697050227943712687070070808814737000911129 (-20018729788043745376249387/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 737613829810827526733725469530417929005986005370302759774012187353774277546378788601587614037769275435399983163143000201516390657672539426978661003075302692694721331158297605713956778785547529311240460467559988975133619642196987539598568991834394 (-317932855471677742184633/85436000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 155714599386955980742730115713467754565049628941177795340410210153614473697304334468690767912425694912852336586116578457029261916146582934169971911606450051865945453782642066848695803674959117024733214601991137908631539546389356553798657569157389 (-1254508435183348756655137/333734375000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (6201/2000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤1022) (j : Fin n) :
    Fin 1022 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough832 : ∀ j : Fin 64,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough896 : ∀ j : Fin 64,((model.core.support (supportIndex 832 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough960 : ∀ j : Fin 64,((model.core.support (supportIndex 896 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem supportThrough1022 : ∀ j : Fin 62,((model.core.support (supportIndex 960 (by decide) j)).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP19883D6400N64 (19883/13483:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 64 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h576 : j.val<576
  · let offset : Fin 64 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h832 : j.val<832
  · let offset : Fin 64 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h896 : j.val<896
  · let offset : Fin 64 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough896 offset
    rwa [atIndex] at valid
  by_cases h960 : j.val<960
  · let offset : Fin 64 := ⟨j.val-896,by omega⟩
    have atIndex : supportIndex 896 (by decide) offset=j := by
      apply Fin.ext
      change 896+(j.val-896)=j.val
      omega
    have valid := supportThrough960 offset
    rwa [atIndex] at valid
  by_cases h1022 : j.val<1022
  · let offset : Fin 62 := ⟨j.val-960,by omega⟩
    have atIndex : supportIndex 960 (by decide) offset=j := by
      apply Fin.ext
      change 960+(j.val-960)=j.val
      omega
    have valid := supportThrough1022 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263006121336408445616880298909493255055393292815915037715602941187741273634154994344808520221018227480815634720870361898760284304524938180958196182917795368842298550617834657194425806510820871784369937727482463033077744010734180646732515123360000 (-802718922815033918049/213590000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257491204555652273908413321604175712382421072696148967535029934621205454787297513193397223964199289185575542685691608825114264458794529757936404005239233954692481893459051699841140183047650588465389329945279809359187312885423997430358620951769344 (-40068111297294030133977141/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263178499928271427582869298058021951852882963570070093517433997579684399926273843647125149132258326033721164259137998740632735977744624701796843025255639141603085613082738196863377361039758599401426868881349785067317975262545710147199871164051712 (-40138067066394281801522859/10679500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3262988748033179032138379647677791786984314401212751064865202256374396249696366840689962384925309190187527948101509861985277537811831153594115786233594627122595411575666464285846027457058816790091447131928754646023225046821739876199880093750988928 (-10033933139830467598732413/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257575648707181086948810201500180570712874945105307875076950529241180046345888809367823884783188180926685960288244320963238371333930786478771961734925220990344931083225324760850602894069456531327897631750913385392962455852950931125610995744993537 (-10017287842025607909933033/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263147816643107628871623169558018470020416602582201323532255303652476431947924284089655062782053684293459836202036054840673052174873310349045735800457332220476394975648752161912055068630039866949047664932192212737214463967490855124001423095160960 (-40137689072711339118440727/10679500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3252275098171669455324892346805212231481063516030054630780378928078111916107892739502357747565075278647923866331230515907641288942854414760951332433436820573545455546868446407996847037083742504150275918314969189317675187292122846514449990575681794 (-40003951675477571606972859/10679500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3268423622593810030368145545856069626821587051391182506536131503962674123634234733224421544940681355650404938609713564390239108355813133667889670186719468666146223007328312056338919946816480049351990185665600663499693063556713214781538365038620930 (-40202583336968133101813127/10679500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264091366732291236751695923898095113055533185894804585909105841641352680276938105906293269732721051982076373547383130846767464553975092092303733261884408788533531166895112053487809510630683733256966894421334701193412893769386965756526489876848770 (-40149294994885987475513127/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257225187245483781911778196535618896512636632928918737420145427751403782041613091060555694933546960118148562149563635130934451954786361357774808796453396346717953365126912919805021449024711734961213833516775606792035347978327121748498745776586882 (-10016209856171309054402433/2669875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259062329409468037957452457325210891118591809636336148446786800020254219384509819850423803474868766663022286687083197945501827506708685439185198778194797674183719345602443512510681005355923666878710347215569361789454583800863634240618063285154051 (-20043718436487694153912101/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253811294090506209747028446374523355823896955429144587126526885605213489513123266776379503232235998680225893465450704708856698871790435359436877749093495781487987657224752394253890090068937644140863995816036451236224457417652215201573920144584963 (-20011423849774331214496833/5339750000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3241247608833980442317163738602033715422995481737071515523436183633163443612445789748964621392997632157718425563161861399055901913949059011622951043356628587547054471992448009465931476853612867305654477472101091260807826861124703146224842752094467 (-9967077634006727658560067/2669875000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3254879061995434479139910553430892217375366413166573588739368207750000414369008996950535198571922530569953188562507725469035215849363449353359192089861600736451432573394617840957378156432218076113057986256931029402725092627504748079788493312127106 (-40035980649668648438707677/10679500000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3268631685481660387528096215721567001526321230825671107495581951973203887474679969705674701023889353391712064202558893214875696054194167094121772244034030814521150268757777405409743032698945485392927000103933137507822153718726879752418358679531780 (-2512821379829269553459427/667468750000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3270380242032026713935110783404170558107964283178622475975029069170111318171091819725970417428010125439023470047852403639554499406613065322140203269377379412671390858321516376430812671058303910081762939443356897645521633527777027697982221390409988 (-2514165671864037954603177/667468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231359724837960693797189479091668134296564056621632396269541895198616003383401134996056005906189161993369021535628376892379515898637790259007364819992926354814672472121152282579776125644458361151130883128074811294411680897676976975478968852693121 (-39746687917914645774183087/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3242350826612514180827397690060860489029646015897286516884077245583552959779972465950930182283572139876828319806353480958214805492446517628772543880047238351947900366974383285391525317345177003015012594705812224688747844221399691019908578398683399 (-19940940215160244865844811/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2621153418706082634892421876986968931207137912800834074755110387874251727369888394350124941644665598077724614659096782753655142052912201635173259947595946863456034641355803181122663259399263800560090753903652724050337215866859692364264101869277447 (-10053824886384901339462891/2669875000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 1022 31 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3199612865325186219180246065204343611144766880678758415818054533619146789941618157178222073872688250510716181365446624118169838152478123998934553533941777561239364117665007623937382733953216280588203275020479279395391841328337001557586721716748418 (-39356190568734670880627973/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3194594559338090925651851792252694680212313354232187814800688980230022395276206044267594786918340394470915039613650588625379873535885580492848166996773226878539818772757235922249754342426938275708767422995104468044223386666850785501460962532085889 (-39294464497589666505872859/10679500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215113524423151116274970747019108136868981282594185601283137566119483775407816367958803694152225455751926797830324781549475743560825368973812205760745865413273297891643563130366595042293399641429886301079177095441186305234965210396591834804465793 (-39546852662371743142377141/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283470295027229626847443468094687508019590391150338413222471958755681487738175660116958001824497332367213698746707631658763789220596249089716882241149526157080730290150445405136417607599462787847380012953970326083408811495371270075632605194444929 (-10033121298106202380237013/2669875000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3259292454048196256164430444816400483530568868414564419575754823837947614785715822357369471548094487095884361162266170085455123045289006992701564843756063278530193624496547519049562541896276275907186388552162464322589750637927820613012039358443780 (-40090267518705844200818691/10679500000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3208676858834774419651109283898765513680371427709742915359898061744929083504055966727118425209986426422928377353513587657190829476401254123668466259677141294646505769650139074264287388429880056128807867981367366673726309932324089140360265394516228 (-39467680686976851118577973/10679500000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3263326759061677459646060088869544931397522448141894317137815329729148660407160228524305133793429469147565487303998597935492907847274563773866302710473528642699145613108047919885354534417717055777823859044081650883470441246527514279644751120609540 (-20069945448085108960727557/5339750000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3200730122399732833431993474371704674039273490667397979136733281483214904903743022476297551818060428384964374815127313035638689146333088382595538241131781698704168803853456229466234725830439611802661254545142674117962721029070517077005149068726401 (-9842483296238454704457897/2669875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2673360950271491668418338050642138877820936143268312851431056320837304736742680941355788288909093990853366454952368163719348101081092098846671388710854620413938149517108439314459390007045366015737141760490265513144511630618658668527910425847783681 (-39919427132697979112966847/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429718865800190739228413138414624166663656504293788300717640992478868220553477242567190868225268924703505895874779246812982061902589945448009451089190265639585371344762254880337694945396966418569311123913832302898803476281124765180728820468269327 (-4999966453711640508648871/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252807757918358071516215903315066262375394375856684376486178629257255277847908408947217442930457098654253407639908745726781428103392083178237486343759692457147746961610088123623692000518994081954942906593749252168591178713281998509199978154958977 (-160042014662500817219/42718000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 1022 31 4 :=
  .split 2 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3196666384353795035269269808350915428644042424366206034606560087708042278952230477675153649331139828022130532354910985411282020205879447514726572662328705289758588566062575721448981301169414267232788766972803754356679722273386225133506896555556993 (-7914093335128340887586451/2135900000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3192137109503329566652431279524489440000022263519131544475722940770423942404429721947506861689056288241877049947571617261274447926023350048660317225160969815092430451360907287623564571491152414664232437655965150400985676058776355371947961375551617 (-785284730369785603053/213590000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2197829130719909671441395908400991890294600273478879169398969713444084032741969813639562763798870253598150957786489526713846544224484899508740552551293796135999686484841649318219637799902889532907782339355177006605655191494898421685220769698291841 (-40117253307510416179491489/10679500000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree18 packedTree27

private theorem packedTree28OK : packedTree28.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3234274610881590004449904417075700019127985241019169787785192895157701775311507599811735109616726816768539912723864952614652279678655133590633296356969269238119635054839850110042988345616990211486331397736632759550986572510586644706255794636550404 (-1989127044236421312156603/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3156641497485776458127461387053825180081559429647463526036013783643599474197383255327943026246758754266523201757701318100365275443217070684864615450701960396509375294230656853150087651297638453619891329491234067587708079065759560306293484998672513 (-38827630147407651104792559/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3182949106553448622818889194964772697076219824025573114328089126909320020977741122856116702312698264318062545620161979672956676496204691990264954041487102981501685163720065597735120235826744810283038567644763685319840644972664185616456692942827649 (-7830244444608494818954761/2135900000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3204169619688255868203434527089922061912275124953934338727197309384574865234746638115995541957250746355248272976575949306513304064288019290998779779235167790306955722987851717501819159746430180924589053213078958148391559623888952358215664337383684 (-19706119776597659611882083/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2918332470120347839878515148278800223596141019982021059396242245728609107518177769916604204327756001937739175503970582979006521341814969156647508021039685476444167356157659043999055196650345431035644353321385662429211558977789940553204500431597828 (-39397791874509160999022859/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3110667986382619385170428402299248976799138123793774496903171139046835282355070194540495563405963095002009689354856993160460057475275765633350439122011372139161275461725360208093855118469863819101018594959173010702406330702561649232150664163692673 (-3911738017256153521900401/1067950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956009877297884482082072790922781954553693233902901555634944031770314420591750293106209190987279697209296888348681915742693853620214478500398797203785447195624034464103393579884314538153869969581646647529609614190495268523394773744100683786403969 (-10017422854446413702391451/2669875000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 1022 31 4 :=
  .split 2 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3267779820590928983641986467820174958975206960953428346091218219367027700997653325023115448527002276074262404484813162628848330018707384868432432304556111008903196960897024930208126273182970142787962654551450481962078427630688299233170596524159237 (-2512166596849054683378177/667468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3187317176945612800555553223814422340039807032785624012227898649248583335126044275943159005779502127281282871946185730859907661264450988181335205642804579351623769638729885897395103447454276201493083593863108127938670848317966677261404506346713349 (-19602475236024877996702557/5339750000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3268806434344278205300792662755347718392144106116392026777195246487495510214638452115666480244113669955337199747536306528479881758630421518529171695220156705437702309806144878432370460260359925250936522766650646637836793339814759067895987799290120 (-40207291433733422104833087/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2933799190066726433438875204636400184368808057865546181862337063758155289091502812336839304376729860525256591234289665988469193354120896818800408182236384352391942679890922281486700213464042608799323168389942652066944897662449655440185377899901057 (-19972161686826136048891557/5339750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1551005840080773144335620596952608022644666142139110442991916215844538834446506723755248394260281768388700944071036122631901039590459511750462586546371903970516592558978798458137881134447827239574530986105164662572096031016572252070201254206206229 (-20042920036552351129066189/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1369481258968710665851988796642293687828267007286847858862130087375421410104390730696176926811099166585722905474777723053423478595969069827704092507191374117584698771554249961391906155805759395142974307297066450378937269280545058967780549792760086 (-2500212810065506630596327/667468750000000000000000:ℚ) true))))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 2798053549480423609332087440972739216228314365088881618429175286965185079811966231798199388674386592133350224543290048143133382289834571043877922837319731736612413356100166192024238011909233918023183340553144578528757318349772015523120305654427909 (-10057586779142446568065057/2669875000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3224373416903636481530389921720152758312682187279674071753565164893982104548441680338982915942457319826828347165166226525530210733425476290222642214169089691575810886447132019617986470390277101373889639280632725575421983458394301170907696493195532 (-39660752728348189684172859/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250665580141001701705171199877605811029188234001099055027490121902690963540535806595963787266385533716563091432787807760901579986684234343750232455027752273470732620388752676746501123668165799002663583513182631592442734222045807647953398724120705 (-2499009706143164573389809/667468750000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2837767800644822417251657804729179173235176987772992794522154319234009017211107722934945778253459281597026516904258203936142212860390107061777688472028816932379061321895524104599084552035166373074839012734270829517571238520455230742942784740213015 (-997169965996568324721149/266987500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2424890051238874073653002115434798542531410492935461563267000400741549957058529199450454081680965937421217142443662819546107305908708095250890116630580596900073626097153076672342668364921060205297253205875037678746261313954144862801231681810747521 (-19813879340175435785640259/5339750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1523287008271017588611040266888300333009601363607562626315950530579773621077495931414210703496764742466787761461637124330745430934804157201120877368398886472985124352104742973305148484845547247704155432041070480316653220008266767863504677351633177 (-4018689913304463260769559/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1284405834010929999855818151787004694314765546104716457556579262062448646272256979143105783167617580340481222813681251441170165156914077940975615929265212232196221329015462510635602816078320708741117972965566329972683698805466071698318089069052186 (-40125563058566454226389997/10679500000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3232600183897927168670403578671528961097037424087669997061804507230589591063767262624945384283195095280723711742698958617751494974367714899299095330391664044672996343505104735750143731107858962921813883024695403886049084397629512144299059696541969 (-3976194504077408728839317/1067950000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3152061170649810183507684938366554792365607550190905677869501150206324310233847936591353006242807936451079690103916165446352514334127740935348622158782245738948105548975737698892418304424433732799299648500808538885070623888967960872898086337921153 (-3021195705132943301217793/821500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135590940578214533861205160523799118987160943425929494170543668579078948578277132361270646509900104453089099657971678083764734825381829508236411224192574453416612684005169818927535716361623156908508161551597322341517252290195788575329514952499329 (-7974599583043558699190407/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477106881558785685187797285509740283976709775300163878589775305511901567806651320544572062501931620290156415672846309622203453226436221013472118076327422831956434206450456949236644931107391333553444692124588030017532079853756461161482250405818497 (-39841420322547932925250381/10679500000000000000000000:ℚ) true))))

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 2546781433212712000926336141426681954278752626332758163183822607928606453408844217341452592382033468388054894810295306351314692427931911316974023838698562027174555608149204580091006605886153120108959375498821665294208688842508840561164507600089349 (-40052030367991051998641817/10679500000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3094974996743356816545072524525118778782098246316344633723766633055426509128664355224224701857020779711401342069938084234995964343526697971225636844551252721771401874011782061984832519589430670722158309004660421520682696204403686648205898286280965 (-40045304532738954364411701/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230758144910844493133044324223407981411054925260253971036713164429309607233867005197534864870730822096740264781882971931111866535955570187807556908793404606963655660059834133940259144885574791358838437084582499852275513247980443717681175859540098 (-9934821664069301689092243/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895259771044601914904045169266106152426071654729920608420958469333564665589702826082847581716933445085347479400925168999948850846167944813250447974189839774166251708642859254307355660795815438369155622498475705355470802184037662136382034108985474 (-39897398526354508603841129/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2221221150476804878326085959163044650120548004408669694421546791921954439553953146832127396555969203090555839777853544827366222190408681160645535879305381639684126906480489428223109656593599426211621621081888919040179190009927883729665487861334288 (-20048797826012689242739561/5339750000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 3262933554585588151624108240941786253186148392944040536398112482977354514972042622458729489032537262964354628117846302266592974694932066341166362382635275706335880310870692466530782014117295322839947146574354649354987664065192013267190171929178373 (-40135053495213667329163577/10679500000000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3252975734578818030480928212039385666757061654195264057572185191495868747584445867106558443641765440704253770270759066806770722036483196458127950062670008975728962383702304506926799300194495895728179066900314104008385831469684153480090868084293905 (-20006284778846848796708061/5339750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2951185412574107391599381898661941051425503032552587029518635379176825150372503350127660968128865008257154194540315321992199952163650447175394367940293214491672093863131553621633938853298990580046719662296246125298469610434700819839174331539452033 (-2006056420294811734993761/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052747019674868704865048256488211495107500994021969243291400364904219181848249478353475340059278443705139642903666742944455334063346285286592008811114343922053047982514673828623286918896210744224294940041203457749310323419203277655635878209261837 (-20115333054898999591448249/5339750000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3186688951007696627549816260286411745795428431619362903859473963281590984759465340959777201496487333332161563650410358726132635087978092815877343235716863516097257604810313499717696157186104585213127083111299508057598409375376703513567815621570833 (-1567888893429666846283989/427180000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3158035763675533291137748248644814790121936402485391516927062224012802910551836816537951358642311877638149464533426865960824910509299503870124290922568321219842322115276352215431111340650476873441158451755057593055717017200272985218948092454154369 (-19422390262847784580777557/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066180452714602743744710402986974613189455366703996574029674467034057295452126039852513361221885272665286069301617298766692247246290799649728445629738384235577633155041917438916247877946961818627074775939369734553730864681269613032501852466356353 (-39978748407072502427789217/10679500000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree43 packedTree52

private theorem packedTree53OK : packedTree53.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3247287110812698749957593993102357053053701310205755510518260510884491011540035026688735251338574627338960741492175068922450694662668716386826260383687450211208136452065684680618207666074089687710367078909329433991200456358486029170173566069342339 (-9985649377195568326440147/2669875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3246711890380137203032674710943802328633534897371029515247299440243961344290701983423056535518355278521788657747380976188598034031960468206292778574227256961335810978581669619628833459375148129420866913177692385854542146237411995743188466326798467 (-19967761398081484172152557/5339750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231083731553075087421662526226595735138280708267399917268681459547636360707085950683366520765719908669604045834633675499685395603241874842512741595188865906896066259768293526361920656837161784397276854801615228400585056585645845357259768318488860 (-794865823182533189402661/213590000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2612913836621553058459393140308609994545710411737292566750678292643344601623207405196778400624359271963266212960691782170116907451625227507776285658575717951578080417064018223873682668424702923978016973341811682895516244564611146091735417703321878 (-39894795454800264536534727/10679500000000000000000000:ℚ) true))))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2816538275271758713377004329880017489838626913636025238556261989993836324814642913090593371027067223638147912382666733774721665085426581150569303418911686646096317800458902002894962968676230183883940249184997746366547001865970872379679188493504643 (-9971436036841794517166589/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1833420709381799609752515777743677056313417021180168160759622431129287656606213887827849296917931464745589747235119588719262803172380314314904126743717968606854476240808654771608348517416712358851419567445762073254330360634351574464346525648257301 (-20105631534096680312185541/5339750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2023692240754712768564498359351339061253420932588024483393085735573069450522367007407386691315395131374140799613459296771228430724166354441001496137718279899878611241676454482765178976377463635040300675490339725309873018640047570541966890056093979 (-8027552981669784095434973/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1027933578128170021722117425496650115853542316334148304086379933462530130866188315325936634871713943436994661520495892034660384346491891466992484523609605699394785461112174857829010414069250994897490796146570569799143427476298313468006439799288085 (-10025227726578524290649827/2669875000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2768120337799529630459064226057770666526116556968087281621194297186401219209847035843522096343964773319439094505253547156829350115438344231490826783225174254379586123746272781734195953177853716500505762307168277192537052711891970856197932834844956 (-20113543599112479108296709/5339750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1908180090885561818933852915666095059586735926935464183090707918068329025717354678328978879495310394489717677017304030421634444567723306782317007027987257212598070227451646973605909344084172391311925959832383961338339897221026307712656559907115292 (-40217944133532921233507473/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2855680535823087458269847489243274585133055575341248321888148274213783335009911217223908348438746327627631619681171902411587863065259138042660917962791282527817154021204759193391420262018498460449248921884523644687116264543429048144314829983437084 (-4993999910127083175823239/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1953696660671546706609781973446964061932645019719452046751059668995806517026973643441974063230840055375878465194963870521969948873688715551925376879251134601926263506314785930012413172374105589376233337646713823349176316172839915792793353045442844 (-19997718512286799415709349/5339750000000000000000000:ℚ) true))))

private theorem packedTree56OK : packedTree56.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 1022 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1602386798325819488480988268176718630808667234396588197978144703391783609874391852950086025732844998081662127705284953150588042539076677923311798129640828021925957263617547925327065409767744434842809391938262934355259729684111971170113812839342358 (-40113684960652610866550353/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1005248810698993098497095205660877307768645354234691314174390945044500522902532805885668311499252057262467956804901577232087025722456326575730404395783796674285607250599897482882428553303166026541216355641788927770939715688822307193801738231206166 (-4999757070569885205108363/1334937500000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2052513717310511869271208963677927139772397473460314855094927248232517589897365605094952375457111555649624818595227136534688812398823426365408504861864219150237028984788974693446368246330416789709362159133726176167817724545129348478779306562363670 (-19958353895312703931147443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180832555608399400422339296537853862503149439444632342879810197448394451539487459111215962199554021146294959034769608834646982448193566276105178363446835256168209377388530269941673978913092594420525744441459341832152034305778970667818909756121366 (-19934274208953238837103133/5339750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1825243692026441249729488038874902606936960286835462810072582182289396518849521544239240825688132528025352439947621234140630409877967523113316504801076777070391137708508955970975019070086094115036653406155615459927226988792223983453647272780587286 (-501255350211226901065549/133493750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1053393854471170419725761697260832164036924365741891720177294939035365515110149736348491840325938901734354321783329629345635713948880920159517187620241775207970058978802330398885631088911913603566175853344775948399573867275558568556647911889682710 (-1999088579755136682849757/533975000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree54 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3081465391126890829059289863558889369893333793384647928559514951068117274764772635337783794861528077903117502725393630375337508420849147994662915682032195503396114179987114620683349802768788906592132196250161562374941416247666848217674729244291333 (-798390774379521122469169/213590000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2736223291680427002739673141535705338073118906590901215672580264567579228637676879100694289206065860484279235160559653613384803869633400056585192786187766276935774481892518106635438791497414013200384229085973279283650400148183169539207832775393411 (-39587904169334887588413681/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2650798212715822792693897556036970142272069990502665060320796675924511219198031675764011652530661695524281712741839400755565575664788847998743880520580868300176286956484938979687729600792997031155748362680249553891246055669431990727533742236483715 (-40224910418401446511027973/10679500000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2321266372024125951637073544696026509227497960048786950955400796900589607433788144398803891834238182756289737985404824541647354468580199661717330274389129174438481261822034028843837021466101421380361439502932755082453956767472095986649641033625870 (-40088269701480903409887047/10679500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2581833700411272542716314122712744695614126126401488783035062917801093665375861059115407815494022312090173379657836042601238616911416424483479586810931313231115967543525928355720329569618953810183996095759289195171568136480456528523662205172011137 (-246555487678860760750959/66746875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948106572446832191682651855868799392365002937125684779980150172888411883998684046638694700165047820594920882036493179317067166183721284922362080597443535591492148166848358148068118911856719109553201392076756343881220052668523337783255448144437377 (-40090900017522812834575051/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1794890629858658231218835564057396284508061785296094717448267993075057604711785826113611973548547507298459780365877855598730394810506706136679653845410990643358249956281403078743467463918641821664324552185895195572979326192158456251278706873430286 (-19695151544563949547095411/5339750000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 2399694750328786216617455355120035642000510961024137088293186120339364070228145221093710654862351621644581499760405797571009150999461794584249542845936673283252192272353908887533847359685551702948066010643331871720691275399892146130597732425904257 (-39855064696153627391268691/10679500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1954616924804078466830221152985560653649889220205208022331020739258938398363070669343144114234899755594076361330867047984564950822068921609623906149133885383590579855888745700770767733283543211254749255680712032421592728180379356286976070643577110 (-400070680371480566587/106795000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1735642456460069158694417915421025497745682188983797007507266876038660772762469557898689459940868561295773095758332189483713102441020538503414644570899249093988752773488114859738509032610564994770498522678510778209111884041275094201902401402413334 (-19992414474758687194198837/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131977081782875248866216205216045161677797571575740254742040325546730257106229533429645729753145234652673080526990370700688787272117028048442822162266919167821926402959065150601631597518317068652899816469325118579798257928575306779217293836964118 (-3986419599819665134514957/1067950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1416199243464525702418041433363679435953409021530384236304937731800680741182779876236512858924980495312384943857581632984680348048013926083257685293179234112623050163031447594803502624013593291956539335260736855279242305551446117579248422410322051 (-39017620993399881767028743/10679500000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3237221039759119023358246913122055440844914203622596387275398329814060082664162085452950039889483167970153897113493854637910062774798875555615720148035320648343063880721895366212276650618004175028228459778565826113469818986280864911499235343827075 (-39818782993557452635667981/10679500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3252671350138729103629525349718078610203178110497652867488060302672861574565143638867477434722710869222065209137118082903327616148706161734047951031400863415799939977287849460523861546125599054795267747214382952615125374866539652304076003458068752 (-40008825526204877627749307/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266928398498030536618689450612280679755068491825603576119239509409815173950280618182266210979230410611510353945256140304645686892974810668207465876601198719834989749713390877078126505401511679614544941787135490622422619348843800736528911367524483 (-4018419258243626698776861/1067950000000000000000000:ℚ) true)))

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3242720015817871851015215859930245409444072055626177851785547758029341172263471846503138123461756589953870417199718865967228799817388915537880606653451104295494517749642541192105288955905318904898384352783284423058087119190339099047541704298660104 (-19943210765398602053923179/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177579349321264624139556929539159043664525915846949566755523921955281208581711963284695873082865505767644981983372664686289922496665474053151810670166452683741975231703578335309074085962518727839415682469590194789844149044499625932402995713757448 (-40156132106703080621605761/10679500000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2551262521240127071323210616852748796013652269811659544656310973564863306769181127498369382107734970193095685295974944042412722290000865157948976988706151943044261413112052163285315071395989970855050928948927034995133597762064227083149577371750664 (-8029763594205901666630621/2135900000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1774846656614215523367296066933573072576055986595590227429644838326877210256205027558538362401941756013513168686374513569722504120660174586608580014404879807695917074916838873440489823292503887369605559620977943900205398733392402427192854607802498 (-40181761046183984874952307/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1907379408214988549622725128838432518260528414285572338989402773130818141805733559659023858817975101527364506252987842688756845972644235672995274566985685532011624382212537570880599240557342666598597819509403893056578735240705249050419999543849244 (-5018421779020082036475837/1334937500000000000000000:ℚ) true)))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1881068178623854662280300490176915309131282654190144482786798463240574399339970892766914008477897871541168332271548334917280469594739608149398631534529064003714539835119611706460646105921887175910508199563003002878838582210088717017402086662349065 (-1256554243314888838584453/333734375000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2347301999034345147355387262863191598443561939269247993304543433143540972086217017615150377329935546986087948287227543166629656801726623761372877995475289076702487922019522490238011419473283356411489123788353186082488341553079038598006095414718729 (-20095893963993187267147321/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622567570053861500182925088930779842511618927481766057724264918824615545902611317244752070692067930321880617217249694718099312370254682159637811965135697945404660409417654494997437205038466607473025790919561217781021785085520328560357153893884169 (-40210547691376478757975281/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1978622219560279039674447401257587385937335443222138762999055727026235192132551321691032611809156886933890394278000781923358394702622857613844510842365955953477414751844220137271088065030370832840076084224725545670926562559866627750759065057059081 (-20048328858800940815546033/5339750000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree71 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2594578177418497037834822346128467362952465016029511328136880992538506293429254315663475559938157125691293133431697596065035890230099530996380032385288014338511250839528000288794439165041671699356371335815385156955767679845492664729275788877115523 (-2477262325848985674515371/667468750000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2953300501542831209596419961065195477764781764878172425707404924630451764272967597420782445229242802423893398063252201104992288302621636691297060355064943951223071416139635048491968877996724162146458916512493361220075184035042836141116075697651843 (-6172109718159425109/1643000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2123607331832867373154414221994112881244115917282385021180146126581552531655733548878370945897200271509745339716190276727779955499498438329090937893810324426780966993770975832425440232285528230457204794305333533728361720335676348562658435573707024 (-39303754471482212744408463/10679500000000000000000000:ℚ) true)))

private theorem packedTree78OK : packedTree78.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3207656340063367684911841029433149071671327944592513397803069023001370294417996627334685392594253907282677136811123710446130155397850759243915548369953465964764244140770246827680689208531956483612437683348908766037017883091457860811587844102287489 (-3950903227958203829284403/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792517493940768830874402755587839607859190826217583329174748645884464397519568838736419815794504821749298880049689411069067959583095255353827155433540065408327474110669908709186087413068030265962049827026342722381541272211549285509839648712409365 (-40189751679683217539068691/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637564533592830857429336620910448089637459729219889132668860796337294662748339835371087430690287115893093390221693719190924752728254119592246346997224581981794605300090611334066290025282568068222869624787102355075131235670949329321328107418775822 (-19838309338338235683820411/5339750000000000000000000:ℚ) true))

private theorem packedTree79OK : packedTree79.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2298541153710518893395802131076622318639206914969272866677627618204910838061190523561261564175014180569314227545826773563658747235644827350008028050565009414042023099417177726939621349913534690847771831967684107348779501246058057423092659255017603 (-39907173025094344021007491/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1463413422003100680254859206214854891974400792793359782153144936470181535085754218233455564538252647270350076526397053553772205718577495233734529526827414913366878481696947653929838680382373219017371400551741382450007769174213522089896761370755349 (-3085642990905763376661729/821500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366373417257429699462022646944438679043729213997919688426770189918722648808992173554091154626933089427415661778838533269077661375565381149515841212252491987218714118586539546179491761494091656130214978432816239974862513445715049512507136495546638 (-39944909318074318351007249/10679500000000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2393467267646309764773256714298171384956324771064271714332723564774517167881459803999540278291255139300860162275600560203557810475443555658558244323522019311179753369094092252662764139545242504980202200993741554598839787922246523640943779597037852 (-20112417499518707314395313/5339750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2111490924481971184084048012644602066897727498619438455519235259416646842705287216740367497622968919403532328806029308528046873670138469979722556367628733855055008639845164578014709316106308842315682824797871277585086192169213454138412316214894870 (-9995326127447273286097587/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1853230286290767742073282002701158562952274402360789600196034251825714020879605349277526282688808594717237067426181445356654693536248724680506278879235267876754041179524287986393153636460691045263888080444549102951721464876650178511017602185740566 (-999076747225200524217677/266987500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1733668932563388141014568018173668694807231334820769173525741277598440914602532012379800382543679990279826404277670985873395230624092907511138168311452947106532918024792061600867380982754040041594843952222216063549598207422225634603892512864309526 (-3087420160596148502082649/821500000000000000000000:ℚ) true)))

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 1560834363120181838421258504453770578223868609121656675646745514405046354404972214134642275617294471570211318073768546434364414166036392256294228518137148036897769541565242776323655472278732979575737181004945950542542378815154907350064092417061136 (-5028340802508776736647947/1334937500000000000000000:ℚ) true)

private theorem packedTree83OK : packedTree83.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree81 packedTree84

private theorem packedTree85OK : packedTree85.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree78 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree77 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree70 packedTree87

private theorem packedTree88OK : packedTree88.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3202109385557015140475778245178848688552693877895097136765359857393128578858727192344493314741289981737677382016959323617293377564910212969772747163636851890721242852683450144122563262116278852189620884561387065092357946381089126546344746918560023 (-40108926941814467437891707/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926609649276237813248350422363497930712345244363598233965124564433587556412776672645098159605240390104099303087742855725873283297939789703934865231701511474976900187507823293268021348457244277993492187381030838595597183321389738700923319940317313 (-39814241090033610434756961/10679500000000000000000000:ℚ) true))

private theorem packedTree89OK : packedTree89.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3262692620470337993853350092099933931271545652913155521788295206940198251433172961335274842571780969134026020150781322788635819303956684596744058262856054625635377963424231170639046110696972030967293171101946428801256826799316402691037802076573825 (-40132090289345871072622859/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2546638253230924347514553793537435894822380028651032166791814913779029234808102314227233641349878184600468852861402172625988394762696128380258747910776589151768340220127438346130994849768332197545140579157353483574330973325357453434852823722610967 (-20013800239363929391687443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1995936630677850100879376690510196850454645086733979788183226329535813163963610288867813925218410213204549667855516158971897405055396061262955764201765925765513716936962461839365504921296144626371289267172823056558735404010885822182053152095936641 (-39716143473228544933909289/10679500000000000000000000:ℚ) true)))

private theorem packedTree90OK : packedTree90.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree89 packedTree90

private theorem packedTree91OK : packedTree91.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1755491442376213154033347776749994374884393195016747943793512002423437325582980382952628950624768196881307331995044359014025357421506426247147787213693308889457260384569778779167221411354950667804620091093504218187248524402207090070238545548374297 (-40055609401931418633428139/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1409109841775805404848818631224378956576863361651135786570749960434207448029874100679798746265022770057066467846934634797083671106241551602642000824785903701432066485577932206841448779189063439959988039314171148134589845524675821030489632030183706 (-40050016084964909379212999/10679500000000000000000000:ℚ) true))

private theorem packedTree92OK : packedTree92.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree93 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238558419450744830229955633084397429326450882167948221218342938484353810453332175978062010907523306280158513365714867306834936492420919203549653230559383165113399373255767993784710474173939133306805930359097636814281375652143460790187639430484249 (-19917616558392095740707607/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090200839993452398985534506276392961188606892666710325518699910770728817210155117428489320406795837219409238002481799665402154465562265192369468176631544856892633553280244402887286589726061394358203720783857920357252110552416318780241623475941657 (-40048004999730634185253931/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2676910209328843337376658687540110826280931270098795230331193857895548451181883479409407400545502227230957413449567597872941755749228072513007371721012270101257225240869014087461142858455566645020187110881424452798229813080955624944631883879424282 (-40072625906492666147773071/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1176038565794335527827872299418868047906982695615934891602658804212295337064436748280997418470602092988328334115768387560355597805360974514095538286356879129734099674484975540638429452347504164234951832109222195279728654626027551390033018728345882 (-10012736834357967088568907/2669875000000000000000000:ℚ) true)))

private theorem packedTree93OK : packedTree93.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree92 packedTree93

private theorem packedTree94OK : packedTree94.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree91 packedTree94

private theorem packedTree95OK : packedTree95.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree91OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2530619546714774353950389080071018972112610521153317607478522873626291660169958736472439018412587334816312248236216980293565419080329932853263972159177572886186948902060697984163854661328012887893539912207437261799826278550822668032307797044121879 (-1541612804833591093365533/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1470205732392518320907612702694651108655223084170356462694145509647598048328530566422222435924985873798232532188270869172098253805239407776722511284207122384090736826065584147018071673793712323768868272586750734908146137813205971995141977691345175 (-40124260429575060227173723/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2530073420704562372738752420930947339570860284626083288566665944758340531091331818394461521714048580866424113453032313311576243074377891760426697049564399973284951199710499333403157645928559801891358745114333882392373329918726144713823369946042647 (-19962686048565298900989171/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1613715963222733289515154705599544218646396328561285744738967396163310271735046244863934843808404769820744009645862792058943799904622150857898540087911471127071549755615193135839067559025465783977539716311703098179968051157485223336988011019051287 (-10014627584923657568623271/2669875000000000000000000:ℚ) true)))

private theorem packedTree96OK : packedTree96.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1512220891334094449316548270906926091501332510545522565794381830311181940336618820721101937056539167211126042010990013684472947455917371848758319121410282184529987944074210532602717607004749818775843663922008985102020815607201428403025450640351513 (-10018635088391763869503971/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152776780694331886525231161818876765843019522777224920111331466581026590818786667261223265652136876665082331994972881200312678165353592445816053031778204454855761954209360066495807371398634533050498619936508964597319172681803800321667425658679577 (-9981353049738957931308963/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1253684337998799239587358938461020979587598859806862126216076050466111064072987462541209720991351596800231759207924489088164668099101093569909456388915841826081863506945305525310929676693063488110383064557520297522925520427143009097560914989396249 (-40027424652612049139835583/10679500000000000000000000:ℚ) true))

private theorem packedTree97OK : packedTree97.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree96 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2275800802129779801199020068871334588538325193350927565389343461362533005664430114225506972031556722438114449707675486912541635804587451295961244305433993076481396903245298562978106829431957088850552977847721463806153953476952601988633937883386135 (-20073277056314175244786133/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1484138548550020805662176256337948206912745827962819237374495762940613021230404887243924474012253882071938873119816782324600887463215058665033643824451146485562068108427786192603710814925824320870871476941435299102384901052180833262017511858282775 (-20095191023831758460965829/5339750000000000000000000:ℚ) true))

private theorem packedTree99OK : packedTree99.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree100 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1653276329116548566090377549287640097399521468225906706596015778014205532509502934202132619150210768300799315744829196107739204175315210384548701613224898130693431817877952371355513311024003211604464072382216348899957387366991152622752841639121177 (-40228294984729470912978141/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1678370776308338613013649676910939169087972554447252584186770916610682034223299282567275166266273858410994999570758341688524478746013297185672867673635942959795494655123394559387101944169292407724282165417038039580599235576720220794017536110227737 (-40136228876483553311217743/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1038210837701365914011074176769110019285560043054648944674340929561066034041169403206939253287884216232369259309709031039501402112985195601345499979975726405753288230072167191604262107219502149917855379855397814482083115842759092925683364887298329 (-1254709652852149461955367/333734375000000000000000:ℚ) true))

private theorem packedTree100OK : packedTree100.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree99 packedTree100

private theorem packedTree101OK : packedTree101.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree98 packedTree101

private theorem packedTree102OK : packedTree102.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree98OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1030769489875860318028713658690672546373034360895030976005857619808275668750979692840678611378996314471717389337187727045125403913545723695338377234136697249207889343003659048239415718034829533459840784073428363937943709620517896191221858468835458 (-39956914125416835518743509/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 768155133151682675177861418757443733370330934158637774938222835842029699809183499964375649628642219745346084828061661630964636662676669806788941562775693171957340986732945965719422726458560622494596128189916374298141274029077859421926521075859738 (-1601688286490002124299161/427180000000000000000000:ℚ) true))

private theorem packedTree103OK : packedTree103.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1001813454872559730035172657877395646336522185846662456049650741366977266213872825151170939142335871891337313280730537885712859598530355717725177070546148797751089988650122554074263483447603861690252065153218252979992730188065826215048212087689345 (-8033724953109468067782877/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 957503795698925776989684194741172620144153707726637106128178433423697693958435801671865021384006967383015142528277026828220397649034853861669420043317152684078045974459011408468309624859099539556811665840423705708499614329065059623914003027243290 (-2010216233088346081567887/533975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 468750084934884321353942166206108207928505488859579029086574154759926923268325531519433947970565279569912773505028232383963545715911350529316389643696400478799667567521273632531926288549531206822217871779101359408008305607530174000417218504130842 (-19937122137836165889283989/5339750000000000000000000:ℚ) true)))

private theorem packedTree104OK : packedTree104.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree105 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree103 packedTree104

private theorem packedTree105OK : packedTree105.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree103OK,packedTree104OK⟩

private def packedTree106 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree102 packedTree105

private theorem packedTree106OK : packedTree106.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree95 packedTree106

private theorem packedTree107OK : packedTree107.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2836387964455050196347209130462341363654840947664950138038314977115521493245970127249007769067485058356014610186560840722755077988782764427696988348506033149823283499624498062090002210862392221063230311735843650772436690798176626668754787226710284 (-8030276962127023964755543/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3243601209553336171087139430208743315260327894710411227739590082846265635482242101729420100640840326102457996571214822149495070301548181317739527838421767659727982736582639264575182635218384594942296416396434952834351128860389373720169781584343169 (-9974315131950493645393127/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996490246854917837634059440393868762332459329028430795260841124063232509922956634110835003463429833326894589027945887577626632637962501695010034037303163772008540417101992196607314392574932457981683718350210766442132249637603250446527551023141132 (-40226307685641330950230523/10679500000000000000000000:ℚ) true)))

private theorem packedTree108OK : packedTree108.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree109 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2526144110871468653747485477297185101057450682403699197508917799410481239965154072353639886184249732776482242531896096277399693101264883335330452811899196407165426990176530171653973192631967848068799419067829079801759720564161668273832404760727821 (-795746936900691692923/213590000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2411280034701944246056660123420680530509716892571391411698565195327263489479739681375073676531081764522455340778932559138795585534048766789947298831637206533012166645279164913298915983197160587240900040080805060862762972375079771357133210912968985 (-19988173375336894411637363/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343301086186891416908686431694744487470815102570832623881408647606662456169691742280974343934166607218208616843715014593582177822489645795962238110346293498039751834259720342966769273131240147046642006253200853523864143780339070493227595657412890 (-802363667406301742253/213590000000000000000:ℚ) true)))

private theorem packedTree109OK : packedTree109.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree110 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree108 packedTree109

private theorem packedTree110OK : packedTree110.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree108OK,packedTree109OK⟩

private def packedTree111 : ClippedChartTree 1022 31 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2004438948159193342456279848311125790234824744093738451631529124608239097341442470575523528494728529300411385751241093262511880871713223140443326855073622363268961560639503301838533513114601801535721861322735583682717055379897622360820185446035735 (-8036840853471160050726541/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313823160168942795566530953561705595306570105459946975759917658924345743118990890077011748640277050447982183719767677482922156293010380294417266740590071004086429007992984362194653610013869989259908233868509325533326274933844275473042363941781634 (-7887559679336600940966447/2135900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479913475811124782202143905541714899513986702117786407040553984569503813839006480099296686951663870702030763537192328774774046020555640934314480739656812004261760739962290010936208454359514617597574438382229313876939517820013847058627393905611021 (-19986298515788159918689267/5339750000000000000000000:ℚ) true))

private theorem packedTree111OK : packedTree111.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree112 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2340462986496965381068102553359591954396134899360697865709408260528021840251365027248087255300470619651003486983708277757590702054358354533551994987624557736667825050810341519581584394820215666472615027682589367799467173930119668857620454719955223 (-40031209001719230104078177/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776688695601299213661572986279145405759528711213975037830855270160312635898584617057916549243572732883007462852238857132199788936231177846935508930054814458778299761268042273155135973880720421056631193484921974037897091596245514581899867676938519 (-10026601755026990868893503/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1403759619742154899883577867584211418626834429883311490325373495711907824253727544975393879104066709673585934368073240305336248482229848229452888951331506759146321978678652222212569855863999118959744447230684278069005842037024349258107300206473345 (-10018120659636077785615537/2669875000000000000000000:ℚ) true))

private theorem packedTree112OK : packedTree112.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree113 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1431511635342487427331533203992448075026803169357458564258983072629432152975324966966327814989047125075456617618144972060058719719679724753516109175921387201386785376315322454042810050850654531858526877883200250547470471948275117660688472642298137 (-4021235494656117471736669/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342313449992265374935470511541333336379488738740484447732655267989832281276425770145021644829627509974320813118266692933850463364171539681264335239842833557627585983293844541911137461190664749126708756681556499084153550765586006909460870086811929 (-19988501486823107880111619/5339750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1373834352375331611007348263164753745879988023799801360357434587015935782011133947557907103511064103366189671144570386347703879933281697734699799554143107838517657338008885439275979363865640472561787078684540091748621289183572928680071344294691098 (-19964874596326614882147849/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1028142604752482096177066828372736047641339114609947422561704947888188278909702584804472245373826377967176314780152516177837574019496513683402923583654835361845912907374200037897046321279660407172065536788290648851926425927635873235120996603244826 (-1985247466513866830221299/533975000000000000000000:ℚ) true)))

private theorem packedTree113OK : packedTree113.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree114 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree112 packedTree113

private theorem packedTree114OK : packedTree114.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree112OK,packedTree113OK⟩

private def packedTree115 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree111 packedTree114

private theorem packedTree115OK : packedTree115.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree111OK,packedTree114OK⟩

private def packedTree116 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree110 packedTree115

private theorem packedTree116OK : packedTree116.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree110OK,packedTree115OK⟩

private def packedTree117 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree107 packedTree116

private theorem packedTree117OK : packedTree117.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree107OK,packedTree116OK⟩

private def packedTree118 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2738780318933848328527291060110986900753147357276696177065740709617856809244730222110537632880863222860275259032928456209450195909484522523246443376287792813502005053112129246762611977085402225491570963952796708996525347173454264734755400298844289 (-20086823740666161845331309/5339750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2529700793304262611110248109033019548221247764664937522196152164142789694574778227318772338880361057384262296050421592015158218044226241637215195908825522391686686252946991821125731225210932315210919021588961989463983834768077624881185791539114263 (-4989415864815974963899479/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396630120476661970022859693313995741007259229222351196670735402485902539951828221913394306103343949326395761170775284721659600059916887730351666481030006802699173355145885777266506922277113574025895594743364401284044447408065593276162300756037761 (-791710249438425782402169/213590000000000000000000:ℚ) true)))

private theorem packedTree118OK : packedTree118.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree119 : ClippedChartTree 1022 31 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2705447357581715351287563914999077809179607224979705787655598885169283332991144098123350930682282378900274844578544477330986513750718253134268796738265923175655687556523373191856154074282896335373910457098313418560256245295090521875881910209507457 (-9959341973112988483751337/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729209958380713440417619950007155219343822199646508946555336859502182041805967830377721310172951636435235105407154111661800870137722941511568808863096465702717715416902843856704895689639374794814604366169011053341830270466820982817888289112322329 (-8012830768470582912522191/2135900000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2153241654976193637825964844025682102671592141732296127900944418499705376807265556434862170094271279655724472796670770443142259818317901043025166400954579625709370059235240667947688459503611930842032615050773658470686668183885567555597038786281601 (-19988671076841869227321883/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 851805608634542725625050999504607526453277540083809674975515399706932784579889414777816074457283185257450950520504118181405870702551618481514139867956361646045787317342264009049694185115982960179720452111534757331428383892199388594612952210792730 (-1998633971979401909793477/533975000000000000000000:ℚ) true)))

private theorem packedTree119OK : packedTree119.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree120 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 2139064544649292953143358533169898830410725983393368938962771987973119152475321283317549616522679280752834097085474621185468453334870239460171948874983627968692057031369874880346334890611872694680680616207897222161163287536671870372015580794204289 (-160547055630047907503/42718000000000000000:ℚ) true)

private theorem packedTree120OK : packedTree120.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree121 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree119 packedTree120

private theorem packedTree121OK : packedTree121.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree119OK,packedTree120OK⟩

private def packedTree122 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree118 packedTree121

private theorem packedTree122OK : packedTree122.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree118OK,packedTree121OK⟩

private def packedTree123 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2472373659235627394609442514078694233515582186448043793275813352378116385136256270054716295183204352545666160745352529327225054085927854715645129844834630532022802035904323404564856430925390785846010843279035147625985198309031979834439909288935553 (-39787835060557978264628919/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388361261641263817001350185828742935412630847060238725958315420540710301012521208800983463961809184343571947562907061165662300039045378556271157220751453887638212393248952308481532220304290446859312801289209498920183973594664398138774495166197889 (-9880956809541031845654433/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1947081078711531530394813317496250701158344690992060294675114450689809871341909937782593048452242352462302443307387841495560335591553307136475936173956060826937308131180589591965646558205323968280893281277831214904339194039506914667154801465245825 (-39100065236210259949263577/10679500000000000000000000:ℚ) true))

private theorem packedTree123OK : packedTree123.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree124 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1951084778580643013143724880634658701102474756536116546769295946472408362121447794972074548979453006193837123525292457858367679183693697236047486035230613962669819515634482843252014284499687173813264834185011069220916038486969120463418303216115993 (-20054476000137466182797443/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1584354455638664992755249010334280784955080181170405553923154575137817905451020609002440894301396819242567839162774887643922234717057795973862058501598105616365450323273892058971636330152170606750855454844667239876102474520956637936783932939346202 (-40197020846895716527556969/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1487376937481370382001654970261544642335616546134492456739218858587770774712849582161887001200450478752656304573429191320414457814693090403079731146506053636866005015645675249230300760474829040518763555718993770052483033502125746888811575298465921 (-39420788697330815562668691/10679500000000000000000000:ℚ) true))

private theorem packedTree124OK : packedTree124.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree125 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree123 packedTree124

private theorem packedTree125OK : packedTree125.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree123OK,packedTree124OK⟩

private def packedTree126 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree122 packedTree125

private theorem packedTree126OK : packedTree126.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree122OK,packedTree125OK⟩

private def packedTree127 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2243416157455273102241043316516731853171364233754790870924976044781021351789374414008704110205989956308881180486609935761018952211373957708957234066074114669412979096169063953505695410534968452649526714661900544810520774151711525356830300620845185 (-40023698179768181873678919/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2133630243121152379326056994162447802973275691984331492317827414277281022317517700589494611091224695663342231159256935966380603518740769883982099093450406670995740908207747267922908274513313745202217487015505251373163002891406610831296468392325249 (-19834064487864660449543691/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1916719759666501721174117736087132049041756898788341215070299952422450129678605576140363384485791270271806466715110753027481844435913387181789334606625788133022157588900546093801656360872842366109166586680845089611707303479011143301241531391082625 (-19560325775041790592552557/5339750000000000000000000:ℚ) true))

private theorem packedTree127OK : packedTree127.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree128 : ClippedChartTree 1022 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1354930531458117138889722840490740650392303876377182107488336148675473714824693417763864015870348968986436118521714722428713017232750006675208074376465380076344966061343459107663528508470948870278759438630141640870299039549604487195350061288485145 (-1004540224920120227113893/266987500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1765352341751324568001332034563982023362457804811115195185674373876917423079961241793819961239120443576647651037284464151699964142978446270168392066556225841514644474889083112457396231928178856688213529416060538834348872125755326873217787255472409 (-501014943339760733148271/133493750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1265532357768771543088612203418827095370209015401471574296233014019237590239141327624434767029865494909277986328262879908242086446102534435531738375362072901433036688522641642781156571975589713321417366840391212146381145702836460449494900995838233 (-19949003621153267389781197/5339750000000000000000000:ℚ) true)))

private theorem packedTree128OK : packedTree128.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree129 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1352000590288151271736339788709220905743398699489137526416449200531802480723741010047013888337102074114290527208659526068362536034324982036003553462822937745596445033754809050378249140759626071022409946882409552150926510942492500150240913223147802 (-20031345161431728589773207/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351649567143345066418196488773712431648072667485114808603397284682235087903401016126660384378661319408935258061730693592475269956147625578544941932907741662124569339294005180377380369507467643447196048433529052183899777850356385080409146768892186 (-9923527565232827970350353/2669875000000000000000000:ℚ) true))

private theorem packedTree129OK : packedTree129.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree130 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree128 packedTree129

private theorem packedTree130OK : packedTree130.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree128OK,packedTree129OK⟩

private def packedTree131 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 1483682336546927215249676145218051989781331946737509403013684769240002024513693806540937604202431973859125745328833041086137714740641421827443853241988743963091964915359350900213652805913528908925976673306699622455868261475414891370366456652931201 (-789324115481043765241/213590000000000000000:ℚ) true)

private theorem packedTree131OK : packedTree131.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree132 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree130 packedTree131

private theorem packedTree132OK : packedTree132.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree130OK,packedTree131OK⟩

private def packedTree133 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree127 packedTree132

private theorem packedTree133OK : packedTree133.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree127OK,packedTree132OK⟩

private def packedTree134 : ClippedChartTree 1022 31 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2668919297298183693403255938472877672814960696903137332123713485533312777779935294859537494986516777959353205486855925093412422396556990326041348028502590014252822903741784774773046871772324559814592645828952741506687972815092935775996019711766657 (-1528429590194359604097431/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778946704082495655118188423396587177500239921696047007926271420663472577463261542104765989231242683663837902077228100977839448314847297822742936413040616619466781561717678100017657578724138499309300118423556291869085813566774789300893179744145687 (-7986142016959280929642467/2135900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1860913948718887120385728167382902508695305832024155655694796897252374770386603336857328033421638003616167363657383506150518112784377862978569938048034580620238846307778000327319015024779189289205666153810029344072228338130873312771605149681918081 (-20020925882197123120101967/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2142886697406695742800521861662791801633832942134549311226897458254610724786414442383396350727991403659611438593108314047039902547251076963166305464933218137398370648992732129210573656922003619209219078898131683681770447207445570811089091158130817 (-39660698918940770979365953/10679500000000000000000000:ℚ) true))

private theorem packedTree134OK : packedTree134.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree135 : ClippedChartTree 1022 31 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1905750276844992732090696052505218124661150079842573052065178689490255970180010755741246043279699824773194181349035007311886419548828055348452622859758207312166658229236520407634358134528267233376515854357830370945693274731833274530985378575274265 (-20065351513211886093725431/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355339572468484125961417775547668268892634739633172074412209843874927389110779779240786781854081238968525797058637783578344715938373280290821441801779094837321046531939050013576651282646356530043010214556952211416810278653827245578534839230730522 (-20055718484570938981977949/5339750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1197444507033625412655688325381988010735717901024209423693386134654758046450458681469322811152120820910224901710538825335944407920858559254276933843558455700755566375687796807254662567002208531709082576816697050227943712687070070808814737000911129 (-20018729788043745376249387/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 737613829810827526733725469530417929005986005370302759774012187353774277546378788601587614037769275435399983163143000201516390657672539426978661003075302692694721331158297605713956778785547529311240460467559988975133619642196987539598568991834394 (-317932855471677742184633/85436000000000000000000:ℚ) true)))

private theorem packedTree135OK : packedTree135.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree136 : ClippedChartTree 1022 31 4 :=
  .leaf (decodeClippedLeaf 16 155714599386955980742730115713467754565049628941177795340410210153614473697304334468690767912425694912852336586116578457029261916146582934169971911606450051865945453782642066848695803674959117024733214601991137908631539546389356553798657569157389 (-1254508435183348756655137/333734375000000000000000:ℚ) true)

private theorem packedTree136OK : packedTree136.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree137 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree135 packedTree136

private theorem packedTree137OK : packedTree137.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree135OK,packedTree136OK⟩

private def packedTree138 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree134 packedTree137

private theorem packedTree138OK : packedTree138.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree134OK,packedTree137OK⟩

private def packedTree139 : ClippedChartTree 1022 31 4 :=
  .split 1 true packedTree133 packedTree138

private theorem packedTree139OK : packedTree139.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree133OK,packedTree138OK⟩

private def packedTree140 : ClippedChartTree 1022 31 4 :=
  .split 1 false packedTree126 packedTree139

private theorem packedTree140OK : packedTree140.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree126OK,packedTree139OK⟩

private def packedTree141 : ClippedChartTree 1022 31 4 :=
  .split 2 true packedTree117 packedTree140

private theorem packedTree141OK : packedTree141.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree117OK,packedTree140OK⟩

private def packedTree142 : ClippedChartTree 1022 31 4 :=
  .split 0 true packedTree88 packedTree141

private theorem packedTree142OK : packedTree142.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree141OK⟩

private def packedTree143 : ClippedChartTree 1022 31 4 :=
  .split 2 false packedTree53 packedTree142

private theorem packedTree143OK : packedTree143.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree142OK⟩

private def packedTree144 : ClippedChartTree 1022 31 4 :=
  .split 0 false packedTree32 packedTree143

private theorem packedTree144OK : packedTree144.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree143OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree144 from rfl]
  exact packedTree144OK

private theorem numeric310Signed330TailsG0S1Grouped4Support16 (p : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(19883/6400 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(6201/2000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (6201/2000:ℚ) (19883/6400:ℚ) (19883/13483:ℚ) supportGrid310SharedP19883D6400N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP19883D6400N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S1Grouped4Support16 (p K : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(19883/6400 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((25723389271/10679500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((7226999213/6407700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2501040854989/2000000000000 : ℝ) := by
    change (1:ℝ)+(((501040854989/2000000000000:ℚ):ℚ):ℝ)=(2501040854989/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14252310062481/10000000000000 : ℝ) := by
    change (1:ℝ)+(((501040854989/2000000000000:ℚ):ℚ):ℝ)+(((109194111721/625000000000:ℚ):ℚ):ℝ)=(14252310062481/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (6201/2000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2501040854989/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(6201/2000:ℚ)) ⟨2501040854989, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14252310062481/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(6201/2000:ℚ)) ⟨14252310062481, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(19883/6400 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((7226999213/6407700000:ℚ):ℝ) ((25723389271/10679500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S1Grouped4Support16

#print axioms solution
