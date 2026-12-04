-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:04:48.604253+00:00
-- url     : https://prove2.me/submissions/a1bef874-1baf-4380-afdf-18c861783bdb

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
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

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

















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
private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)





end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure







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

private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]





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


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
private theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
private theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl




















end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate








end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000


private theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

private theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

private theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]








end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem signedNormPower_strictMono {p : ℝ} (hp : 2<p) :
    StrictMono (signedNormPower p) := by
  intro x y hxy
  have exponent : 0<p-1 := by linarith only [hp]
  by_cases hx : 0≤x
  · rw [signedNormPower_of_nonneg hp hx,signedNormPower_of_nonneg hp (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy exponent
  · by_cases hy : y≤0
    · rw [signedNormPower_of_nonpos hp (hxy.le.trans hy),signedNormPower_of_nonpos hp hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) exponent)
    · have hx' := lt_of_not_ge hx
      have hy' := lt_of_not_ge hy
      rw [signedNormPower_of_nonpos hp hx'.le,signedNormPower_of_nonneg hp hy'.le]
      exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _)).trans
        (Real.rpow_pos_of_pos hy' _)

noncomputable def signedColumnGap (p a s : ℝ) : ℝ :=
  |a+s|^p-|s-a|^p

private theorem signedColumnGap_strictMono {p a : ℝ} (hp : 2<p) (ha : 0<a) :
    StrictMono (signedColumnGap p a) := by
  have hp₁ : 1<p := by linarith only [hp]
  apply strictMono_of_hasDerivAt_pos (f' := fun s => p*(signedNormPower p (a+s)-signedNormPower p (s-a)))
  · intro s
    have h₁ : HasDerivAt (fun x : ℝ => |a+x|^p) (p*signedNormPower p (a+s)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (a+s) hp₁).comp s ((hasDerivAt_id s).const_add a)
    have h₂ : HasDerivAt (fun x : ℝ => |x-a|^p) (p*signedNormPower p (s-a)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (s-a) hp₁).comp s ((hasDerivAt_id s).sub_const a)
    have hEq : signedColumnGap p a = (fun x : ℝ => |a+x|^p)-(fun x : ℝ => |x-a|^p) := by
      funext x
      rfl
    rw [hEq,mul_sub]
    exact h₁.sub h₂
  · intro s
    have hx := signedNormPower_strictMono hp (show s-a<a+s by linarith only [ha])
    exact mul_pos (by linarith only [hp]) (sub_pos.mpr hx)

/-- The minority flip exchanges a strictly larger power at the total, and a bounded power at the partner. -/
private theorem signedColumnGap_swap_bounds {p a b c : ℝ} (hp : 2<p) (ha : 0<a)
    (hb : 0≤b) (hc : 0≤c) (hbc : 0<b+c) :
    let δ := signedColumnGap p (a/2) ((b+c)/2)
    let ε := signedColumnGap p (a/2) (|b-c|/2)
    0<δ ∧ 0≤ε ∧ ε≤δ := by
  have mono := signedColumnGap_strictMono hp (show 0<a/2 by positivity)
  have zero : signedColumnGap p (a/2) 0=0 := by
    simp [signedColumnGap]
  have hb' : |b-c|/2≤(b+c)/2 := by
    have H : |b-c|≤b+c := abs_le.mpr ⟨by linarith only [hb],by linarith only [hc]⟩
    linarith only [H]
  exact ⟨zero ▸ mono (show 0<(b+c)/2 by positivity),
    zero ▸ mono.monotone (show 0≤|b-c|/2 by positivity),mono.monotone hb'⟩

private theorem rpow_root_tangent {p n u : ℝ} (hp : 1<p) (hn : 0<n) (hu : 0≤n^p+u) :
    (n^p+u)^(1/p:ℝ)≤n+(1/p)*n^(1-p)*u := by
  have hP : 0<p := zero_lt_one.trans hp
  have hN := Real.rpow_pos_of_pos hn p
  have hs : -1≤u/n^p := (le_div_iff₀ hN).mpr (by linarith only [hu])
  have he : n^p+u=n^p*(1+u/n^p) := by field_simp [hN.ne']
  have hRoot : (n^p)^(1/p:ℝ)=n := by
    rw [←Real.rpow_mul hn.le]
    have c : p*(1/p)=1 := by field_simp [hP.ne']
    rw [c,Real.rpow_one]
  have hBern := rpow_one_add_le_one_add_mul_self hs (one_div_nonneg.mpr hP.le)
    ((div_le_iff₀ hP).mpr (by linarith only [hp]))
  rw [he,Real.mul_rpow hN.le (by linarith only [hs]),hRoot,Real.rpow_sub hn 1 p,Real.rpow_one]
  calc
    _ ≤ n*(1+(1/p)*(u/n^p)) := mul_le_mul_of_nonneg_left hBern hn.le
    _ = _ := by ring

/-- A minimum under a single minority sign flip supplies the receiving row's reciprocal norm cut. -/
private theorem mixed_receiver_inverse_power {p C T I J H δ ε : ℝ} (hp : 1<p) (hC : 1<C)
    (hT : 0<T) (hI : 0<I) (hJ : 0<J) (hH : 0<H) (hIT : I≤T)
    (hδ : 0<δ) (hε : 0≤ε) (hεδ : ε≤δ)
    (hI' : 0≤I^p-δ) (hH' : 0≤H^p-ε)
    (hFlip : C*(I+J+H)+T≤
      C*((I^p-δ)^(1/p:ℝ)+(J^p+ε)^(1/p:ℝ)+(H^p-ε)^(1/p:ℝ))+(T^p+δ)^(1/p:ℝ)) :
    H^(1-p)+((C-1)/C)*I^(1-p)≤J^(1-p) := by
  have cPos := zero_lt_one.trans hC
  have pPos := zero_lt_one.trans hp
  have e := rpow_root_tangent hp hI (show 0≤I^p+(-δ) by simpa only [←sub_eq_add_neg] using hI')
  rw [←sub_eq_add_neg] at e
  have f := rpow_root_tangent hp hJ (add_nonneg (Real.rpow_nonneg hJ.le _) hε)
  have g := rpow_root_tangent hp hH (show 0≤H^p+(-ε) by simpa only [←sub_eq_add_neg] using hH')
  rw [←sub_eq_add_neg] at g
  have t := rpow_root_tangent hp hT (add_nonneg (Real.rpow_nonneg hT.le _) hδ.le)
  have combined := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e f) g) cPos.le) t
  have drop := hFlip.trans combined
  have hChange : 0≤(1/p)*((T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε) := by
    linarith only [drop]
  have hChange' : 0≤(T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε :=
    nonneg_of_mul_nonneg_right hChange (one_div_pos.mpr pPos)
  have hIT' : T^(1-p)≤I^(1-p) := Real.rpow_le_rpow_of_nonpos hI hIT (by linarith only [hp])
  have lower : (C-1)*I^(1-p)*δ≤C*(J^(1-p)-H^(1-p))*ε := by
    have h := mul_le_mul_of_nonneg_right hIT' hδ.le
    linarith only [h,hChange']
  have hLeft : 0<(C-1)*I^(1-p)*δ :=
    mul_pos (mul_pos (sub_pos.mpr hC) (Real.rpow_pos_of_pos hI _)) hδ
  have hDiff : 0≤C*(J^(1-p)-H^(1-p)) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le hε)) (hLeft.trans_le lower)
  have e' := mul_le_mul_of_nonneg_left hεδ hDiff
  have target := le_of_mul_le_mul_right (lower.trans e') hδ
  have result : ((C-1)/C)*I^(1-p)≤J^(1-p)-H^(1-p) := by
    apply le_of_mul_le_mul_left ?_ cPos
    calc
      _ = (C-1)*I^(1-p) := by field_simp [cPos.ne']
      _ ≤ _ := target
  linarith only [result]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000










private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

private theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))





end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring





end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1



end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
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










end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem smallRow310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} (i : Fin 3)
    (h : (19/500:ℝ)*lpNorm p (pair X i)≤lpNorm p (X i)) :
    (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
  exact sub_nonpos.mpr h


private theorem receiver310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} {a b : ℚ}
    (receiver larger minority : Fin 3)
    (h : lpNorm p (X receiver)≤(a:ℝ)*lpNorm p (X larger)+(b:ℝ)*lpNorm p (X minority)) :
    (receiver310Rule a b receiver larger minority).eval (chartPoint p X)≤
      (receiver310Rule a b receiver larger minority).bound := by
  simp only [receiver310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,Rat.cast_zero]
  linarith only [h]


private theorem smallRow310Rule.zero_lt_from_cut {p K : ℝ}
    (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤(401523/500000)*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hFail : hlawkaDeficit p K x y z<0)
    (cut : SmallRowCutAt p K) :
    (19/500:ℝ)*lpNorm p (y+z)<lpNorm p x := by
  by_contra! h
  exact (not_lt_of_ge (cut x y z hPair hyMax hzMax hCap h).le) hFail

private theorem smallRow310Rule.sound_of_cut {p K : ℝ} {X : Matrix3}
    (hPair : ∀ i,pair X i≠0) (hMaximum : ∀ i,lpNorm p (X i)≤lpNorm p (total X))
    (hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)))
    (hFail : tripleDeficit p K X<0)
    (cut : SmallRowCutAt p K)
    (i : Fin 3) : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  apply smallRow310Rule.sound_of_norm_compare
  have normCompare (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
      (s : x+y+z=total X) (hY : lpNorm p y≤lpNorm p (total X)) (hZ : lpNorm p z≤lpNorm p (total X))
      (hNorm : lpNorm p x+lpNorm p y+lpNorm p z=∑ i,lpNorm p (X i))
      (hDel : hlawkaDeficit p K x y z=tripleDeficit p K X) :
      (19/500:ℝ)*lpNorm p (y+z)≤lpNorm p x :=
    (smallRow310Rule.zero_lt_from_cut x y z hPair
      (by rwa [s]) (by rwa [s]) (by rwa [s,hNorm]) (by rwa [hDel]) cut).le
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases iCases with rfl | rfl | rfl
  · rw [pair0]
    exact normCompare (X 0) (X 1) (X 2) (by simpa only [pair0] using hPair 0)
      (total_eq X).symm (hMaximum 1) (hMaximum 2) (by rw [Fin.sum_univ_three]) rfl
  · rw [pair1]
    exact normCompare (X 1) (X 0) (X 2) (by simpa only [pair1] using hPair 1)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 2) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])
  · rw [pair2]
    exact normCompare (X 2) (X 0) (X 1) (by simpa only [pair2] using hPair 2)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 1) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem inv_weighted_mean {A B x y : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    1/(A*x+B*y)≤A*(1/x)+B*(1/y) := by
  have hz : 0<A*x+B*y := by
    rcases lt_or_eq_of_le hA with hA' | hA'
    · exact add_pos_of_pos_of_nonneg (mul_pos hA' hx) (mul_nonneg hB hy.le)
    · have hB' : 0<B := by linarith only [hAB,hA']
      exact add_pos_of_nonneg_of_pos (mul_nonneg hA hx.le) (mul_pos hB' hy)
  have numerator : x*y≤(A*y+B*x)*(A*x+B*y) := by
    have eq : (A*y+B*x)*(A*x+B*y)=x*y*(A+B)^2+A*B*(x-y)^2 := by ring
    rw [eq,hAB]
    nlinarith only [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (x-y))]
  apply (div_le_iff₀ hz).mpr
  calc
    _ = (x*y)/(x*y) := (div_self (mul_ne_zero hx.ne' hy.ne')).symm
    _ ≤ ((A*y+B*x)*(A*x+B*y))/(x*y) := div_le_div_of_nonneg_right numerator (mul_nonneg hx.le hy.le)
    _ = _ := by field_simp [hx.ne',hy.ne']

private theorem inverse_power_weighted_mean {p A B x y : ℝ}
    (hp : 2<p) (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    (A*x+B*y)^(1-p)≤A*x^(1-p)+B*y^(1-p) := by
  have hn : 0≤p-1 := by linarith only [hp]
  have hZ : 0≤A*x+B*y := add_nonneg (mul_nonneg hA hx.le) (mul_nonneg hB hy.le)
  have h1 := Real.rpow_le_rpow (one_div_nonneg.mpr hZ) (inv_weighted_mean hA hB hAB hx hy) hn
  have h2 := (convexOn_rpow (show 1≤p-1 by linarith only [hp])).2
    (show 1/x∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hx.le)
    (show 1/y∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hy.le) hA hB hAB
  simp only [smul_eq_mul] at h2
  have pow (z : ℝ) (hz : 0≤z) : (1/z)^(p-1)=z^(1-p) := by
    rw [one_div,←Real.rpow_neg_one,←Real.rpow_mul hz]
    congr 1
    ring
  simpa only [pow _ hZ,pow _ hx.le,pow _ hy.le] using h1.trans h2

/-- Three rational anchors in this family yield the affine receiver rows used in the replay. -/
private theorem mixed_receiver_affine {p c t x y j : ℝ} (hp : 2<p) (hc : 0≤c)
    (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+c*y^(1-p)≤j^(1-p)) :
    j≤(x+c*t^p*y)/(1+c*t^(p-1))^(1+1/(p-1):ℝ) := by
  let D := 1+c*t^(p-1)
  let A := 1/D
  let B := (c*t^(p-1))/D
  let M := A*x+B*(t*y)
  have hD : 0<D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.rpow_nonneg ht.le _))
  have hA : 0<A := one_div_pos.mpr hD
  have hB : 0≤B := div_nonneg (mul_nonneg hc (Real.rpow_nonneg ht.le _)) hD.le
  have hAB : A+B=1 := by dsimp [A,B]; rw [←add_div]; exact div_self hD.ne'
  have hM : 0<M := add_pos_of_pos_of_nonneg (mul_pos hA hx) (mul_nonneg hB (mul_nonneg ht.le hy.le))
  have hMean := inverse_power_weighted_mean hp hA.le hB hAB hx (mul_pos ht hy)
  have cut : A*x^(1-p)+B*(t*y)^(1-p)=(x^(1-p)+c*y^(1-p))/D := by
    dsimp [A,B]
    rw [Real.mul_rpow ht.le hy.le,show 1-p= -(p-1) by ring,Real.rpow_neg ht.le]
    field_simp [hD.ne',(Real.rpow_pos_of_pos ht (p-1)).ne']
  rw [cut] at hMean
  have hPow : D*M^(1-p)≤j^(1-p) := by
    rw [mul_comm D]
    exact ((le_div_iff₀ hD).mp hMean).trans hRec
  have hDivPower : (M/D^(1/(p-1):ℝ))^(1-p)=D*M^(1-p) := by
    rw [Real.div_rpow hM.le (Real.rpow_nonneg hD.le _),←Real.rpow_mul hD.le]
    have exp : (1/(p-1:ℝ))*(1-p)= -1 := by
      field_simp [show p-1≠0 by linarith only [hp]]
      ring
    rw [exp,Real.rpow_neg_one]
    field_simp [hD.ne']
  have result := (Real.rpow_le_rpow_iff_of_neg
    (div_pos hM (Real.rpow_pos_of_pos hD _)) hj (show 1-p<0 by linarith only [hp])).mp
      (hDivPower.trans_le hPow)
  have mean : M=(x+c*t^p*y)/D := by
    have hT : t^(p-1)*t=t^p := by
      rw [←Real.rpow_add_one ht.ne']
      congr 1
      ring
    dsimp [M,A,B]
    field_simp [hD.ne']
    linear_combination c*y*hT
  have denominator : M/D^(1/(p-1):ℝ)=(x+c*t^p*y)/D^(1+1/(p-1):ℝ) := by
    rw [mean,Real.rpow_add hD,Real.rpow_one,div_div]
  rwa [denominator] at result


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 3000000

private noncomputable def flipMinorityEntry (P : PairSignMatrix) (d : Fin 3) : PairSignMatrix :=
  fun i j => if i=0 ∧ j=d then -P i j else P i j

private theorem flipMinorityEntry_sameAbs (P : PairSignMatrix) (d : Fin 3) :
    pairOrbitSameAbs (flipMinorityEntry P d) P := by
  intro i j
  by_cases h : i=0 ∧ j=d <;> simp [flipMinorityEntry,h]

private theorem powerSum_oneColumn {p : ℝ} {u v : Fin 3 → ℝ} (d : Fin 3)
    (hRest : ∀ j, j≠d → u j=v j) :
    powerSum p u=powerSum p v+(|u d|^p-|v d|^p) := by
  let indices : Finset (Fin 3) := Finset.univ.erase d
  have sumSame : (∑ j ∈ indices,|u j|^p)=(∑ j ∈ indices,|v j|^p) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRest j (Finset.mem_erase.mp hj).1]
  have first := Finset.sum_erase_add Finset.univ (fun j => |u j|^p) (Finset.mem_univ d)
  have second := Finset.sum_erase_add Finset.univ (fun j => |v j|^p) (Finset.mem_univ d)
  change (∑ j ∈ indices, |u j|^p)+|u d|^p=powerSum p u at first
  change (∑ j ∈ indices, |v j|^p)+|v d|^p=powerSum p v at second
  linarith only [first,second,sumSame]

private theorem norm_eq_of_powerSum_change {p : ℝ} (hp : 0<p) {u v : Fin 3 → ℝ} {d : ℝ}
    (h : powerSum p u=powerSum p v+d) : lpNorm p u=(lpNorm p v^p+d)^(1/p:ℝ) := by
  have he := congrArg (fun z : ℝ => z^(1/p:ℝ)) h
  simp only [powerSum_eq_lpNorm_rpow hp] at he
  rw [←Real.rpow_mul (lpNorm_nonneg p u),show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one] at he
  exact he

/-- At an orbit minimum, an actual mixed column gives the receiver inequality for its smaller partner. -/
private theorem mixed_column_receiver_at_zero {p C a b c : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (d : Fin 3) (h₀ : P 0 d= -a) (h₁ : P 1 d=b) (h₂ : P 2 d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P 2)^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P 0)^(1-p)≤
      lpNorm p (pairOrbitRow P 1)^(1-p) := by
  let Q := flipMinorityEntry P d
  let δ := signedColumnGap p (a/2) ((b+c)/2)
  let ε := signedColumnGap p (a/2) ((c-b)/2)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have gaps : 0<δ ∧ 0≤ε ∧ ε≤δ := by
    have h := signedColumnGap_swap_bounds hp ha hb (hb.trans hbc) hActive
    have he : |b-c|=c-b := by rw [abs_of_nonpos (sub_nonpos.mpr hbc)]; ring
    simpa only [δ,ε,he] using h
  have restT (j : Fin 3) (hj : j≠d) : pairOrbitTotal Q j=pairOrbitTotal P j := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,hj,smul_eq_mul]
  have restR (i j : Fin 3) (hj : j≠d) : pairOrbitRow Q i j=pairOrbitRow P i j := by
    simp [pairOrbitRow,restT j hj,Q,flipMinorityEntry,hj]
  have totalQ : pairOrbitTotal Q d=(a+b+c)/2 := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have totalP : pairOrbitTotal P d=(-a+b+c)/2 := by
    simp [pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have hT : powerSum p (pairOrbitTotal Q)=powerSum p (pairOrbitTotal P)+δ := by
    rw [powerSum_oneColumn d restT,totalQ,totalP]
    unfold δ signedColumnGap
    rw [show (a+b+c)/2=a/2+(b+c)/2 by ring,show (-a+b+c)/2=(b+c)/2-a/2 by ring]
  have change0 : powerSum p (pairOrbitRow Q 0)=powerSum p (pairOrbitRow P 0)+(-δ) := by
    rw [powerSum_oneColumn d (restR 0)]
    have q0 : Q 0 d=a := by simp [Q,flipMinorityEntry,h₀]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q0,h₀,δ,signedColumnGap]
    have eq₁ : (a+b+c)/2-a=(b+c)/2-a/2 := by ring
    have eq₂ : (-a+b+c)/2-(-a)=a/2+(b+c)/2 := by ring
    rw [eq₁,eq₂]
    ring
  have change1 : powerSum p (pairOrbitRow Q 1)=powerSum p (pairOrbitRow P 1)+ε := by
    rw [powerSum_oneColumn d (restR 1)]
    have q1 : Q 1 d=b := by simp [Q,flipMinorityEntry,h₁]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q1,h₁,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-b=a/2+(c-b)/2 := by ring
    have eq₂ : (-a+b+c)/2-b=(c-b)/2-a/2 := by ring
    rw [eq₁,eq₂]
  have change2 : powerSum p (pairOrbitRow Q 2)=powerSum p (pairOrbitRow P 2)+(-ε) := by
    rw [powerSum_oneColumn d (restR 2)]
    have q2 : Q 2 d=c := by simp [Q,flipMinorityEntry,h₂]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q2,h₂,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-c= -((c-b)/2-a/2) := by ring
    have eq₂ : (-a+b+c)/2-c= -(a/2+(c-b)/2) := by ring
    rw [eq₁,eq₂,abs_neg,abs_neg]
    ring
  have firstNonneg : 0≤lpNorm p (pairOrbitRow P 0)^p-δ := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change0]
    exact powerSum_nonneg _ _
  have lastNonneg : 0≤lpNorm p (pairOrbitRow P 2)^p-ε := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change2]
    exact powerSum_nonneg _ _
  have hCost := minimal Q (flipMinorityEntry_sameAbs P d)
  unfold pairOrbitCost at hCost
  rw [norm_eq_of_powerSum_change hp₀ hT,norm_eq_of_powerSum_change hp₀ change0,
    norm_eq_of_powerSum_change hp₀ change1,norm_eq_of_powerSum_change hp₀ change2,
    ←sub_eq_add_neg,←sub_eq_add_neg] at hCost
  exact mixed_receiver_inverse_power hp₁ hC hTotal (hRows 0) (hRows 1) (hRows 2)
    (pair_orbit_minimum_total_largest hC minimal 0) gaps.1 gaps.2.1 gaps.2.2
    firstNonneg lastNonneg hCost


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2800000

private theorem three_sum_perm {α : Type*} [AddCommMonoid α] (e : Equiv.Perm (Fin 3))
    (u : Fin 3 → α) : u (e 0)+u (e 1)+u (e 2)=u 0+u 1+u 2 := by
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp e u

private theorem pairOrbitTotal_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitTotal (P ∘ e)=pairOrbitTotal P := by
  unfold pairOrbitTotal
  exact congrArg (fun x : Fin 3 → ℝ => (1/2:ℝ) • x) (three_sum_perm e P)

private theorem pairOrbitRow_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    pairOrbitRow (P ∘ e) i=pairOrbitRow P (e i) := by
  simp only [pairOrbitRow,pairOrbitTotal_perm,Function.comp_apply]

private theorem pairOrbitCost_perm (p C : ℝ) (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitCost p C (P ∘ e)=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_perm,pairOrbitTotal_perm]
  rw [three_sum_perm e (fun i => lpNorm p (pairOrbitRow P i))]

private theorem pairOrbitMin_perm {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (e : Equiv.Perm (Fin 3)) :
    ∀ Q, pairOrbitSameAbs Q (P ∘ e) → pairOrbitCost p C (P ∘ e)≤pairOrbitCost p C Q := by
  intro Q h
  have before : pairOrbitSameAbs (Q ∘ e.symm) P := by
    intro i j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i) j
  simpa only [pairOrbitCost_perm] using minimal (Q ∘ e.symm) before

private noncomputable def columnReflect (d : Fin 3) (σ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j=d then σ*v j else v j

private theorem columnReflect_abs (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (v : Fin 3 → ℝ) (i : Fin 3) : |columnReflect d σ v i|=|v i| := by
  by_cases h : i=d <;> simp [columnReflect,h,abs_mul,hσ]

private theorem columnReflect_norm (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p : ℝ) (v : Fin 3 → ℝ) : lpNorm p (columnReflect d σ v)=lpNorm p v := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,columnReflect_abs d hσ]

private theorem pairOrbitTotal_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) :
    pairOrbitTotal (fun i => columnReflect d σ (P i))=columnReflect d σ (pairOrbitTotal P) := by
  ext j
  by_cases h : j=d <;> simp [pairOrbitTotal,columnReflect,h,smul_eq_mul] <;> ring

private theorem pairOrbitRow_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) (i : Fin 3) :
    pairOrbitRow (fun j => columnReflect d σ (P j)) i=columnReflect d σ (pairOrbitRow P i) := by
  ext j
  rw [pairOrbitRow]
  change (pairOrbitTotal (fun i => columnReflect d σ (P i))) j-columnReflect d σ (P i) j=
    columnReflect d σ (pairOrbitRow P i) j
  rw [pairOrbitTotal_reflect]
  by_cases h : j=d <;> simp [pairOrbitRow,columnReflect,h] <;> ring

private theorem pairOrbitCost_reflect (P : PairSignMatrix) (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p C : ℝ) : pairOrbitCost p C (fun i => columnReflect d σ (P i))=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_reflect,pairOrbitTotal_reflect,columnReflect_norm d hσ]

private theorem pairOrbitMin_reflect {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (d : Fin 3) {σ : ℝ} (hσ : |σ|=1) :
    ∀ Q, pairOrbitSameAbs Q (fun i => columnReflect d σ (P i)) →
      pairOrbitCost p C (fun i => columnReflect d σ (P i))≤pairOrbitCost p C Q := by
  intro Q h
  have h' : pairOrbitSameAbs Q P := by
    intro i j
    exact (h i j).trans (columnReflect_abs d hσ _ j)
  simpa only [pairOrbitCost_reflect P d hσ] using minimal Q h'

/-- The receiver comparison for row labels and orientation explicitly supplied by a signed chart. -/
private theorem mixed_column_receiver {p C a b c σ : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -a) (h₁ : σ*P (e 1) d=b) (h₂ : σ*P (e 2) d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P (e 2))^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P (e 0))^(1-p)≤
      lpNorm p (pairOrbitRow P (e 1))^(1-p) := by
  let Q : PairSignMatrix := P ∘ e
  let R : PairSignMatrix := fun i => columnReflect d σ (Q i)
  have hMinR := pairOrbitMin_reflect (pairOrbitMin_perm minimal e) d hσ
  have hTotalR : lpNorm p (pairOrbitTotal R)=lpNorm p (pairOrbitTotal P) := by
    simp only [R,pairOrbitTotal_reflect,columnReflect_norm d hσ,Q,pairOrbitTotal_perm]
  have hRowsR (i : Fin 3) : lpNorm p (pairOrbitRow R i)=lpNorm p (pairOrbitRow P (e i)) := by
    simp only [R,pairOrbitRow_reflect,columnReflect_norm d hσ,Q,pairOrbitRow_perm]
  have H := mixed_column_receiver_at_zero hp hC R d
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₀)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₁)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₂)
    ha hb hbc hActive (by rwa [hTotalR]) (fun i => by rw [hRowsR]; exact hRows _) hMinR
  simpa only [hRowsR] using H


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem receiver_coefficient_mono {k K : ℝ} (hk : 1<k) (hK : k≤K) :
    (2*k-2)/(2*k-1)≤(2*K-2)/(2*K-1) := by
  have hk' : 0<2*k-1 := by linarith only [hk]
  have hKK : 0<2*K-1 := by linarith only [hk,hK]
  have eq (x : ℝ) (hx : 2*x-1≠0) : (2*x-2)/(2*x-1)=1-1/(2*x-1) := by
    field_simp [hx]
    ring
  rw [eq k hk'.ne',eq K hKK.ne']
  exact sub_le_sub_left (one_div_le_one_div_of_le hk' (by linarith only [hK])) 1

private def ReceiverSlopeBounds (p c t a b : ℝ) : Prop :=
  1/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ a ∧
  c*t^p/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ b

/-- Rational outward slope bounds transport the strict mixed receiver to one linear comparison. -/
private theorem mixed_receiver_affine_rounded {p c C t a b x y j : ℝ} (hp : 2<p)
    (hc : 0≤c) (hc' : c≤(C-1)/C) (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+((C-1)/C)*y^(1-p)≤j^(1-p)) (hSlopes : ReceiverSlopeBounds p c t a b) :
    j≤a*x+b*y := by
  have hRec' : x^(1-p)+c*y^(1-p)≤j^(1-p) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hy.le _))).trans hRec
  have h := mixed_receiver_affine hp hc ht hx hy hj hRec'
  let D := (1+c*t^(p-1))^(1+1/(p-1):ℝ)
  have split : (x+c*t^p*y)/D=(1/D)*x+(c*t^p/D)*y := by
    rw [add_div]
    ring
  change j≤(x+c*t^p*y)/D at h
  rw [split] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hSlopes.1 hx.le)
    (mul_le_mul_of_nonneg_right hSlopes.2 hy.le))


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The receiver rows are valid at the true orbit coefficient and a weaker certified anchor. -/
private theorem receiver310Rule.sound_of_mixed_orbit {p k k₀ c t σ u v w : ℝ} {a b : ℚ}
    (hp : 2<p) (hk₀ : 1<k₀) (hk : k₀≤k) (ht : 0<t)
    (hc : 0≤c) (hcAnchor : c≤(2*k₀-2)/(2*k₀-1))
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -u) (h₁ : σ*P (e 1) d=v) (h₂ : σ*P (e 2) d=w)
    (hu : 0<u) (hv : 0≤v) (hvw : v≤w) (hActive : 0<v+w)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*k-1) P≤pairOrbitCost p (2*k-1) Q)
    (slope : ReceiverSlopeBounds p c t a b) :
    (receiver310Rule a b (e 1) (e 2) (e 0)).eval (chartPoint p (pairOrbitRow P))≤
      (receiver310Rule a b (e 1) (e 2) (e 0)).bound := by
  have hC : 1<2*k-1 := by linarith only [hk₀,hk]
  have hRec := mixed_column_receiver hp hC P e d hσ h₀ h₁ h₂ hu hv hvw hActive
    hTotal hRows minimal
  have hCoeff : (2*k₀-2)/(2*k₀-1)≤((2*k-1)-1)/(2*k-1) := by
    convert receiver_coefficient_mono hk₀ hk using 1 <;> ring
  exact receiver310Rule.sound_of_norm_compare _ _ _
    (mixed_receiver_affine_rounded hp hc (hcAnchor.trans hCoeff) ht (hRows (e 2)) (hRows (e 0))
      (hRows (e 1)) hRec slope)

/-- Ordering the two majority entries is one exact linear row in the chart replay. -/
private theorem pairOrbit_diff_eq_rows (P : PairSignMatrix) (i j d : Fin 3) :
    P i d-P j d=pairOrbitRow P j d-pairOrbitRow P i d := by
  simp only [pairOrbitRow,Pi.sub_apply]
  ring

private theorem receiver310Order_sound {p σ : ℝ} (P : PairSignMatrix) (i j d : Fin 3)
    (h : σ*P i d≤σ*P j d) (s : ℚ) (hs : (s:ℝ)=σ) :
    (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).eval
      (chartPoint p (pairOrbitRow P))≤
        (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).bound := by
  simp only [asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,Rat.cast_zero,hs]
  have eq := pairOrbit_diff_eq_rows P i j d
  have hdiff : σ*(P i d-P j d)≤0 := by linarith only [h, mul_sub σ (P i d) (P j d)]
  rw [eq,mul_sub] at hdiff
  exact hdiff


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem orbit_chart_cut_facts {p K : ℝ} {θ : ChartParameters}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (P : PairSignMatrix) (chart : ChartFacts θ p (pairOrbitRow P) o s)
    (hk : 1<(θ.k:ℝ)) (hd : 0<(θ.d:ℝ)) (hA : (θ.A:ℝ)≤3*(401523/500000))
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K) :
    (∀ i,0<signedPair (pairOrbitRow P) s i (o i 0)) ∧
    0<lpNorm p (pairOrbitTotal P) ∧ (∀ i,0<lpNorm p (pairOrbitRow P i)) ∧
    ∀ i,(smallRow310Rule i).eval (chartPoint p (pairOrbitRow P))≤(smallRow310Rule i).bound := by
  let X := pairOrbitRow P
  have hp := zero_lt_one.trans_le chart.pOne
  have hBelow : (θ.A:ℝ)<3 := hA.trans_lt (by norm_num)
  have hPairNorm (i : Fin 3) : 0<lpNorm p (pair X i) :=
    raw_pair_positive chart.pOne hk hBelow X chart.chart.raw i
  have hPair (i : Fin 3) : pair X i≠0 := by
    intro zero
    have H := hPairNorm i
    rw [zero,lpNorm_zero hp] at H
    exact (lt_irrefl 0) H
  have hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)) := by
    rw [chart.chart.raw.sum]
    exact chart.chart.raw.total_cap.trans (by linarith only [hA])
  have small := smallRow310Rule.sound_of_cut hPair chart.chart.raw.row_total hCap failure cut
  refine ⟨fun i => (mul_pos hd (hPairNorm i)).trans_le (chart.chart.main i),?_,?_,small⟩
  · rw [←pairOrbit_total_eq]
    exact zero_lt_one.trans_le chart.chart.raw.total_one
  · intro i
    have H := small i
    simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at H
    exact (mul_pos (by norm_num : (0:ℝ)<19/500) (hPairNorm i)).trans_le (sub_nonpos.mp H)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem receiver310Coefficient18 (K : ℝ) (hk : (1754323661/1546900000 : ℝ)≤K) :
    (0:ℝ)≤(101309/500000 : ℝ) ∧ (101309/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (101309/500000 : ℝ)≤(2*(1754323661/1546900000 : ℝ)-2)/(2*(1754323661/1546900000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell18Anchor0 (p : ℝ) (hp : (⟨(499/160:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (101309/500000 : ℝ) (3/4 : ℝ) (8577863/10000000 : ℝ) (354303/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (101309/500000 : ℝ)
  have h2 : (⟨(101309/500000:ℚ), (101309/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101309/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(339/160:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (160/339:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (499/339:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(217052691741/400000000000:ℚ), (1359020664701/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5436082658804)) (right:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5436082658804)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1099469557379/10000000000000:ℚ), (550724098081/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11099469557379/10000000000000:ℚ), (5550724098081/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(11657915905849/10000000000000:ℚ), (2915665935883/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11099469557379/10000000000000:ℚ) (11657915905849,11659604125479)) (right:=powerIntervalFromScaled (5550724098081/5000000000000:ℚ) (11660972195521,11662663743532)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8574370503947/10000000000000:ℚ), (8577862527713/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(127179311567/312500000000:ℚ), (4077061994103/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4077061994103)) (right:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4077061994103)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(412301084017/5000000000000:ℚ), (413043073561/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(176761112677/2500000000000:ℚ), (354302670303/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8577862527713/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(354302670303/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell18Anchor1 (p : ℝ) (hp : (⟨(499/160:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (101309/500000 : ℝ) (1 : ℝ) (7623689/10000000 : ℝ) (1544697/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (101309/500000 : ℝ)
  have h2 : (⟨(101309/500000:ℚ), (101309/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101309/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(339/160:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(8/17:ℚ), (160/339:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(25/17:ℚ), (499/339:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2026179999999/10000000000000:ℚ), (2026180000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12026179999999/10000000000000:ℚ), (12026180000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(655850504533/500000000000:ℚ), (2624074004089/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12026179999999/10000000000000:ℚ) (13117010090660,13120370020442)) (right:=powerIntervalFromScaled (12026180000001/10000000000000:ℚ) (13117010090663,13120370020445)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7621736265377/10000000000000:ℚ), (238240268049/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2026179999999/10000000000000:ℚ), (2026180000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1544300958617/10000000000000:ℚ), (1544696532211/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(238240268049/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1544696532211/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell18Anchor2 (p : ℝ) (hp : (⟨(499/160:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (101309/500000 : ℝ) (4/3 : ℝ) (1568953/2500000 : ℝ) (3124507/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (101309/500000 : ℝ)
  have h2 : (⟨(101309/500000:ℚ), (101309/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101309/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(339/160:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (160/339:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (499/339:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18395599602973/10000000000000:ℚ), (9214352441139/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18395599602973,18428704882278)) (right:=powerIntervalFromScaled (4/3:ℚ) (18395599602973,18428704882278)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(745455920071/2000000000000:ℚ), (1866993662919/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2745455920071/2000000000000:ℚ), (6866993662919/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(7967097304551/5000000000000:ℚ), (15952670889147/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2745455920071/2000000000000:ℚ) (15934194609102,15941203545472)) (right:=powerIntervalFromScaled (6866993662919/5000000000000:ℚ) (15945646097330,15952670889147)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(6268542784771/10000000000000:ℚ), (6275811388853/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24527466137297/10000000000000:ℚ), (3071450813713/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24527466137297,24571606509704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24527466137297,24571606509704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2484853066903/5000000000000:ℚ), (622331220973/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(12461126211/40000000000:ℚ), (3124506691377/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6275811388853/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3124506691377/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩










































end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private def supportWords : Array ℕ := #[928358263049566348569169666406721403046649402057020107132868318428242863343063559795246420947359188298463153417289922583498131464550004479125137111008920235977225051727102774694940100820262986117730430588185840582654422787844727040785655707424218179420985484319940352906046364718072536956784308075832148975482157072252430268720918172643078737524243196690566151879954344736890238409631057386461296916477866047221268,
  864032826032895598558994125335612156387630651940590919161726862768533696157819234457154039665588212066136583888058324529313399311739770186568623220646212953265260691577279619109859687423169415426954338745356274629793702552556066075346853352612361303080038932109522562997984016765619692747533198036376206048770910583203583440134216072463327316225534470998524888004892940639702803698564000833761593858927202778597793,
  885007108483567754604753540802659595293212359005428993963931445900650480225293060999401106804932215592897235736688787623115827027422907819105901541710370332992284335130117259889700815490304816199118356675503998754619443241408366675637865878318830070133701852606779548066159995139621097689586860268189947819443086040948022299028559707133065047929987410050044122480798620972608341988124562562755898137530318396762292,
  913585423052475602722481315875612602148825278361235527937143708812026436428665893480505578488060506850476367239607149176388884381877572120398137266558603354284043823987076273776218846696156250799570487235399809371857921499278069709829472447425717689538196037804667584703130386203614031557692973557270135127252786178750613172018780852149117158247150984015991902368697285006783733277906229604018011348687125307893452,
  447245275186449979153605776286475165735482492604277886996705037217851079610701225554729638725061628861277686896413646870295168733042322955698743295335879378293898572441232619322263224339474335662050176806479979445791877636412734634263684335743747881342589111350839166698535380011880505122207500532449186374306248592148829383518303973497207583241978806767792004137669439987858513717652762522819104325858021161132662,
  968323178526777791492115844953172034892668947695476070574399943237243430032530489311551786464453520386873993503103260072689218892246700398647445207670537004300378645289673184288543202710699542275179996751730676255113401636805797874218365211206823058846543041396101305268842725993910261511439403416252384023509589784754758875139143903424890944936527611924606680124205081618127846771238114647738738660760284419078406,
  1020557667499087321632993943329809561385828260827060935906071367818859288914585314623137878002841562673522024860000465804885374701661919187217387861961780818111412067198120299300038892391435526477214893255975709921292189008590545309018473333308301338412073440860986535711619924517658157567340170743752598825889128490172815854183306850424637198438029404589361085872055746202959049834631576425946668268307932312247988,
  961044589454281529474529531387129498297233372343841213110740373600788540914757606618751281696860748515310344331162548845957167081691902846940780578763529994046375916452223152565863167881371131138552567214079401431977957326996715846957506835622334726271849400893680358777377824359812293727879539086369667689767650040654792681459622634714772261259555701687314221337647184958934052087288420722765515925416489653575158,
  943377774942404261265245839463512447422516200585019634465680641689164413343647410404488867312283347671290938952831275470336862591064223780752328298454448876030952257504693063408254391673331054493734603791148115298032812754919745357223961936971198421642573971748282458541482139831748475017943214356357968411018375037401421765569356929986516350742422835583963632288092848866023251534869431696516555420765658922069114,
  1069646959124382897408604729813398620879826616861889042114693106794114303172806134553656905325312270274797913068164028745405544343233209165870646073494321214061022109974685540540807339429571625329841393217441736377376236031235795230300758437675967920736073454923238675209955223987496557103912224149966765017226412610659197009127397279768181539860216156088460107808931985062252403706840809983211942856556990075764073,
  1040966498570702348383805240515237277566655244589552816302219008542785372057176728737554680763597156627701677756767552513275469342574434445290510627332722956459627964673240097331445042797276271028286192542504841410954759060255254404731161739735985768261779010359223232821265153095214043332387423335839922194384529813532225154128229531998347067144398379612917575477664213453828451800744256015605416337894121536006849,
  379461860695566078947398558942285394942762417539167898682776444282614265255781123484067833805604131013784766784843704153032094878676766304776543007946707535327054678735885848396708587728872118230497598616283430870560706217154100516887578300600392768484089995987552213004964039073409313922191576289581876844928260089874248310990982634640267402988858037492112034868904332114235888176652481320150533809208170798608113,
  1048560416714342293714190068784769289603224447143842547515679794277944993274182816269003465958409294708311098800969554511341747219269114573019838393359287926444456570255582300574732684902404792924156192534419254623869663885952139975519322314082211214519247441412301324952675453650911267454696181913652057141925969894463629440928617825501141585858383092206785809052309912239456576106715280873211548139591589980691956,
  674418453110197881377550796064063899502419986484475880262873160113442761307364230209034551199352458564473322324629667025514889151854897444068112289887128373852977226063075149607501682311880351901973493961345854839525989783850293810988932524995685397683854618383196745712405223699363336431032445632387179296676581724026894060537623613911737052176975899869253009139525565280193026716496610150641422842527883509608643,
  639967560135087423237833301361534270548945731608013148123244317323291292499172562396451284969211850761187409588556525548967848635635601256837099989481987653018846395300606470901701250280162059441800671258400017580998583996555033764426150865195550847592487435140649690686194022172892999556159938366868365855265374996387224665440009215300565708500937163957355733093483194404128512470058640652064401247215908052164602,
  1052133467143950646872229874055046441690543139053659716017157629616062581127543379626805122087564801168911792193436517573748017648139310458312416125654261656999243736258162601243955312914105593281293904255153436096707538872287740336159196460307935004186574319332399555072885182257593074820024908978575015301536380007881123932228771318057145302933923995774092745226688549847618106104098781661982011164140272126874710,
  1144141901538414748397588066013693138837367834880205555719224415622256222034348440316866863442704292021740249435818007786661033199484718654511586121217263121049701424293484871953150526395990836027752130292304125224136615811728739557991717827602634215492860976883869087825714558987019319598375231414547048245226179088852554623699313262285327108926707357190860166163248887609609105399495039196862501884181034023694952,
  1063692833652517676827833255535209499098156761013940208325434067288842991027252123970986765311024343940565467902209398858745501244100996474394046660679319623080195367406889263781399250955442753433684411328018905983072934976824914495343392986629708338148351191527528048731276291014032053234314151492745479165463520056341988094169944294403336218671635303416185029631762241123679945293185232302686148539689602813675229,
  668767866964717141314511913623215348065200609131649880823409256902306071332316463785848716481906908025289162901910079844024816553702299390319018874293001691390660670547709592417344418968310785321919994141058421476063867787745528095724919056303751808983691924611237842411825021592504296989865868882946663212177934369802013704080247184782731566937359126387451978646769884241663059824771837309226580670077909345286240,
  1065687699949124960594818229747115263329174044439864760206098653774522883542609332137801150875780606759184332144745662183214559988746484493473692849603478095648210141898779446357704027870272305998330943551871451629434885364159822581334766150640316901613048637975498063844915129988758959655485040513673159284040367684972348024414740139998354515708024146742399287879715824885834059473948146906904033234070398587356210,
  1114662684015498836659709693574234875875655567917585690709285087440634160495267961963604869693585489498178127807010732550377864749167176066654716432550445475950983910214972264171525283848538509208294152874684616072726147492335138570083262198311047654535695522755751194577775227823033946990351045332113708782797722103350959827517712584370064018014180896793840266716412195114153373652971346363494119840074652803425401,
  1086493422195388379703491748859507615499278099708438592493214648855155813362779532825875825345901745680717221736958185298431251823726199334736787361081726453044907593646887167083541498351491798324855398601546249349785071123582239702772690864580759848656958587240138458766983185739896090758776540311971612961717943597912641092649615753315258744210305190575480854380492435926306642130528203943534354222869028101860342,
  1064113544842450952212583360215437656563731961128176798853140206312266790880008277692787481548356544195069703956451091525581076197042373382144661638444089748845249990645140958414930473849914233424598503975695434227767986330036625460583838734146456316531491138665479514984726532969738302424914621164381472584478132065734732174060674183362223594442842613142426533148534433498618692462541649791150441777744172027514640,
  686946910329489997297821448710388713804947234901751660506326679441613184110257406127284894699134759877232342682170122104415331239631441274217448999144380820449827977348336175551789658824325019937182072663068265704153756926494373199503394525149976156308133924100538110179450083456815845114030571178934575300273666186183844059775675106356278792221127875525350240985770860105298054581628638348191801158567535170496995,
  989758808222603561896306055037286188425483312728097329649621468564795806545292914860667275666259281796627661094241387899838681210457930096356585001991741551521036521879888800309860532225366612779836115908017925670458476563212255963725307776600278962615008930441314337255621033036197998951281990197755280565635591990217443493610718941754919810990214159060819256255084391538535840143409243644638931938926511442622260,
  593498350282853107402816285186926223112241692761699865825828526949968381837578271348634465770148360867301238226280475499508594829944532960819784231731738189794737992923849342945116646083792956186772024760474411883083832538260116713817469869433865471550395818794457147339824532111983200132714677903433680300035496490824754106981465002135082205956372370864588206023937436478238337690599778990658914247471081136736617,
  592870267727834734154435369959831592315637169114728240382172986133796998961081322187309324708320994978854534824150586907723624652069040306879157990351872472493136517090223104791037706903622326237232003518290695680076972534114568029234143648171980622181038540663879927305377965520197288004957248709301891064654163060693103206964876212056710240883645726514215512283395523876234516017501919308362904303869905653495659,
  1191761044832377437020393948025085828703588677626616741950988398467368274319487389291771898002759507897711955512194558061496916420486576862024188638244718327829650676148567405285782862423501108287551649617188333163316290689376108950109659414505789814147229740068008484879993042376441836160451325365059356276062732266429153546926191295124658978847596277132109996947073780689231746590626234524332113970999044220383143,
  658604768193425482192864740640069473630629120482549703737145183084640399842232682196507136119832991838382652188983947730128786226551069189100323650664394140351558550493364742922480464734831265490089623199315079683877550488990669461549795629394180507858408363587329601346773448697630019854092993176732254635099797070671829106823581963473168674185809831485446316845655273908161751052552179205886934078298689560818553,
  928199957297617304350119661697066769114266417492768472341676862413252639207234956322600795139441991728226480025663880091371497602694805484230750751158043389609803679286805194938046702071077871014517072209698253828497367261663579652211282150821415940653620176783575514388512243412760656920310632667749679030958845214591952704030887815938363829392602514009600004651324599730382521614026283583680661200688535790595762,
  614762875522973426892206296094018831290270963488885337799862876088789254686834954270004371412169354470004154099379184169766039024515309164545273598863107029587453238658156186423172321465731268660581672530517118888231304714427226954591730179984624634125672631213725425159417818211974986815924293721015265402689306001970038879926969716362177263820771602311093269459848886908013762741810843034376989219740188723423752,
  1069683888238040262557070277420141600324562278431032329240765414633493334098657130775680496141916610255016274706939356173093217106422739833236009363128250717663060586347500545772762101618103886451696347382362138328840950299006188425012489177027614108992234278737281116023477426643815001743186465467294462599097173686331385976440250759956458016087638926216506939301321445549996194278125444822064440220469250260916790,
  439056621969902959545036537368778058381421121696560691819719388042252460500294894384635683849111169820321822295485385589994257708438517637728490858218527389355599527083456781595560445496107173198940310681179739930570634051907059068826200116064788678030977417204723715827527439069359396724863312094338330999695005803579318255169887218812275644467755540629851095503608433235161646256605075030214243036237166539621018,
  831386624438290733107826967918835473271958888939570145745341787330302441920179834190391883808650828078009792323429317560730263566171670876880865597317266265276932886216964975643589669754331061325164097519244565187607693280458993351350012696322979709199371263994997063256556557451650157888674716826915844062553430485488575631258904512229734432108963723309809849946742728553264843214259775946687775090090491869991319,
  1014485270372172694443579677262115786619608168023903456006812863730060602098174655802775747633807049543597957703841929186284453783175685423797094908553955712138273520540896766934268645465587492651492220005712085041146890595644300969568333897484951694370999759033938121845339901340813332288977187966347557479792081308751689440677067603121955254181520166762082137448693028369278059726414408641007562756274303811673909,
  733966405588098318228481051136756334505738392497889462885689284175135756883150321976445857370738366719527332809603524784427182539729331395805465756332871242504961747928810282577868019152634721654220971683679855577216039578637012586756192604782172504775815212419773157389959570463842214898926397595738205526122267548490273143155264654893612369552152098095241867833403164143022497461033970079090181083463019260566413,
  1086330795839385502773696428897453005590806214502530111503447279061908155705728896295507085463975624216769580488779174692073241017183582275984265338142753433180536599778125262955467622012836812949400280022806978529719494883773820645402279801925738990899522820875774847037040758501226665232630628628945533873338104435322693713272360074386551481672123936301526035688512259009822344308970438731216733404700640516046319,
  1122510279206378651972247061578943322470790648221433550068507061667507915968298973516243746917117562020263286744465645911600321667427026468683223033319902105222088740064848066866744069711505940575204827624392118273864451918911837439416577265346817551612352036733713488861780731400711529306490348359667646040633688217069606756504597974647098545436524410654077378006343890519085302613627965399103033196454794583633565,
  1090125555574630747639502542273914328231378811721268646350175277622045494293268605159842266915733997416065609928267496529421071509949263330280002101034425929600889496386161509252841644215589309235513798134276220132083446373056830597342772434494521419279234804154924452203817017599369056373409195339275273765080824865604677448038664311132286461899741561176050411484423359558136700256423922014233070357576318421580154,
  487729740147343312369504721672304181355381412003485741745550112231709329434249344969334649170181795694141078760699750304750034806639642783849000848749948099771683988495005005629701239671013965870633330486094654253949619167907308163662753948678934432061854035087846493066408466473228895680309570807805938872541643129534071653242936450669272626872002815230995486215665717450968834403188766080977746579041588486066387,
  2595271756327698573574689627766585225604641916280717]

private def model : ClippedChartReplay 128 642 40 7 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(977940849/250000000000:ℚ),(4884646193/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983736813453/5000000000000:ℚ),(1870803867/62500000000:ℚ),(4884646193/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1211548871/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37377626631/1250000000000:ℚ),(-27603276193/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2483827853993/2500000000000:ℚ),(37377626631/1250000000000:ℚ),(9271326959/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491887632081/2500000000000:ℚ),(37377626631/1250000000000:ℚ),(1211548871/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(-226392228013/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2433575633509/2500000000000:ℚ),(155314756459/1250000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(798228381989/1000000000000:ℚ),(2120465407129/5000000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8259661343597/10000000000000:ℚ),(25350077907/62500000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216421563293/5000000000000:ℚ),(25350077907/62500000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(560815580403/2500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8888767990121/10000000000000:ℚ),(151338194053/500000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701797271263/5000000000000:ℚ),(254263052459/500000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030990597181/1250000000000:ℚ),(2120465407129/5000000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8507642970133/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486213838791/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8766181515587/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1734218320569/2000000000000:ℚ),(151338194053/500000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7230412759537/10000000000000:ℚ),(254263052459/500000000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10686984368629/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1516059214141/2000000000000:ℚ),(25350077907/62500000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5759814274221/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(484228746517/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302989402329/10000000000000:ℚ),(254263052459/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8577863/10000000:ℚ),(-354303/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7623689/10000000:ℚ),(-1544697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1568953/2500000:ℚ),(-3124507/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 642 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302322245154688378805967916795104488758161798331503443957171235076127951177709358856149763695819048271526995705116799188132627745488212145235441039707148927804205687447785694545697704938927943523616660647992419203908588599358895889712435502637312 (-1470911032122033986571741/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301359889181048796977974902598552368262278338578892071898122368679572266366766252807081003526416919010719684191749918463375318045090204218273883211787777277322714023320256694457509403555339073174157136405179628979187303656479313248045884893946112 (-735241180307909563269771/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302991442915663003532865596018721138259334986884123257282337323840589086041431563436351602256110437834586788757599125918276431425088804208564628987140439062325582216753694871942122363518778296154667397723516974507665137382071103376606811880546560 (-183901139358783962286789/48340625000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303078022915564542966980782148013440663347988695810561797012076814714028506730111307164979582047496548587258386976971095411858118972730560476748763837491428938644660386478072681829623251744635433116686983633957471195429596041755074557926073602176 (-1471247671358389907901723/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301889996328463269082400836207753511646297854431053333846587211544463648777683297229888267268666096404019256916793066017282972934215077166078191035089218523896552474206974333836541906117854902041447521932565058198594057966189496827480589905637504 (-2941436980254557620375227/773450000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3292437226321120106204985570252029331481126690960221231623685173073627812278952621811803462032765085748355024808825031613128783182191338952095085592014339117411673159542423845091962489458489870578286109926851590723935523422440531965889483735163139 (-1466508076971537442855647/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3293877022546926369946390583139866201396851748715153690507878907084155599042873779957543800995907512215388886037630819673710547983208450456887335332050284499334959592031831229275774338583100159709637455465614145942715647217516465871308855047000322 (-29342987795013047399507073/7734500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301197356329247840773552376818205214382186739897700120734356378846000831802911051691929390355115133445893084444379183145170633600194128124052177371745106199126490433132864738973782170202131477136785260012366733453341316850901466278886575092723842 (-2940819923416759541860749/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301214130553055549616329334028511920353835101264433048453789910685274693321087415020292396318198999320109034671922830185326935373715891093663622606895605309751027244565655557982036758551724303804380708880454524110810071110274464593380453537648770 (-2940834884760904230055221/773450000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288904793581439805435745948959453795610882431555634796863896293822119209651739304160315381119294635476774616950833301076855187025480183717006938633786018012598140386202077886051353141039834806188653266237658155197028327368344536580831301349531908 (-366233663745028307682477/96681250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288187799701385303529541115851642002195148032636059481374292507667566162298512251702802832305351809174356484064646854737076809208807649603941740502894653666545765960214799515769786299837400690149475205970440281614263678125373392917125174396838148 (-2929230638298357487377369/773450000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3300295142720161073492248344795721121730205366067850222793472165361356080458383157491251568884472233633899679193015876751515055965543844781844123371239338552732983029822068142205838151880901442663891020099686872750621514042996838488257038684905733 (-1470008109348985917750843/386725000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293031408919724952345673858186723226033502279350793190163251803140904132109170317648046841499898355229663426581669702759621517334325615875604088655277325291065475684319385039040297206468018196714026962627785998818375732537042135550615230447739141 (-1466772722090397767249163/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3282135977524124922071887567572125622950131726739153065293658598102338547834538246472341799218996069070990183535325299340824990092468402883053455021723552786062182554723401963710967891130275358955891382554444101858531353236506603196156601402515717 (-365479923851909605211481/96681250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302494675840413115201108938491314443626752864122815510553128519571299033516705638202782978158902897859284333120524574533783510674120398295042219710225698777432119022566826394934692547314848298090556293064485836027909739637171256698139871981699200 (-1470987865634596961406867/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303137435966038758343145965504290274012224736258499889078210689964358128277418006237455343992369185643572157949397256666262281509647502470155157374303874146588125223746879263577722804558921051818294352663152384598778115695437417052261182051574023 (-2942548254968710893918339/773450000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290264104789285612632574004611937704837801209982211572328252114250759639867842607099966621867793752439473651878392757005721949599706621767624251508296185114895370542246999648352587751771202474561133250612947960729334981326688042890081300125380872 (-1465540144978569536192127/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301922424758029036106218648041323185367051979472492848385232293312192606171460082952673731381128355526817888767654895734491270113027395858401370509845058531771294670589258320118932184690444091537590418065716919016020680622292731675875269369921800 (-1470732915191717281217853/386725000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3289766504212232097395701537386146856058164395409837863163445320141333115708935107976710534534162902530769767633400500190439184546432633489237768933681610221124860368084154322183435507070492859989722875438727963868455553881750604600972365202739330 (-2930637006462660439601091/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288548471560182236103748930801998333232706479572589764077266640733637338617636908268914033197396376371654229422143426478365737612741867841884484318454938093579875207597268383954888444477153949777302062273597821689491519803028394216159591508951170 (-292955189136787465189323/77345000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270297621165693802867178664007118992457589550294709222814789299243839259214656176730623045528135609777681177510030216166704224754671228837716965584484645233101806397879218833809717320087247742374240590832330236942704191892208723515646882053218570 (-291329343143773801734219/77345000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258170274103619020834809213659964150977437149371444504119237166224494652428091397589732049249953801645125016163676075576751708274278543262833186407646645723221748309125214143657650620842692617610461655356930611470581730989069811446583845080551554 (-2902489914163468875160527/773450000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3301640518819720153192733892032763067240658075746019411865998551918557668416879631834603450191217668582564382035596215533012593455329672356386086774024943484681834003266357956544441369943826880668239397449610484706672120757005823192446462962032907 (-58824294841927365040197/15469000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292887577764653418019378438428309513944474220928992840324263476178219335178402328617005091912643661388495830038837558675404636766831695788466526657896943234258456957562742969866144865838312412794123432972086249544715778650461492829644538706256139 (-7333543255672322749505343/1933625000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303012593023942060379641751798197377081709763194132905478674836445421434039498209563189816042951987367234626146424780812360480249682241701281916488644016068270022865049219072948307797836150125388307508927404518009157464764987439195379378910257419 (-2942437044364356324402027/773450000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3287349609449627314537493336251876111570536235842653463679449439722086520562586182081422481663643959145854489336298497498412138287372858941572222303125016811182004866149005417597861789504378517210198476406596681808083583846748120231447189314724113 (-14642419834555379809528197/3867250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3278056298756183233461761241645633463632784195526016151480463324346896063810344913106739228806688380891347615095336894192182028205312674055943409790416079237080415642314233193284389226633987162963742412478910287156752660457222010675357478796771603 (-7347913776886044642622107/1933625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2423436918984202117964994236722205039671326588560552123631775679701553561412876161781284077035811429171313190904174508674078136298382153391283337573763751580294034939876367552369567092549048156198008909099975674718646902647258259459942526972977428 (-14683815112019011938329073/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3046564248224187779575237735310386161567519474380831151845603705412775175738307073869865710906209303409555755821425828642343500164680440282281748338085488262236609555652354478611235002701450346648084825091291679253300250568911026101465117967024404 (-735104698707580755002937/193362500000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3298258923859651768029779723601744369098662240853063725225111118289065926059253860609883927938033496157597561485935723323335025654431687520926338256543009089712326811043613740918485978490842067820793894543668139847979884743681975826360212914037008 (-1469101199013084540500727/386725000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3283922432359646421553811963092393377814233620381734843151703915887813203205660350276558850947175357698284777956302437399076628424795148128172838970997714765548063451636095408840556227267053171637581032539496549629739778274045869985155015791821080 (-14627154619342038415259229/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242218482154180409847644685317259741896193642641675265808628938058897165416688792681056900082059064060878127066965614930005123258764012225177729116964060789981060803073636962978264119507904232106665351129188753810270293737306646318875937404543247 (-29386636612428415543868901/7734500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3295824447418366359018004568289460563610604983557678679722724358032472969125466228075002737769888848579122552217049307480183267974668803245521064185030519311036756630141466363882049236349423497322245553434105383046667355781577555512108513578836237 (-734008398294341440678287/193362500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275921309931886671460429401083464175369703344787789031608580405684688928112187932449309247211687031008639108910950858639991948522650066115007006750158186250084300575705973131191598772814878932482162029212949839438141887123625915419186091352187008 (-2918303161747923506697939/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776066720926913122127015853712471472809202474558641138923254357272568868382939618401765422546686029515945008938504884820519613380652146927621475206478006042566929786543603259210503828074696033564773513584166277107611411436598397189153967756824858 (-14665350453967896099666087/3867250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294324873485046844460846701041105201165468928949650763419618857580302309060754249975073093851458132391838034083871663254069799543863238397688017839097803877540771201585521952830296867836471605159304072840232071344972581941863458408623115385864320 (-2934697823787071557002771/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2863134412222586441148497933051932131372244886828603569287139022258209729807768385992337945102509904834737406101231644084095025558220617432317144978006436317885242007614664436524239753677200619939794437256202657173678783787641047461309495761604738 (-14705319479049482350422783/3867250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2914577362164313067481832976157358639822907553315710984454974892797785867205190873747293353118912057298145823491376458543566805010230574038431403944582408023868202731555630347386932015613330395693093119640757465540487818780505070723780609556824192 (-29183240108743388528300949/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2389897796170208963815707161074148995829078650640345634543080274349889358889091285431941787846954881584894999574762223680245783504819651584892652740953722115300164715237975126673765886834182705615119210079148521371532387507953045139776830157734017 (-14619859239263130805431849/3867250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279897738663844410990697061394597557664900764286292411047136195434801662116659246619502662701349245598535676164225221474583409645213560675798702130957759073311590992754536993617138815712855632077303654716121148185760738676482601316009766556885123 (-29218455388152468668457561/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2264165768117689166352027013478380801968319653978343339498934140498883275709144040073946202253962574759756411299020896666789132802196731670649619423563938740626368289639122141868631529621280426805195803015827213622829597479554343717764678329069850 (-5863517051811684988684317/1546900000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212482196623888162334448480743487206696896193862942898460994552047769170394104448465285749560548284900601824162143271738895278065965722993789077459281981995036348573938051705808346060380548291524301442727894909004921420042291491138507680832123161 (-29398308110074871694594327/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373388975895691659370225954251089265489432257189392450532148840847806034922049040581852098655887057210834904255457569955006264263562606504443293307578233005931880230050546681780042403696710475955532315651935432202379298891155895366323609002524954 (-7322087960437544767498113/1933625000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2599869168730192348965851168791645026027504951291382997696086007050223838565100387472836479249192832916403922152486238937809269003647758529347039717329985445119205566116757690455901371182370138666061817910465802877462896602591767385884337108803871 (-3656165377750802969458527/966812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1853585436200112769228560993735308295058828059068015439425009919101608692277151455779243229530764439769442463709421907960577497193212311939844844880242555383033212658370032084813043055651224961593552806482608076053785806273655875416174835275297052 (-229247471432170780863651/60425781250000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2211545444783794484210632486729713257164069799064359387255386854772463552596755927211626196511803619578449886197304288615420063311249540138183231051682321970940792261218418930452851442144668571639852445195090552414104665207872497655977929481416992 (-29202799408939172785928439/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1260426299669862312231068370081441892610127593824471489186245476053308030901025607137695762914738442395724364697823463884909614155448289850230550333331686767488502031198810797475943318764581485853359031439869467777202367757410170675919661679776029 (-7286434520357380950799041/1933625000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2362928360623141962795457889705535244282570338417624232650736095461630193408242436663676077184083062858964044815348589877893680588160496484718304179507584879934053453459193631252448254231517125961714546071658874015363347355824232805733407404744988 (-919338223255396053512709/241703125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052545807129970292817311743740640770344198298135967885177248202722526925405291042636350529766773079119181766111048823823066888229640436410283219793211356783765625199191284959459000478954388903343193413620087645776515389193281821761929232355618946 (-1834344741964657125282099/483406250000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2722208193266700359435229298613337741116980560200985712018118265598944110379175018056192523448322825609306217206242963435999696839407727900688908260933709949119579520423514917729437283388048952302549543032978371819335838380908305147935707214242059 (-5859945786161319286001127/1546900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278420929748550126371050482650689154909829484457111407017607270562497131487990554266719773362610228084057777023595343115845806023614319505889779657201641231105257268014989171897040540161134025660855417818897495728425949292270434970859497301336331 (-584105995228428701146389/154690000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3087438629712182208891541707329576433275060068095016990557185584768980340900346552683462764187151753581411203773664600309499714006170328472263817067146285944128715271487969200418153257300664619655304882673936894161122527113890359367097801928376593 (-14592403229857782444188061/3867250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3165848410507838170849637582649135141455246289220527794889791245489242131842058369841139274861543334993417128764497721037247933303771336883997992840715281432340559998741373236884860512982996971928154345123469705311376508627612029191901050091536513 (-14604439781812352663218743/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3071151978412941903221326963821133449795312298640576036659426345043686175744374665581048687550666832323676588532354487760850837906704923342103788481549427360611709704055060181186185995897869345345455942125185190117437560521013634573573848518816019 (-29417628316095228957662613/7734500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2517146823553140367030786689262238408622261636059873373934617406087371684098724977566323164595747465098097417324629453044281935493543580654608638200836888970904038823625852731674625867523238070536850337758114238465486447027013372979817804970570002 (-7351164123575345295574623/1933625000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266359481422863038458025571490684945452196174145587793110467689468899147793129580027066142255273700561860725239278475972206050084697273101549514890075576926190034768214882448404787515836064989348042055466186603259170689200135341398495818449006872 (-7274462984807724220413171/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3190606175064631136873259777270307071904127229189659458315126854953327672519548631442488625974123642178438426555788573748057950914950817121616130869341279138216515764234288564491200405502209296567208290701178359472710314068498417284331581430263938 (-14691231500458380383911623/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301328476581807006368853138653483656020986254881006357537599970518254129154638350246177902802876146192907591422930090194614823151970429480909001699784473312135074371585205323131443702057667388773657234333943819327372182083499896500425934911910158 (-2940936813318189181695687/773450000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3135326954928693673709303961059303051756090738969043730595004413912980512042595442794734531001991601696624883796089500596291099959636309071319610622732271508617998500416097451969312453566751161112127346030197905874037130642663623011047650819571981 (-7348013265048262053298299/1933625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241880340891025227341588029520731811517337312973606959272128263258719172640219735590101429055339516961704765696177188688235350971118996945493817427295130284018952773197040772812432234987302113258584207325577318059320692493384739381086608799605017 (-14588995747314924422840499/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1661709361760425138848375912645139829752495717782219704573557543060696009503822530137401307096736126445352126180512671940834304068096857282963979087025473836436352555947918012242918175735862243678893522933807488859749755667921377810640114091782274 (-3643722000063307249213839/966812500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2684651409428377320096682690844779834753297826207896078602202368888990904831823217566268711042208619694705537853882882299022696159048448031960890035615722759340822800375978047038717740687593272547767185736818693832651879810521611341026901016219918 (-45965256551803643497911/12085156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2686736283956701369757667793528304760003098639670464256654392582206834346775544090002106713379958368803682830923871796620199854246877969159881756452176607425742961535374937058774638771548688920782565302002847690104073319337918866523255315065393422 (-14700821781485017465294743/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2490950929774150234596421139468111924715943837729052229868122121746139193241946773976710769681220403885619407564643561772665213644760017095072827169433010437897214001186533985925705603563796334749136790816654658025043326021551233275397023862722690 (-7310236085618144732293263/1933625000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3248023874313668640698212806917618365006826944814620701151285474367395050844156046162219873541505904405273569386353214226918346559506161871030800732062043569047942991226504875514713164733329022021937986332410133998263456050964857482201860743196939 (-29239276258406913556268703/7734500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280352179475604324352111641763655684043106025538650296466562960185531015784584000542735289618249404654786502961535613854281458953214523245115887529288369054201059077585254123021664471443705820436569202163075237219017424742728146031685968159318283 (-14611251913925295352794453/3867250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3142444539397165185562999562166999135416576118753153972658334658491322120389176400338254675032794479398678447326559634225554339410440466140480417942029952033971715531380391340851379788204657887296853790602259365137634628769366519594151744591040641 (-29252353633025959149178809/7734500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3043967759869728479623391276709829158253784144150004462349730073954059735201434109808482281509626173592590295558041438437586656320246453186943804058194032895145195427366502379657653821547094836012783509881933724589780596991830188985260702359220499 (-5882038880783810752832859/1546900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2832122909676487412584845340411592879490378987934777185114619123871358163207492866005768966949894307165883669411900530448307135568211707564295208407326528287436674614942310574934648614214045520315689468713835495682313339488240003924321286707564819 (-3671003448353547408199653/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962557190250756853202766721440072666615542882127897207099744264048113813579891483844721487929521679098573226573491917577580310714794428820765150975820605138897686400295589748420677330311230106512427430612835662792351546891585895917403783064043795 (-14563929045566651518718397/3867250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2528774903034552980211329206818531299094065177339917054148632225023052734805784654265434424086702086224526718596593812257328544103890202888371096831660706418482709120781551415972084769094231641691505875628662832648270546063185270907925240440488208 (-14704533914274789224945097/3867250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3278517251300787776705978096567127985445145070715880781981549938907913466070883450911149882092556258567448450984391012832261314689349488720716052415626915183797281774025851143924969783484963985210758210797645930667723295023361943597228984427516176 (-14603078881419414945696531/3867250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2279329249688960066361335667567553097355522590116824506866063205308531345329305185962087239556173699772194883311989617074584546275698280989267318630264948840116500085404949093137149893935237665451725032840195462581083757339675693530251751707259010 (-1831073100340802103503901/483406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362000490786648147699846647366919686013389570553929590550889101645841968388876191715029998850092415587128555299536152533425846988358565456854856199185131970662643851788594258355395195473155364581377910281881178518342313156565474375819213773619330 (-14691753366782712840733701/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2294784925736434046926665406497047878834456680233239305514142371007256560104299861379694599019116246290391820012018327748595206327228240053776301020491789070051705427897200858235261990236498048145622077712113397645807813787092233819808517473669250 (-3617601314504340938411217/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2366769944391353681261405153687330658955796521755360312096899890358940506087145266086628808288857175968474794488529967125179648853511744313312184793478915073810157424302712381603166213440587044137925071784044189918605486391868402123232736087081230 (-14690199388832372860344183/3867250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3297804899798794129031238817528587223753794633814785737009999958340930041046804504676172184754509291791594591766264304178502445829037324322609694712117148336702760481741998571677719487068599424054179729617670348701369715982745145151033759893225739 (-7344494620005754354622949/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2898990123066446218137610033259521908077535207807977434887182567057026978341993362525902872267015248589250694436374920456230125614930945271889021026686311953438910923995912928440018172060265391151072354125938198910910484341250444557639252239261826 (-29112978010534960988644197/7734500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3262052256662398737784873948210212207903103461818214843365799263221584941265384344329667187163908848713136611432781642343607108119121296173414711050228121673661384278397241080190959849537127706937465306282342781532880841949920772293672227457384578 (-581189631211830040186677/154690000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2841033460713325278477530677825149275394077931018158154942679064398356777037496950797456160276622710428704927438473424358102461526872624539641706646248326610520160221101645867138956647886115575213799767004175070067993305862171181607900624209506593 (-14711963627103936589686399/3867250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268527289380695771378402174203536610080864247040766401096267267936339316674238895251614383731382705825361639563025199955226656873413633117785346111661786300628776711335071039752237644148296069530685500609394585815901571009075923301585534736351362 (-14558581807147843258565403/3867250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2845036196845975720202468583410079732264563557768692190838909730102963417734448211068100488287364920458527744494105282914067432867513744121928222758706179124205604409258199146001975194470073184607199707082947748296389101688381775705237359667908902 (-7296149279972219200709439/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2236902497137741807423979849601661103315187419076851342401760879531411067209232180870778356814394409555514062822762393603613423159228244854586717401607432916573994935613141960717468066330474579164964387004942631664116479690083709896677839719219495 (-3653350096152017607196437/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2270161016359995373775811942536188888921591550178252292495370736609157960101196570354656903417610075284837294444715214100721965689431982810787697536728729747225022639777992241161924899103937711707502514220884491215917316687439118402204464259330178 (-29299606070451153492898239/7734500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2249467458693905881937397586725185289077630560039480376102397847900069421248339869858948537883697106003160909093366462714324991639687410698026139424954636530821234232707825358957693538903899053560971013191055463804795696290910997474765720573587586 (-28948469539516797305750937/7734500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1722728179507189604594777016012814350713658759691646855029283634666562815430861605597210951825449818879272315813094948496702270032668691863989929623358473848167864196863061996060473045773081775936549839861646296738183886603574134700955397949460610 (-14676940680712871735970267/3867250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2131168313214193791934891765114425048452042294875428994898683622594649942512339873278506338247770264860237270785544587276607757784924472038075031618502843011141000080548452995937815355685062482473955839511695836475609711176827065252635339482661158 (-28733100791746376317617/7553222656250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1597808190587323643025346466867621961735260792391586132853359692865961029079900421542969760344817820296945398092107960190293841019349040772408496855542353416424994352215025994761185026491468854499823524392377855821545567751110419174903322875261223 (-916318940763813303937047/241703125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2094789371612803561412498405333127665173125922345425618426113853121945591709967989388666080471775694815412140847801428217661776055110518808074613646887157536373907306135578164598221624738408181089462745754298204323619604104228814983121222091034754 (-29395693830446983054515927/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825059852784772462499758832970042437109255017008940005699192866013451670509472808044870609759807661491903065012816699728138497756502378070749621608791296844875610088364534204181930916159225227982916187010954519862467696180013259567576820858425473 (-29196158387479751444820213/7734500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2119877254977886282987175613650537075693325074213950350782893333339153743339853630492404981646859742982952213053225621914421277909001797964701667365709266486946256758391190079534879133626507718081714169471383884677512348650395947102175745967063170 (-29423182807484676927549129/7734500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1163844955338833897717933079559185498704267104262742045237376806391268217914202185497143260791612666165635802258148052284482229500390862132245085912504055782118523636831878871320290279316654424488681023397524740339363154958626366109812384530612354 (-2890285579052276177507919/773450000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2994986661694165795609985084580288861282097757329832541777125366632503447877444654167121113654851086626076822007104114116604273506561075634926076284689438677204399571192162108821398075312507010783826704563296130002919016867996978559540954082152737 (-29208161825674284230311839/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159217289879171386270848681676003878919743764871340355222038488602693591521896063167839106615946280744348834375808210842378871129375240240754062502029754390266089930360791783493858035695659686027332693119912507486046027105135352631827766106878082 (-7280312056389721758248199/1933625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2771302908156935518914110247724841837416178350763563878423480357708977057248271361753615553358155646882994865546540504455817788367998319716151477809716175001000443683246119860451289544685303768736735572054833328589030469013791366000091339681100065 (-3620363563535345931449763/966812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2530204046065424914606125171167754701611496812124079189853549993399008983140654736492072799243989667709409788602477702385770067677402991315067938162193220656869572148746913407311373515613764915767111267381130301820111316534393533455753434721702177 (-7255877477924422404443997/1933625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3006267457439510265021092910103010993411668402517136730156958265688280110054953066930044205235061946760860885993512151615283702633918753582717789006904838805166313698884308329173060010365378918209250309321754603234943171497626304853588397496471682 (-27791904750010468005931167/7734500000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (499/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤642) (j : Fin n) :
    Fin 642 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough642 : ∀ j : Fin 2,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h642 : j.val<642
  · let offset : Fin 2 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough642 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 642 40 7 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302322245154688378805967916795104488758161798331503443957171235076127951177709358856149763695819048271526995705116799188132627745488212145235441039707148927804205687447785694545697704938927943523616660647992419203908588599358895889712435502637312 (-1470911032122033986571741/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301359889181048796977974902598552368262278338578892071898122368679572266366766252807081003526416919010719684191749918463375318045090204218273883211787777277322714023320256694457509403555339073174157136405179628979187303656479313248045884893946112 (-735241180307909563269771/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302991442915663003532865596018721138259334986884123257282337323840589086041431563436351602256110437834586788757599125918276431425088804208564628987140439062325582216753694871942122363518778296154667397723516974507665137382071103376606811880546560 (-183901139358783962286789/48340625000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 642 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3303078022915564542966980782148013440663347988695810561797012076814714028506730111307164979582047496548587258386976971095411858118972730560476748763837491428938644660386478072681829623251744635433116686983633957471195429596041755074557926073602176 (-1471247671358389907901723/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301889996328463269082400836207753511646297854431053333846587211544463648777683297229888267268666096404019256916793066017282972934215077166078191035089218523896552474206974333836541906117854902041447521932565058198594057966189496827480589905637504 (-2941436980254557620375227/773450000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3292437226321120106204985570252029331481126690960221231623685173073627812278952621811803462032765085748355024808825031613128783182191338952095085592014339117411673159542423845091962489458489870578286109926851590723935523422440531965889483735163139 (-1466508076971537442855647/386725000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 642 40 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3293877022546926369946390583139866201396851748715153690507878907084155599042873779957543800995907512215388886037630819673710547983208450456887335332050284499334959592031831229275774338583100159709637455465614145942715647217516465871308855047000322 (-29342987795013047399507073/7734500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 642 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301197356329247840773552376818205214382186739897700120734356378846000831802911051691929390355115133445893084444379183145170633600194128124052177371745106199126490433132864738973782170202131477136785260012366733453341316850901466278886575092723842 (-2940819923416759541860749/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301214130553055549616329334028511920353835101264433048453789910685274693321087415020292396318198999320109034671922830185326935373715891093663622606895605309751027244565655557982036758551724303804380708880454524110810071110274464593380453537648770 (-2940834884760904230055221/773450000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288904793581439805435745948959453795610882431555634796863896293822119209651739304160315381119294635476774616950833301076855187025480183717006938633786018012598140386202077886051353141039834806188653266237658155197028327368344536580831301349531908 (-366233663745028307682477/96681250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288187799701385303529541115851642002195148032636059481374292507667566162298512251702802832305351809174356484064646854737076809208807649603941740502894653666545765960214799515769786299837400690149475205970440281614263678125373392917125174396838148 (-2929230638298357487377369/773450000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3300295142720161073492248344795721121730205366067850222793472165361356080458383157491251568884472233633899679193015876751515055965543844781844123371239338552732983029822068142205838151880901442663891020099686872750621514042996838488257038684905733 (-1470008109348985917750843/386725000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3293031408919724952345673858186723226033502279350793190163251803140904132109170317648046841499898355229663426581669702759621517334325615875604088655277325291065475684319385039040297206468018196714026962627785998818375732537042135550615230447739141 (-1466772722090397767249163/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3282135977524124922071887567572125622950131726739153065293658598102338547834538246472341799218996069070990183535325299340824990092468402883053455021723552786062182554723401963710967891130275358955891382554444101858531353236506603196156601402515717 (-365479923851909605211481/96681250000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3302494675840413115201108938491314443626752864122815510553128519571299033516705638202782978158902897859284333120524574533783510674120398295042219710225698777432119022566826394934692547314848298090556293064485836027909739637171256698139871981699200 (-1470987865634596961406867/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303137435966038758343145965504290274012224736258499889078210689964358128277418006237455343992369185643572157949397256666262281509647502470155157374303874146588125223746879263577722804558921051818294352663152384598778115695437417052261182051574023 (-2942548254968710893918339/773450000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3290264104789285612632574004611937704837801209982211572328252114250759639867842607099966621867793752439473651878392757005721949599706621767624251508296185114895370542246999648352587751771202474561133250612947960729334981326688042890081300125380872 (-1465540144978569536192127/386725000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 642 40 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3301922424758029036106218648041323185367051979472492848385232293312192606171460082952673731381128355526817888767654895734491270113027395858401370509845058531771294670589258320118932184690444091537590418065716919016020680622292731675875269369921800 (-1470732915191717281217853/386725000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 642 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3289766504212232097395701537386146856058164395409837863163445320141333115708935107976710534534162902530769767633400500190439184546432633489237768933681610221124860368084154322183435507070492859989722875438727963868455553881750604600972365202739330 (-2930637006462660439601091/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288548471560182236103748930801998333232706479572589764077266640733637338617636908268914033197396376371654229422143426478365737612741867841884484318454938093579875207597268383954888444477153949777302062273597821689491519803028394216159591508951170 (-292955189136787465189323/77345000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270297621165693802867178664007118992457589550294709222814789299243839259214656176730623045528135609777681177510030216166704224754671228837716965584484645233101806397879218833809717320087247742374240590832330236942704191892208723515646882053218570 (-291329343143773801734219/77345000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258170274103619020834809213659964150977437149371444504119237166224494652428091397589732049249953801645125016163676075576751708274278543262833186407646645723221748309125214143657650620842692617610461655356930611470581730989069811446583845080551554 (-2902489914163468875160527/773450000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 642 40 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3301640518819720153192733892032763067240658075746019411865998551918557668416879631834603450191217668582564382035596215533012593455329672356386086774024943484681834003266357956544441369943826880668239397449610484706672120757005823192446462962032907 (-58824294841927365040197/15469000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292887577764653418019378438428309513944474220928992840324263476178219335178402328617005091912643661388495830038837558675404636766831695788466526657896943234258456957562742969866144865838312412794123432972086249544715778650461492829644538706256139 (-7333543255672322749505343/1933625000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3303012593023942060379641751798197377081709763194132905478674836445421434039498209563189816042951987367234626146424780812360480249682241701281916488644016068270022865049219072948307797836150125388307508927404518009157464764987439195379378910257419 (-2942437044364356324402027/773450000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 642 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3287349609449627314537493336251876111570536235842653463679449439722086520562586182081422481663643959145854489336298497498412138287372858941572222303125016811182004866149005417597861789504378517210198476406596681808083583846748120231447189314724113 (-14642419834555379809528197/3867250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3278056298756183233461761241645633463632784195526016151480463324346896063810344913106739228806688380891347615095336894192182028205312674055943409790416079237080415642314233193284389226633987162963742412478910287156752660457222010675357478796771603 (-7347913776886044642622107/1933625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2423436918984202117964994236722205039671326588560552123631775679701553561412876161781284077035811429171313190904174508674078136298382153391283337573763751580294034939876367552369567092549048156198008909099975674718646902647258259459942526972977428 (-14683815112019011938329073/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3046564248224187779575237735310386161567519474380831151845603705412775175738307073869865710906209303409555755821425828642343500164680440282281748338085488262236609555652354478611235002701450346648084825091291679253300250568911026101465117967024404 (-735104698707580755002937/193362500000000000000000:ℚ) true))))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 642 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3298258923859651768029779723601744369098662240853063725225111118289065926059253860609883927938033496157597561485935723323335025654431687520926338256543009089712326811043613740918485978490842067820793894543668139847979884743681975826360212914037008 (-1469101199013084540500727/386725000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3283922432359646421553811963092393377814233620381734843151703915887813203205660350276558850947175357698284777956302437399076628424795148128172838970997714765548063451636095408840556227267053171637581032539496549629739778274045869985155015791821080 (-14627154619342038415259229/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242218482154180409847644685317259741896193642641675265808628938058897165416688792681056900082059064060878127066965614930005123258764012225177729116964060789981060803073636962978264119507904232106665351129188753810270293737306646318875937404543247 (-29386636612428415543868901/7734500000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3295824447418366359018004568289460563610604983557678679722724358032472969125466228075002737769888848579122552217049307480183267974668803245521064185030519311036756630141466363882049236349423497322245553434105383046667355781577555512108513578836237 (-734008398294341440678287/193362500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275921309931886671460429401083464175369703344787789031608580405684688928112187932449309247211687031008639108910950858639991948522650066115007006750158186250084300575705973131191598772814878932482162029212949839438141887123625915419186091352187008 (-2918303161747923506697939/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776066720926913122127015853712471472809202474558641138923254357272568868382939618401765422546686029515945008938504884820519613380652146927621475206478006042566929786543603259210503828074696033564773513584166277107611411436598397189153967756824858 (-14665350453967896099666087/3867250000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 642 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294324873485046844460846701041105201165468928949650763419618857580302309060754249975073093851458132391838034083871663254069799543863238397688017839097803877540771201585521952830296867836471605159304072840232071344972581941863458408623115385864320 (-2934697823787071557002771/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2863134412222586441148497933051932131372244886828603569287139022258209729807768385992337945102509904834737406101231644084095025558220617432317144978006436317885242007614664436524239753677200619939794437256202657173678783787641047461309495761604738 (-14705319479049482350422783/3867250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2914577362164313067481832976157358639822907553315710984454974892797785867205190873747293353118912057298145823491376458543566805010230574038431403944582408023868202731555630347386932015613330395693093119640757465540487818780505070723780609556824192 (-29183240108743388528300949/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2389897796170208963815707161074148995829078650640345634543080274349889358889091285431941787846954881584894999574762223680245783504819651584892652740953722115300164715237975126673765886834182705615119210079148521371532387507953045139776830157734017 (-14619859239263130805431849/3867250000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279897738663844410990697061394597557664900764286292411047136195434801662116659246619502662701349245598535676164225221474583409645213560675798702130957759073311590992754536993617138815712855632077303654716121148185760738676482601316009766556885123 (-29218455388152468668457561/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2264165768117689166352027013478380801968319653978343339498934140498883275709144040073946202253962574759756411299020896666789132802196731670649619423563938740626368289639122141868631529621280426805195803015827213622829597479554343717764678329069850 (-5863517051811684988684317/1546900000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212482196623888162334448480743487206696896193862942898460994552047769170394104448465285749560548284900601824162143271738895278065965722993789077459281981995036348573938051705808346060380548291524301442727894909004921420042291491138507680832123161 (-29398308110074871694594327/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373388975895691659370225954251089265489432257189392450532148840847806034922049040581852098655887057210834904255457569955006264263562606504443293307578233005931880230050546681780042403696710475955532315651935432202379298891155895366323609002524954 (-7322087960437544767498113/1933625000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 642 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2599869168730192348965851168791645026027504951291382997696086007050223838565100387472836479249192832916403922152486238937809269003647758529347039717329985445119205566116757690455901371182370138666061817910465802877462896602591767385884337108803871 (-3656165377750802969458527/966812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1853585436200112769228560993735308295058828059068015439425009919101608692277151455779243229530764439769442463709421907960577497193212311939844844880242555383033212658370032084813043055651224961593552806482608076053785806273655875416174835275297052 (-229247471432170780863651/60425781250000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2211545444783794484210632486729713257164069799064359387255386854772463552596755927211626196511803619578449886197304288615420063311249540138183231051682321970940792261218418930452851442144668571639852445195090552414104665207872497655977929481416992 (-29202799408939172785928439/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1260426299669862312231068370081441892610127593824471489186245476053308030901025607137695762914738442395724364697823463884909614155448289850230550333331686767488502031198810797475943318764581485853359031439869467777202367757410170675919661679776029 (-7286434520357380950799041/1933625000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 642 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2362928360623141962795457889705535244282570338417624232650736095461630193408242436663676077184083062858964044815348589877893680588160496484718304179507584879934053453459193631252448254231517125961714546071658874015363347355824232805733407404744988 (-919338223255396053512709/241703125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052545807129970292817311743740640770344198298135967885177248202722526925405291042636350529766773079119181766111048823823066888229640436410283219793211356783765625199191284959459000478954388903343193413620087645776515389193281821761929232355618946 (-1834344741964657125282099/483406250000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree26 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 2722208193266700359435229298613337741116980560200985712018118265598944110379175018056192523448322825609306217206242963435999696839407727900688908260933709949119579520423514917729437283388048952302549543032978371819335838380908305147935707214242059 (-5859945786161319286001127/1546900000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 642 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3278420929748550126371050482650689154909829484457111407017607270562497131487990554266719773362610228084057777023595343115845806023614319505889779657201641231105257268014989171897040540161134025660855417818897495728425949292270434970859497301336331 (-584105995228428701146389/154690000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3087438629712182208891541707329576433275060068095016990557185584768980340900346552683462764187151753581411203773664600309499714006170328472263817067146285944128715271487969200418153257300664619655304882673936894161122527113890359367097801928376593 (-14592403229857782444188061/3867250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3165848410507838170849637582649135141455246289220527794889791245489242131842058369841139274861543334993417128764497721037247933303771336883997992840715281432340559998741373236884860512982996971928154345123469705311376508627612029191901050091536513 (-14604439781812352663218743/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3071151978412941903221326963821133449795312298640576036659426345043686175744374665581048687550666832323676588532354487760850837906704923342103788481549427360611709704055060181186185995897869345345455942125185190117437560521013634573573848518816019 (-29417628316095228957662613/7734500000000000000000000:ℚ) true))))

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 2517146823553140367030786689262238408622261636059873373934617406087371684098724977566323164595747465098097417324629453044281935493543580654608638200836888970904038823625852731674625867523238070536850337758114238465486447027013372979817804970570002 (-7351164123575345295574623/1933625000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 642 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266359481422863038458025571490684945452196174145587793110467689468899147793129580027066142255273700561860725239278475972206050084697273101549514890075576926190034768214882448404787515836064989348042055466186603259170689200135341398495818449006872 (-7274462984807724220413171/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3190606175064631136873259777270307071904127229189659458315126854953327672519548631442488625974123642178438426555788573748057950914950817121616130869341279138216515764234288564491200405502209296567208290701178359472710314068498417284331581430263938 (-14691231500458380383911623/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301328476581807006368853138653483656020986254881006357537599970518254129154638350246177902802876146192907591422930090194614823151970429480909001699784473312135074371585205323131443702057667388773657234333943819327372182083499896500425934911910158 (-2940936813318189181695687/773450000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3135326954928693673709303961059303051756090738969043730595004413912980512042595442794734531001991601696624883796089500596291099959636309071319610622732271508617998500416097451969312453566751161112127346030197905874037130642663623011047650819571981 (-7348013265048262053298299/1933625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241880340891025227341588029520731811517337312973606959272128263258719172640219735590101429055339516961704765696177188688235350971118996945493817427295130284018952773197040772812432234987302113258584207325577318059320692493384739381086608799605017 (-14588995747314924422840499/3867250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1661709361760425138848375912645139829752495717782219704573557543060696009503822530137401307096736126445352126180512671940834304068096857282963979087025473836436352555947918012242918175735862243678893522933807488859749755667921377810640114091782274 (-3643722000063307249213839/966812500000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 642 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2684651409428377320096682690844779834753297826207896078602202368888990904831823217566268711042208619694705537853882882299022696159048448031960890035615722759340822800375978047038717740687593272547767185736818693832651879810521611341026901016219918 (-45965256551803643497911/12085156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2686736283956701369757667793528304760003098639670464256654392582206834346775544090002106713379958368803682830923871796620199854246877969159881756452176607425742961535374937058774638771548688920782565302002847690104073319337918866523255315065393422 (-14700821781485017465294743/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2490950929774150234596421139468111924715943837729052229868122121746139193241946773976710769681220403885619407564643561772665213644760017095072827169433010437897214001186533985925705603563796334749136790816654658025043326021551233275397023862722690 (-7310236085618144732293263/1933625000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree41 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 642 40 7 :=
  .split 2 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3248023874313668640698212806917618365006826944814620701151285474367395050844156046162219873541505904405273569386353214226918346559506161871030800732062043569047942991226504875514713164733329022021937986332410133998263456050964857482201860743196939 (-29239276258406913556268703/7734500000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3280352179475604324352111641763655684043106025538650296466562960185531015784584000542735289618249404654786502961535613854281458953214523245115887529288369054201059077585254123021664471443705820436569202163075237219017424742728146031685968159318283 (-14611251913925295352794453/3867250000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 642 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3142444539397165185562999562166999135416576118753153972658334658491322120389176400338254675032794479398678447326559634225554339410440466140480417942029952033971715531380391340851379788204657887296853790602259365137634628769366519594151744591040641 (-29252353633025959149178809/7734500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3043967759869728479623391276709829158253784144150004462349730073954059735201434109808482281509626173592590295558041438437586656320246453186943804058194032895145195427366502379657653821547094836012783509881933724589780596991830188985260702359220499 (-5882038880783810752832859/1546900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2832122909676487412584845340411592879490378987934777185114619123871358163207492866005768966949894307165883669411900530448307135568211707564295208407326528287436674614942310574934648614214045520315689468713835495682313339488240003924321286707564819 (-3671003448353547408199653/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962557190250756853202766721440072666615542882127897207099744264048113813579891483844721487929521679098573226573491917577580310714794428820765150975820605138897686400295589748420677330311230106512427430612835662792351546891585895917403783064043795 (-14563929045566651518718397/3867250000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 2528774903034552980211329206818531299094065177339917054148632225023052734805784654265434424086702086224526718596593812257328544103890202888371096831660706418482709120781551415972084769094231641691505875628662832648270546063185270907925240440488208 (-14704533914274789224945097/3867250000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3278517251300787776705978096567127985445145070715880781981549938907913466070883450911149882092556258567448450984391012832261314689349488720716052415626915183797281774025851143924969783484963985210758210797645930667723295023361943597228984427516176 (-14603078881419414945696531/3867250000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 642 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2279329249688960066361335667567553097355522590116824506866063205308531345329305185962087239556173699772194883311989617074584546275698280989267318630264948840116500085404949093137149893935237665451725032840195462581083757339675693530251751707259010 (-1831073100340802103503901/483406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362000490786648147699846647366919686013389570553929590550889101645841968388876191715029998850092415587128555299536152533425846988358565456854856199185131970662643851788594258355395195473155364581377910281881178518342313156565474375819213773619330 (-14691753366782712840733701/3867250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2294784925736434046926665406497047878834456680233239305514142371007256560104299861379694599019116246290391820012018327748595206327228240053776301020491789070051705427897200858235261990236498048145622077712113397645807813787092233819808517473669250 (-3617601314504340938411217/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2366769944391353681261405153687330658955796521755360312096899890358940506087145266086628808288857175968474794488529967125179648853511744313312184793478915073810157424302712381603166213440587044137925071784044189918605486391868402123232736087081230 (-14690199388832372860344183/3867250000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 642 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3297804899798794129031238817528587223753794633814785737009999958340930041046804504676172184754509291791594591766264304178502445829037324322609694712117148336702760481741998571677719487068599424054179729617670348701369715982745145151033759893225739 (-7344494620005754354622949/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2898990123066446218137610033259521908077535207807977434887182567057026978341993362525902872267015248589250694436374920456230125614930945271889021026686311953438910923995912928440018172060265391151072354125938198910910484341250444557639252239261826 (-29112978010534960988644197/7734500000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 642 40 7 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree50 packedTree63

private theorem packedTree64OK : packedTree64.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 642 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3262052256662398737784873948210212207903103461818214843365799263221584941265384344329667187163908848713136611432781642343607108119121296173414711050228121673661384278397241080190959849537127706937465306282342781532880841949920772293672227457384578 (-581189631211830040186677/154690000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2841033460713325278477530677825149275394077931018158154942679064398356777037496950797456160276622710428704927438473424358102461526872624539641706646248326610520160221101645867138956647886115575213799767004175070067993305862171181607900624209506593 (-14711963627103936589686399/3867250000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 3268527289380695771378402174203536610080864247040766401096267267936339316674238895251614383731382705825361639563025199955226656873413633117785346111661786300628776711335071039752237644148296069530685500609394585815901571009075923301585534736351362 (-14558581807147843258565403/3867250000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 642 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2845036196845975720202468583410079732264563557768692190838909730102963417734448211068100488287364920458527744494105282914067432867513744121928222758706179124205604409258199146001975194470073184607199707082947748296389101688381775705237359667908902 (-7296149279972219200709439/1933625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2236902497137741807423979849601661103315187419076851342401760879531411067209232180870778356814394409555514062822762393603613423159228244854586717401607432916573994935613141960717468066330474579164964387004942631664116479690083709896677839719219495 (-3653350096152017607196437/966812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2270161016359995373775811942536188888921591550178252292495370736609157960101196570354656903417610075284837294444715214100721965689431982810787697536728729747225022639777992241161924899103937711707502514220884491215917316687439118402204464259330178 (-29299606070451153492898239/7734500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2249467458693905881937397586725185289077630560039480376102397847900069421248339869858948537883697106003160909093366462714324991639687410698026139424954636530821234232707825358957693538903899053560971013191055463804795696290910997474765720573587586 (-28948469539516797305750937/7734500000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 1722728179507189604594777016012814350713658759691646855029283634666562815430861605597210951825449818879272315813094948496702270032668691863989929623358473848167864196863061996060473045773081775936549839861646296738183886603574134700955397949460610 (-14676940680712871735970267/3867250000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 642 40 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2131168313214193791934891765114425048452042294875428994898683622594649942512339873278506338247770264860237270785544587276607757784924472038075031618502843011141000080548452995937815355685062482473955839511695836475609711176827065252635339482661158 (-28733100791746376317617/7553222656250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1597808190587323643025346466867621961735260792391586132853359692865961029079900421542969760344817820296945398092107960190293841019349040772408496855542353416424994352215025994761185026491468854499823524392377855821545567751110419174903322875261223 (-916318940763813303937047/241703125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2094789371612803561412498405333127665173125922345425618426113853121945591709967989388666080471775694815412140847801428217661776055110518808074613646887157536373907306135578164598221624738408181089462745754298204323619604104228814983121222091034754 (-29395693830446983054515927/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825059852784772462499758832970042437109255017008940005699192866013451670509472808044870609759807661491903065012816699728138497756502378070749621608791296844875610088364534204181930916159225227982916187010954519862467696180013259567576820858425473 (-29196158387479751444820213/7734500000000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 2119877254977886282987175613650537075693325074213950350782893333339153743339853630492404981646859742982952213053225621914421277909001797964701667365709266486946256758391190079534879133626507718081714169471383884677512348650395947102175745967063170 (-29423182807484676927549129/7734500000000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 642 40 7 :=
  .leaf (decodeClippedLeaf 16 1163844955338833897717933079559185498704267104262742045237376806391268217914202185497143260791612666165635802258148052284482229500390862132245085912504055782118523636831878871320290279316654424488681023397524740339363154958626366109812384530612354 (-2890285579052276177507919/773450000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 642 40 7 :=
  .split 0 false packedTree69 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 642 40 7 :=
  .split 2 false packedTree68 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 642 40 7 :=
  .split 1 false packedTree65 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 642 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2994986661694165795609985084580288861282097757329832541777125366632503447877444654167121113654851086626076822007104114116604273506561075634926076284689438677204399571192162108821398075312507010783826704563296130002919016867996978559540954082152737 (-29208161825674284230311839/7734500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159217289879171386270848681676003878919743764871340355222038488602693591521896063167839106615946280744348834375808210842378871129375240240754062502029754390266089930360791783493858035695659686027332693119912507486046027105135352631827766106878082 (-7280312056389721758248199/1933625000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 642 40 7 :=
  .split 2 true packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 642 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2771302908156935518914110247724841837416178350763563878423480357708977057248271361753615553358155646882994865546540504455817788367998319716151477809716175001000443683246119860451289544685303768736735572054833328589030469013791366000091339681100065 (-3620363563535345931449763/966812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2530204046065424914606125171167754701611496812124079189853549993399008983140654736492072799243989667709409788602477702385770067677402991315067938162193220656869572148746913407311373515613764915767111267381130301820111316534393533455753434721702177 (-7255877477924422404443997/1933625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3006267457439510265021092910103010993411668402517136730156958265688280110054953066930044205235061946760860885993512151615283702633918753582717789006904838805166313698884308329173060010365378918209250309321754603234943171497626304853588397496471682 (-27791904750010468005931167/7734500000000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 642 40 7 :=
  .split 1 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 642 40 7 :=
  .split 0 true packedTree64 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Clipped331B0S3Grouped4Support16 (p : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(499/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (499/160:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S3Grouped4Support16 (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (1754323661/1546900000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(499/160:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((1754323661/1546900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((18498477861/7734500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient18 (1754323661/1546900000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (101309/500000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S3Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8577863/10000000:ℚ),(-354303/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8577863/10000000:ℚ),(-354303/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8577863/10000000:ℚ) (354303/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell18Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7623689/10000000:ℚ),(-1544697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7623689/10000000:ℚ),(-1544697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7623689/10000000:ℚ) (1544697/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell18Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1568953/2500000:ℚ),(-3124507/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1568953/2500000:ℚ),(-3124507/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1568953/2500000:ℚ) (3124507/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell18Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 1 1 k)-(fun k => (1:ℚ)*coordForm 0 1 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 1 1 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩

private theorem physical310Clipped331B0S3Grouped4Support16Ordered (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (1754323661/1546900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((1754323661/1546900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((18498477861/7734500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(6244427795853/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)=(6244427795853/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(2844557825381/2000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)+(((1733933535199/10000000000000:ℚ):ℚ):ℝ)=(2844557825381/2000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (499/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6244427795853/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(499/160:ℚ)) ⟨6244427795853, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2844557825381/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(499/160:ℚ)) ⟨2844557825381, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S3Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (1754323661/1546900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((1754323661/1546900000:ℚ):ℝ) ((18498477861/7734500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S3Grouped4Support16Ordered

#print axioms solution
