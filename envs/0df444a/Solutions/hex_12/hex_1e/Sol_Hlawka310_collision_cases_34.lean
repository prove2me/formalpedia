-- Prove2me | solution 1 for Hlawka310.collision_cases_34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T19:14:57.701325+00:00
-- url     : https://prove2.me/submissions/7d8b38af-5ca0-4b81-9b2c-2d8daef12a49

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds
import Theorems.hex_8b.hex_eb.Thm_Hlawka310_collision_cases_Split34S0
import Theorems.hex_0d.hex_9d.Thm_Hlawka310_collision_cases_Split34S1
import Theorems.hex_3a.hex_e6.Thm_Hlawka310_collision_cases_Split34S2
import Theorems.hex_32.hex_fb.Thm_Hlawka310_collision_cases_Split34S3
import Theorems.hex_37.hex_85.Thm_Hlawka310_collision_cases_Split34S4
import Theorems.hex_75.hex_77.Thm_Hlawka310_collision_cases_Split34S5
import Theorems.hex_d2.hex_34.Thm_Hlawka310_collision_cases_Split34S6
import Theorems.hex_02.hex_e2.Thm_Hlawka310_collision_cases_Split34S7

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





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩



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

private def supportWords_packet0 : Array ℕ := #[620259456194929376338467094329071553206862630982471348663920229323605918309073597277724306562138711530644612181513439990250021364084010039776204765979978806900707583774716404244389477726790289025299057777067964747825444395509478970738579377405174232303933944442391320367331839621472615277941653713309181651914519239966187658779926997989089666776576096363950534284163195086097017741813970330998947878108464465720303,
  614629272483747612150253904604726629148393753824229831997098121571213481576335473470668459217694281004965005058754972029675329009931811409657393456366776418946944848382445234676212312199073851298016780858511974669722085139003870133626859349022330504948755701207147808910340450979441319197195562051510346359732587514790190926029532102818607048360735255392201382097330496552122867849770756381568622740803859953315391,
  640281136480895756224334663992489663548398376019360783870458079563245308868049692869789905631233664166150666478518769452476957518672011444238242456699521382840939801276738776668617914677744057913232255381585302271187155673312248007738786945210190954182538246739823894619985429320197677117265186891685238848658476229461461166116635577575869888814087430396895772795405177705092385701402779802403954560426115788826028,
  1202378547114370152270310828800235974065584147410561837370944962103562758911684319605250279590475616150560301548460261236894278430680210986091528860918477914029656132069802719726749062543057682432574270813227816459594817962165136611018118711119752244940433848293717864080824078811802385619826667778744514807307858347475664896378547405502833768096487182049382767572110945868262400347975467963709946608797360072729270,
  1027244315345772437484466335890886392840920762530561590877558602369509500144079783897294149517266317435912116376460106047571668507529928629780325680677182614958109376656875104505545644879199433868414382915701935258277301958954278817647911986265432594954009876989870471570147071317912670557699907090138065173600549054631275612224838888465117482471158348386063484330074260864060033441679890509121180346532143455344153,
  1009714365376395455688059124206721806791249081199289664947200740105512322496735570933622566265468380928796336571107685927856526872679289739235292420412300050040127573510686353417537776521864268162069606988939684161677790061286658904941004857926931667032392122593529435938177441057397605428294008581636960578890348719535886023410187996201160817828665912041195921997120877940208328327540539663051875241610516209908011,
  1104106102439042184353059897699149314318201794678597051935777845585395328420442109619188561578505256498012300096214579603823647570351133000776125668506772973376911639528455899762575773442429780789259536097839059595921407225924257251255396148512515203379647647642739044392789322041635534687856809138766599339788833396876539921218933412505679694845729709581641235611045690462044520514787020114188564204151124724976397,
  1182171491693818496605967630038585727488077438948967883692759092260565137361844196524096392628905429114875259562643167684753104893715056216013733655001407544472353771702865361538216182262222205189153660662435507132196887983475447966625934484565796750086886589444875313170622237749846475852507962975743230529503006254927672673611937672360640091016331537095456567455738483292810602084775554206237713610618107473406083,
  646077232452382886288917746829438892150822673873664529029585663400219993843732000519492603040485980635474917417800612153562589088138398758403621064008944105482246377711007153710353518056646058758616204855096490683284166448429347361077105790379247395575549616145750537615414431235108297316224471618719914995579851938351674951694708311887517759400756263504793875509105666442864917944401668044458389449027322201024907,
  1008508793779840757371786574605597128377781821119307318813373822483660380998730197153545026789572523688647980531663379014704873575966743885373201744626631761737389924168888800390144757350044329725998362975638125996949337606366461265742068310299112053037138332489613226892361624277529555675624011666309428420143603272500170848526616358930300560886762331264250125839430003004590343557171835647737372422661591451321855,
  728521769208095812824683286819422296933840181797953195875133247157598830171168626247659924216953448455705280953325293582430129353293512612701988432933104496050837988845524130152989090628699364560310939581071781085309345405224973724087384890018657665062814312826413816652917711493164552588335663679328343899275102124014956045579884861370678397113722599740807269250799074421468699930458527278863317429735688206956744,
  693350624190238044823865865898252528695672890379724655941089753877754921249458221011807270604145432485527170015508083208627753032663658647928784762932634392847871285515704827861112366308018888867715700329132018812110762854424663768746684254567286970768971843578903197350648693440051276510216083842588522010518377097944289278756554530365833713724930700354936362966484702007250408943042474101533911444637402579344615,
  1018991465657656017915602404639001016931394668935316061411262391144897148806134576663376427050121025540928292428984205028438077663275388559987548180743918877001330088808185910759126875155905332371931763680462933995124034058768372757591681853354869549869305735035785243708575022115771973290071820056663257584060845485005941498064168806271153229590914987362084979092825075226225043765950730542650996791894146839444948,
  1050805028005580943534118981952925412979533040116378110203075311987196551979079961475750679800808061621087930074851168032267096048239683858472350715789935169291162659740973404988786322769250291185060629029806876756031705599963020743669389194148062994092248807924600788545694831567272665134941511582342866524270405594042450783278180246179268320679008939962573975983467402392132450085689559603962640071591967851984017,
  1185805125561712368078119521886863977659862795717106860591235549066427503397376990494271436320671253534184391153033072550758868417068213992365878967316531552062227011158168156514850561703200715681152342580707886822037262202346240802980754716008358174116610309327871732455659626745722465291328053172023703106416485564016057859202048064521294187531047320461122956859882399260806416194598036446616884203165032485676604,
  1171700026272737700056736102812357901434655645286293334791737260667314444640937122105445438285185584524034990401493166254401598343274056362313699942629259126201690732599205592711745105567347581868621502958820129712276341313089269212351969666719041406886567897994418170879712549357732538560570784103869165619433942407409810269310013639164664995395461679049457792788413448221738273754132584746257337295814636225182895,
  803726900005132869384331556112451661036107973422739318404412704260663000767441650131900507812299817897583023901386248918614209108123556891570027081095746793960111942207324796506729115455858473162590757953919192210055794076166655233629101825826096671529532294540791257399480161645503779166819060225238082277332152452322996563114664176449555238538502131234850012626979628072083171145668529242751801551541427132777290,
  684552669188662238697502048513406932881008295394475138883884198346154087954205624047072391499352647331731693450744160250576254348858470049844095177436762222590993730009155859132890740211787871474360785904717502135611907086015379969889192531387485011254920487782956013988010243235451856416436768066701480578146341006656988099839670385431013715860504811231177077010607830555429417804874451641040261068290183158806545,
  633469054269127960287080083390657478998631065950182266255735291242439770857215441288363896344811234279439075052946725462658686860914554695595320440470012540344358140445636839467199431151396517113956617268185730798086408835185389198664717461076037266983884731555249601155767648287016871256499019895967513155881677482157735415142594524264567129328458227962477601453010060915774468938255080495839464068035817095602523,
  1179434182498877667971708552948637578444120840999903515058291618212128353440662166247279677903028370522699337703573588894664220311119166014403393906972525933342576894118751614805526680866019351018318167550231717928885294086454310262429697034058625599728739951738615379330843835393121346889385792374418699406006021808857777105054202710259385769161055395223920994219006001657681766847116308053705427173261572049644108,
  1190829785717708058436155607117126143089470568802003165161176162246861863772574462592714998390415611105710067056048144266486636825667223644722937642319802682115977930866206463407267456958384162794972641841674945473799232602197860752846981817188606139158045154630046080811377711730239412691851791509083156793652236750407872192521425615572562135695302144487990654186247643342670648252427551803720028113649101888022096,
  615566534229782020750936831109458932943040340608298674059253158416679369795822411030780792905038780926413871319854397839739285549861002183557362248467805031687435887367055293851508385454447364393128363013720826344946345929539359840978891029743925117224395422058436494900287033495622111005194798370493381987083927365924929607692514840937059253265688620738045259649069172930983256947073086927782009097883444858003697,
  1190525178856129609492768610221217844435969227715614902532541745231504899971243756567715053020424969604016902827332045709268021852141022595931583944429353848941129617111064482157030603880350439286949731172997956855878312033711919888921761788775295854222622006845527346421680702013882643913240063006289419327229633763675051244493569363323055621080027408792448052892251396674960247642428394802571448969355635241064651,
  1172441196937074009627050326759496761876821192928391405472874884209061585055928193166238506732969082995703856078024200190593277274163294417204595219399423526692319555133751721522805239504742627830450821248602951201512892561274357059959518868787012757027110147670445662725960173972129672501161830836368204640616874736246799191992268322138201637223128566797286769749118680140430816107971072923443528868080370431454885,
  699734567566723566460887602580000382690803585372460491703264067830453971294047129538572746215515331053466127930538076188929080947909997860813043063586447691891919506526018575533122492583337937015834845538527084521151153453452272572760124808476299858885732614253468294474903106892466122169494844042146530812245448305459599862991326220259614714605572153609168129586689806218172412661549036931283340960795736620232425,
  642310328264051581051577275892071051936458319499837615025062581365456533371056221555979395837491228016204395851364759586557545760186675310995379621192115309617368502843406405350197153735081633528491035091908754604767549955338422289935030225530848367516551776868900206800191262659548744339873895471298702148509258844340984203041535745383050543677324731301741046181919005043163519182195581908788082810678142434611554,
  717762290976399015108174225264815000145900272782352407036108301851382489274228911266313914438075698823826107636477304846853052022247799096272373129110761605526804567195802262562937108028995193711958192944379156240786602316856220996731454904968689556738495574608290562926408498517814503689909765034786242293609946463685684848380822938718433100573844391802268680848982268628006730811795433273649029555766941173944788,
  1210110725956641791044895794185310527891285888756308943485271264840900434042620556180402342256784981844649249135619193978773606460467409381437596338141604626030288090851007985422826802144545371220422678552618921908697322706188275357248990961523079324044305687948496437838371111309832294815092441425958162313776503973987825529694241819442966909805564347736449449348405714977294269219939710576721515623457799457414426,
  1212930311849101047091446625758950484285690175076653902396002873039081377740196135476220738484950496393311457687207639948937130927442876328668846466590013808537274056168366744655440447103681350455584456546437967046377403966612349653735861318003153126357167497689708741266552164739788324333665046558473752939501865793083375754266668031943806441403631452078859930901231246556136716822129313779852878782268604994868683,
  669941281269090731349209259333065930998381114772235275079873677364036274444683983037124517863955212949277526409011707724940376091298505908610602610064154322742376949998562662288319092487642595926040840096000449278852810251414420204302046000660663824081072370475746806885349293547976845208184323228032085252203921787076918115693975082051779245322735970608884000364537272418754851393315859510588649728464882660574278,
  1190253150947962526514058534136297848636088890376927574314771782903661998843120606847768735333693404309735455064280650492414568839600190604968671686647772925729532850546656519782635163176329638627990778576051705888100433878429792407208541638677189830754938628947664297260398393064729346436511735471153058764750132389683257380399862698538947617985804692069422725412564976365027027557014699604994217719868561552013671,
  642020484252418587586914092203019327491374400062107644994254332476896894845911565461007376946469286355660109929803311133500160862466923837535068160008115795876040372235047684888081841372458594794415040096609998735256719984780049211262673537959158639678023596072148823245190237342950935203933814411509716483412217925393669674892917849836911353004820576579430273175999310710918915936518075967524829821202380366125555,
  858373564018032908602331844366104878219960333553372653296396018991491712793317698160892131007134511331557893427358116179394221775295095985044907417766278506181641748929697021014135697069306789004548989289877979063373903987555215751258812220281632869351201212278106117599957119721547056312515379442389547130212310969823823821111509408767230857652957380778842582670375897656201605478104778621150871798313957405921444,
  1037035770729508193834637531955958847791424646925619133039743280118622040969214874037822360187439536146305251422377896592616982447202545107807834158340626525555999413117833982750588019137510555929393857127478872067778620831541244068342939794063236369590779605702444482433130362083208446102206578438111459782711840545391411565840560267002543356611708194948683212326340615084521501958274072425264554955715948664165777,
  1212052786516875001163207807865678624821539140977139757588043172023644490315631226038866260695353956527566691049565086394857841537757066503271899086128575510158571335429871948422054149898790055195038227241631673509096559849333462959554962729460279987442585991867747961505452506175384445940443651624256386003498694527415203386235974213265063127268606276546278080818599192499701838013167605242488116587164671823654694,
  657032924694961318165591708006731030866622543765564284126550743327155986006174465593347309594352300172934322805406324283374188012611375127359465573167210103834741641735666898501608500354740397444052989257253157148109569123360546103328215688816794362106393071553937861696693772083051639917920988583714027873804634430129636436674112432156727018500356147599045260549927153833776483439086163721141792885773318039897387,
  659653483738940848816087926099421272699353928462604950640578112082513385189775041717074044624668921966255132896298015203729056499776739055449089443401526053555520071276825283108125948946975693832320503782858627654859362602491354907714659506683476528491196161803629120156558870208275296519930378783969822557798579713415974053119980982131204855918085766155583827699904136038630643638880345217057471699411649345644031,
  713994771787168697927238774488312596483545229311662833487833082242980485171477084556277908508899408842106328014765633171312583179754822395576067032644888113969413261211906342581408286695262109268083942363506375984818567856494859376903238890238378966939161544641938810846988259097140642300484833197479835436210721538091066010691092134970061753475410594341791874723394553090979835723980005155863974674466446964997852,
  988529714480476825706865642414579963649264684743123201379898508272233535306146796614055695355109912870700328393167352071072949636978829095368255515527568721006877639307531710610786574510973071382001191137812241451606637957798841861133221939454374468885845437468812101685121397411350106146356186137876686573883346341119193240044379956004574704251794362877420909727718298700923597552133205962080297650694093111687820,
  1101388350607138807669765028099032828022144614152200593182778207384194439980192882918545976769401928671621555251643206546962548735981773307370136538729763123329488860307046769978527364682871954931978147923128519204167768255773562515435389315559343130844372489356578212342035196039261468277675263236135086570012774383940509543618605193529268137424160620819900695244435068715858366276825399035090612485454060468761999,
  798239381023289507674044333860862834847828194951457948046543782261881079097737672315542445279560969444911414939378996392308039455311661091519527377453090378009937291390615092129060230031318702028086026541349043653325308667020040883639106743916313895198750254859112258814873143957564796772949112697340838458322739312397487879558395608101639891987228580857573251837048375236902104832519077253844705324172375112785809,
  701131989948704457852425867173588996710533783491852332865093254877079284126203202609505174659074286801561099225553412236005515809562500129037005929370904961873458764421994938176448358560087846102992025233517110622202943108424066945697335996065408164948375879906028045346219630463553407090220979160661176767701896860977842584329296802344246376354332933998847806919124504199459828508248066351754717985005914552439578,
  1217862902289859797984956784989661225020642441574174386487679122662853456685519221897245669760480706305864995776651194247292252910247898686771441301658010730008191579048809712056664432215750874688903420499610279589735084259818954590208908887426987908077830362806239335523949274140253941724126273643542354968620498149120281940937869981775403422495618727703023883133376301107491820403545238524267854260323266008742786,
  839842187626468375706731179891755523541412171412119452536249603346566993259196075803617317977622841787857658771265493209012455177431726611913732801654637413179630050997824709392117542806344230788185692265066888945284787421672292550180222489478607522661756350821617513660525993946612898197789530453699409591274607037981720133829806880982606026554477575086626493966959835288239495670766207260002646929356470240156811,
  1224323304120131407600108527941619897649046274541004506069166110048650657748572144666809350626603439917754332042622060787606304628667086960915929756787384924305100466393277158709347938887031182056700997292936115381472380079453136423918035372841711059912284116453758458847966110799601288722871335137921514689992951395227082726481936028932197851557697706854975237040201757262517238848263949712580596310186417614549654,
  2706141138133428905450949861617798898122223054134163]

private def model_packet0 : ClippedChartReplay 64 722 41 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]














































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩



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

private def supportWords_packet1 : Array ℕ := #[623936766041538691069252486534052248837767941374278944741306719805738984860444648484165794788745717891190573285627411916907341743563512717706411351468963520345330745711496975555480964359619337794665855686375996572980897824474312914381156318399494242109539879980990486921635582456946510569566044656160719382218725347243688131090910269932614928761794086670881563405304825965691581351532620762009318258529067657489316,
  1187789368791759086730636031785600227151851376771857096503718632245678727764870223815077055318056433800389434147541043414292413964687972592432010033321869010800456649819967226567434993869173575261545961662021966216824862421602295633109887015596489398117610622845800947037629593068651591243909641675439118942309557598283635339922673411651459460341888836500221088042065355755096326884052175078319748739841674510936679,
  751651964074171472609366834154740159197638318078929661299910973379662107520038554423487171551117483626824868482533689113707542062503879139165633771935092310961004009906052316480688609854785625851885831756637089980837751228887129543542280765080489193241767611726870175296314194408685933317051168161778286487528475913037456066885613456714819649893576102985031938911265543487090827890246438835057075853204689395377258,
  1187965522368774345314905867663791707226099103855633906912728149389693054214201663965634857419424091150147711906105589093369741703020674555993211125310926115469217161360201962944849086046943758719167035790823799609095977548522054530177774972389625544810444976391283668616508873059420407279083781895503363034721676137584941364145352566938691604189387863343164624982550682131593197124685866430873451974420044326042754,
  1037598355073454043266453626473536939754211823619526003165202623577172102321075963533597943503993144782870196673321410392662843749651831983426458373302027542017368854382660762489544702198454879512105280203289969023635034735954824067405011465274689363597198927729230030458223876805801097231729509545531720705882331294568590096028721612912260299795767078667578598894541596973748345109661025226255801922418654888090802,
  614333708943394374854916578503366620043949666062174941309689753796690796391274234339326018313138723146168981615234856447171822485680312581831151926869152918910706458709781032783946314870760026482448883654688469767283169709033495112980201487308591996163287927304230876765724524695423957819020361415570256422764397762316086438623153772913847249333869534989733085864008934008104571606258607051843339623540652667476178,
  649960143369541161391747658940721680617612973784533242880134723459354994197337518010744402382505699665546080604183062430186296777792153089820197193926126259541795974177022361068878124293868545112050981781552633811997116128089998968967126360306331228553874720167466276117645592012819743051443514325326142785762985969526643368410334908511315007987930048401544618465571675695354308909779875076797886065297934626220937,
  1162340617994747230944541648137828260261402921307576490051552074140293243654430301053955919063813079388576310944906933047730522677309567665857291205871651644309849877315772615583169884129705142299312545859866446858219898803041187799518409276259787737866720822591539251951996195630189456139977004772449748754732989934437805252231193589222919779359009325755430118701408926930458887611811645330941809359784527931330477,
  733557114393483698027533574821057706545275903012293050521745390402806457663106085341045829124771420087195793155003067652801585883414322287373906219355299405085553582864031189560919785691096708151489320901443854902324726986048954809794094332508898074589559539149964197520537513529581938562310790422570544639479573551675979501077560643575747461401800121550971230243497260033664924352552657610915558668422445533305457,
  951978656492487772532625084680919558276822124768779444730252481465986432101134567803673814749318022414214822164724438808031694398008538142050288907450621006912746146330258756435233226463459664485680995848628056705395379441271873061569325463779427303323476248877705836370431956827968437782471356418691381851904411208474411364311952124822654028920973701291214953441156381586607708175140072861174758543745626417939152,
  688487396626448801033854327415444046909866258860558360964310781514403283143565524673108358793432646843984863468417724689609297308983648414976313211746137826451273934616630247611896251519065382212586047396291389608625246054172715809820984063682851213717367544110492601456723604174329446390616466705384808009791512708476200506340813973663035735982321220924108554955403427252519645805156215701644710964235477463257836,
  1076672341119866269218597670185880224622284006783176572304021069097796245468265078338946369213683650636827204058559364215110238478134927512073619166230901452114598387594631013084317809160391305100842187135046800780670446322293735376941714238869577895658665800265633084679324410002337108722076297405358270018968939233539077690197131905727910236185407889969717392601925763229406388548663996724363632000896481998285765,
  687303549750977346668638387313159122584670582985670191644283024167948360208026009861953915952197307312887350508330881392830062634387713362701918150065629939409278998212060740731856152174933167467506300361415456985619230488580604185061690863841636418987757926081615751812291939650839544660857213788495870043543235899697459657421420078525949281171531948032731080063819276165831871960062897184644355589137073589650916,
  649130465610633408196731406271385163342135052692306429615997328554550588591203292073443433000230016293237590544952993494345196665536559730354524676869152073949645700655765334352805230126274872530599619620182800197273716883854442848556474000919101420000188302950545433233304081780588687978997609167485162942970342557489736627645787694634561114729038964710459074143886715791201074309183289313246059575095794834683292,
  808259746668869104878563558131222454466515100352601242518731172284893231044927771238089219643217155858568841147783450863079835271542108175897723407822714723569138584957541466964175796841923347082004390096403378527032705994095725488762444338792438928925562498711325025139505197191147842024611884267639187925118631332673989652214326313689815940079609949522569459696868142392541574562107506307479186637089137823338452,
  769562907378215920610318736070268873894415273688850813718903813553886785426018812676556204680786057754026935543207423601293920438928789877269452969223582094745657864155840907593613681644191175503513522561286710763680957917638062642072633708206493185699851990695281853517139263632445569989455221252066109030564850697610674134115412416452640541702601032030904819843727275424773534566953504420374195095427899230038960,
  982488322908822784110940868511836968459536937353790594938909662189527115120245216332968426614628542771565308900015027568181936272614151364712960402182188820898899351905987696802646751877421386795655974563419479576590191712718242473938101480311277291475005609555914336746945163325392924912444147860910987863297048312691764867764606449861485412960412249488483385647638714896387949245126362739137460276942237222726288,
  1156390234212968815537603033385324961437268077607799570891368518343540643660854924059785033627455668618844613787661157998854777586173315911669022258463241065118065880444940916514483037230105496718335605072561266853117130041997806073556764160319340780243344055092319912400712405919845470167045327441850848741545004061088249812724889140047672857667936196916959022426661671644468800876841405174804540814650352594720810,
  617250729104750990182575267526717528653522755420017839335807872290306387364988351753921914175200314594030041373096057417916082019133983509258348767322298395144865684723254819063875940345847014366269711813074636533567350832630898261471704850883249280676019152603016651750459309348740524061489410366194190377427312809246289015775841491254225819785731514950781740294294191385496160504602642378084008856243535515401044,
  1187558019802381521775669881359976454358389685611642103080604572453834193965867945347421354706755524754583366834948024335850278183367733595583062910609871494388486569169093853763382742712262207272928800198344730218440935918166143845108287557117076925685838115348729491455208777278404218187024286480838595708318737743635456328113591373454704494873591565856734134611206665171062109625682046780663818686436780450103720,
  619991459909427666963057132036337652657316243381925364270254902003092246474293358114137137932163508600058340826005142065536972369873134575446288011829160789188011935171495383300261341084623984762198282382064611334431959942492185667348469518133252494625155139300630280755591277747254184029813597869125256765923662120052357410813946084546352200018605863567576711975902978849815315976490348748806944324587005294733989,
  680324928367255531942465289640373124473313175941418144195167012436472788236112931753132745000968382011707789058151372074570385015290232275261980842760822411345335524745465850631877153412625258007661770660391643679867341220921007814532093559084978282071051767430274189496424875425313185837257374142124468681676836613604568357729381777620356283287492405990112639163268829217165376499675308103373591037153883904770915,
  649908856039663179278263559669975488440621067500768723194608680792472118025719699485017649135040166072195981272946148568910059356200744129341879796654786704647000420309246383580474136025984538090416865168145242257922868397652234594725041953158692269914485130600288217485110291658145400036150155633411981169637105228333486206601593029002989970642250679874993459644176075415541438329114784154361316653260214273155956,
  615436612230582051498045078977982154397320996851900043519088297025462055739735594205636459361371226837546340089542932115024223888453081836516273665862471297870236273262828135108742844559417845895648520420901717182612912432745032487345747707906856737516119787884748610172430481517728810629302943019296924496563795915570624116375446405280935815215831784924107180400534048402899747685016942421444218393966501239942702,
  713494774798705983161932605974079299595264923947841825556575769101885895074006296285254956107413307458502738755526641027488492507841649386463259207794043659188316898856503106643661181469003385765164814525710144400049858655643095393356231641764659294686448763077497817494878825040888372180981115209175837064283945603479036511626985753088037091176121549815508077108527821831393786048633573401261202815552862381456767,
  1216607689382706450963290783853549708186602352810455450015553503373591411700245577854934978353167678543580387598863143436596162272073544103262893838520230395284160790751358534378548959841686202647211362706665826675559254714943068108576551207693671092170827486692950062507867288869687541898276393151402465229542371796879117291105570658424274538746708864360363569726559105198912616943764808240710482160442574118599132,
  1197552053616986049585906211521608163647568039916811821957071481258660772916198777710726952285523702612053685750601710795172837921860872295718550763861151969602187149016523319419725233363138901194208859491732795355431431582433812700517908409430144255091894324986892057818596922618072862359227038878717171437276100782406800926359894922961466669593964658845186654506191401992947514052889110433782670928481083056234737,
  1228596970222258346308823881886159320143809876213382942221107647930573072004888486187001429049691325902876928279683238530936948946730637167235962289732232313766402548359846811237128404716836103347522761706492112658099966021875486606167544698380071223770339043475796445218052839790379280701107067669299554462557192205949313767386377562145629892340824345497449268068361342247220942046809849036308794699059361338624792,
  1200517191335311204837483584294192224334810382524805553710219512287142564558249724526228922110289204887501926252619585940796166881345613665608263169327560386506566210494673209369546359811725996838953151937594378755223427582367044684584215395222701866371607834277401370783760620714541820246182084760791599266818368776181503804158903007349821506477814526784294424135517666466530652473631887772531379692582344889095972,
  649271127204416952021730557174836815777440875898733235702340855799830609465748273636641044240691647295691581969223183615715517122558102385946559298157964112647567119920241991869085229957073503927749816896104136704344338207478528314580718261801712980643354919572287366355410619774698297165527668816461875815698701206353523809980328604207400385221393567631417921656271839994861801573490725946158937536306282038965387,
  1127291057908196321680037634141710884831902167737852097304871656591047361183654569353963866827335833073607382398150102911597942598860221913928912442574269638001278140068980803371568354147132383304493540247928244883180684847519243148764963976942286626197641218291115264193118856106668971724469395866486025984069859631173150754010973245452817884676376729004540448162897510853277123408769081512317391260300138736943349,
  637579609729785292488882662688312759890222929076750249326611214422159215172380360768263163127667629929880763251426850397800176279804677992990227897502383364468773201273008359056078234202147417077417266723419767223454223843102027040533527030076476506914024682201131409675714798927910783511724904648472601710681341055338730424412079021340004147526816678075247470250552556930667109508557461432357977912438616602395527,
  768202587351513851111229434271953179037983537596691852477810677502904539920463094125045020162116272589145804134764462021715297805452151835545834586267932472776942884596721031023873284829952457421460676980738595513335448846601176208024067189336567890313342337332947767067065117619721496386601647687618652981770930661121132185299335476137592457976481732716992216513357939702508938714339967559932761902941553837289815,
  678076122006450305538522982237955531001776208593463735591101699023183486634225893958652957073722098690505055376247286514845394807117184250735529111303184922878816365525915493443792888501000868096155863653167265962277227148757716772734970686071667219740760175479428056742148913040255532375175243346455073102537406871066498658494882607565317587607200287623506751826693677943470541856508614045822012094181283763569300,
  829088354908006341642461934621630544454359424334585857302930812382268147475588445343926630059164554757681443946101147477463855206197285450198249034479479966109778181677814774007058805790356640137087979320354512305139708864098656231090124819593561449740623477528678089035058052678535434246756983545209296795472759584133690638689507308641353203489659615209295469163902753234383984867902310923310317604088878430578322,
  1187569262873150859912249002898930075294660901816683672084451298952211565363404671621933894452448995103840148433985002458318375167408787391123983384221949413107958489956411697067935526649883900960270646729068864124934423018940436028339846381863326476358142014573614349354048289272429222222904321697447597471356957579042137598106317116885120488443538728627266397763901858097153845547047870889686417074536156963572886,
  673273895778156864926377304215418680301965877987518813410782955862271066187373667040431071014057151085116644766817577097485644479839234037563644347498158228988611880020953612480946056056233371540767002118562734135221276355118480120275496994524130378551646918126800432868194647444243941046523159877614547821063975972054060082531011732382637234843388767980236079455018856052530840644781998932784542161009328747374927,
  663738149484104267713031413945644105739118744452907714453192161556654345569562440349509458194661550343637169875408572591685399889454537680390927826576433903569068763152175336527200120662296882763702615045289529194846362535649398758539129680825332560848645216870448422529367855234420717866192705627688880755364867419425237499655976958845423241009494485030395728778053595583697558531803702712972082257027152299752570,
  1178472316011626179758816415585655463860109653361939730127968886942747691758030904128593782868379223174916350398847681448230878540649349608436765091036273406535818274937633511616689017261113578818883450613068560860422379795613454692458594394814213050490290426689625898232032663209988349389386350492804336195873511413985836252645667791719746096200852342189458186065474248479820802398925151452768834789551968511810997,
  690459033516678304170587195049953777275133435507465995930014460133559703113898086713394580826843682132120221510215397480897637879868298978150435059974755109984117744040095952416212176504543461579373992971021015700569357362687118860882146125033945140238449572963839215822256363470136737553034914624790784540636069120559528507874488900148199470797917353054598668557872861026731920219695787213012410580592396601180421,
  843181762756118487531174428933022519224111917820355152072904323856998535114467914739830383136439802414339964956961801864793045594500369894878095710320550085997802669903523557248157066754769507686126653985706481427140852129000587276623204729162568635172265694223090542540515282328672666329212379301596176614346041138578944750726962861199738489770854019746521638110726045564647201406462073095640417204321045453754147,
  733241957692674215504509896049582141287935252369783539150900007007166085391459206877983591985887566283682019631547854928962561088710677353990823780034319180363495780582534461611778471704629765317508638143156321494768145373372786343464452734649340170373037722984778801150207292830945215368633450240789969882659831184614554316804380036197361157343381304442692631475209202182077103254350440968727632509242421701098168,
  51313997287440681526827809]

private def model_packet1 : ClippedChartReplay 128 673 42 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(613479209/4882812500:ℚ),(-114029253497/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865904711959/5000000000000:ℚ),(613479209/4882812500:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(566573564039/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2500030278871/10000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(1149300114953/2500000000000:ℚ),(17370548801/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7977887488309/10000000000000:ℚ),(265869644961/625000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(290696702581/500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061018399277/5000000000000:ℚ),(1273363075767/2500000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(1606044757417/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]













































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩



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

private def supportWords_packet2 : Array ℕ := #[662166630744231885861342144710949341293829765851262645188247755782046295581195992501656976276633677151960827427680493174731110091218766220026196525933463182500450899949481268033753789998798430340687374411216852759631352318274256224800929530648301314217388004325063289749744255813735716056152545395340394841724709937532389123037371324373112834856101357864661254095826935885622340713545053569740279682418803531858397,
  1170590180794541851426312258578198175366777173214837191263823622996425622830142092647016553842782968820418156908340732375045161359455146593421223816306490869578710370632920367688269520899670769220867150411208204354667793806806685224942149928158296308239251680260655250001915106318859095327273114944417214392819453234981384617788927777816599747484373284686289476690905487658182215539252430716766350108980530736488473,
  860896133293576272221640699457556659528434873097962032742887621079581052085701315196850299183042307613678732709981098292785818852571384832029116212891121437744271671971200029319104608990674948009942225845659918464951536085549971947710510002240575377335924872317888275160880882832778088077620483633932153197597204416909067741106803033973678796052800555357111193600213186290374339638676368078527204956808477208101668,
  1195179223522675826857735152940147994875035564154678833034022612860708125344526815032198986465218313788178212278446946264210991690804100295888352009980493375888789466932039388319040280483763016153473531447410175256022199763993198080907365178763537402138220895646203904995496045382283536836002331538629835774777235202949663265306811682741671595494587390640439525613491226222424575652308194990889463915367517672200517,
  1170700786455390564943856515439288879215006304205454242221779213325447717476051282298506832106696279288112127613057011967429105670436739872905251279920305812611450195777096869318797747083488055919799537580055233853428984755651600769863227971873156810340238977571833508767432847089662894590591381006078099648563218805195332414382790110995203054697602993917036846351705447285767227603035026503659848936688488632893038,
  675357656059486080726903086664944461069591046455325252135261094934578195132978503785735482136366382052379980722864726575431074480330868768854861731073167243149611133597726194742366217623195212628881553946716886782662315103144480013690414059142571043382553897075997991500251703688530168456613912996217312005082987241105428504903316467560400272899225715944887871102324610871678199072670725444344887663936160205286539,
  1184658012143721900110856451092432473606757521697519456079282973548768565665213288739552776764165875553197828674673688288898007704997610649785127577627244129501551747678173341618843399916411906026128702974045487048127998133025161173912200458482909249263548276562448158322855952747084304253912693087345736675600240442853594437344395040068818903552118393628939928733393101829041694634431037909886898460404926876079881,
  1190843953843262902767422956649948811866539725659320812218294152416270722041320393803377138427946976027171230011844602979119218529916887641288495008395384303196395873056145588179729325609053623010774515211871250975118664300691283948322567250122008600345443510929195470047383386412403977854415394608051769454324733531380208582718889104603349239711149834421041960973625644701924468068717596673951085571381208038118923,
  648281318279096822285396416631651680290460309724801738024668517971474019761712702024238970198968199657283371246266893536109966182577069985492784684256616910477558511013091297486043756903984486682600186311738078439451396437501288319518132286260103640197164639113789786686794771727805785569933946546426437171491713468364693442581509759624511211088081956753649199213167586305930178698028666791968326790747088891383239,
  682481583524970965069086926022750487092107463274704346528654439221336329816754888960548612921797411407609962179847724542120849570961483228587099142339781053716276843174207769971031752641306708675362021711997737402176972217220973711855435516966075115894903275326801747421935042945102796754781894351680946917411917112561298728056486914376094852657361882632010989518547202766906136007255667822638215771961782065742910,
  1212059360138787627058793174085463573920214092879571038418070091888756202868386967419634125590227150621839037739391459936934118011567584929778329460283129350752300565261401798100325441069258819847009187995013683057046142032809982036992485812089662415598722143018123533824561478331301244895626172744239508578034042093387455775649588828668356514690121617667736867166890053619071657600499592788275812029581536752114363,
  622382112801130809147687932619742770087645144359078065566023466398601735928008456156878930490766169290928938947285954823240772252846173821594818067114768365503662732020365508049242767290753677916114989340191976468859902789466227777896563503525555044786000584063588741648099307864497328221795063173060114002166703572934923637262008688202290650940925595537529148372665484846445412981837849640309652871172309176425067,
  750671531095097194361551420244489149189403117757284584428815682193985244184320522258353063696052969288122761808833178804550394543105940968293453980727978328281714659383686362809400483981046968457796521107003590544751720922907343172673291784345053008429979315185285028449638679389371601613059413034175184689768112477818187426519069097295593557139673695644977692067323369045466834221244327965852677338860776749287856,
  1191766254948238147531516402972530316129071033607371834287098862321347806781704851195091109751328091892569750642084659451661506320044972648489622732190997705646340050046320639993313057356580709272107468211926629651834977405320094838432211543774253660998706429209104508262175678124656152843528331873355673007042594848076249857879698164141575550161949252338141264551117691472621458755999883506203418968593387576074251,
  1051173266519895047889808571861440229277453040280927073000060509626229964897889615951450291648207166030969471393259814305830189046804359415407851595283797749431846060484929727998909986932016576866000242135163107477914808174700110710963269203655970545784345804153482562720239335265453732431189105294061327772150184715913605107369476873722648700862616604844385970353382944075350225094614936024259803506150251227125555,
  919444221875494938305397542953435512243382393855506490480535789673436363648359880434050076060886585965002084728902920343911288106385796840160639618456459908597698015166171634808222095143424503186380068162486038097652775990445982422489984610061255001772512964773190866275980098327905133654536489097319597461802939900379276149300970846520471165863762428002282223458229215741625820309423892936496714209741986362466595,
  1227600139246122476170906206005808021040965246042482973270635340045798335153366434685954375976243002660607079875273706980522865155931836050363115715593021481644318147598717427626210951977456804724659206518353382327585753574452901412086097449776775973833957614181766540823205284736884500290078942525941160139855496349140106086486993515156303475866539590454880224029121528068546211970473390384298588907715159606684862,
  1221748847829325582896689074394127266873808145952487024182286722822210155502452400952857478310557671809435257834745918070468587418188680814657943375395205780253406758654252826515270055258703155458605662313518451817189558460176796261744608370550513920474047116611594884816329171009436755012535159798835637780856249069023963346522446741093635204081447395652767948234012493908035285507740905877320511664472116164241333,
  1165007106757343158638146907452934078003221902070462958506672858283671488668747507304740804288131151140067829817824864213129827626307747361200823777116677452184161313610259498561661540193613834335416247353003445844392938463143389838040423393469777931191327821305539425335469377571063887843063416068647629294293666822003262876550100779731302401337119582083711896376584610124607020063805958303374619403501150905161827,
  694467498557214543670274394824009865804279605219245505040100898227534073315867438350143747434235776678885287040826404980470140774714675738471534298364382564898545512618501570663968456956791841560606111834517770591197421736730852657997004899666181771596635430928253657641729839936529598737677503886857977566184165438966597371173703556892368969019881900664292333544361838808344136256675529536383549845806459498559174,
  1126385056569625464124203165553828265850838378106474218048539659235468334446934294878657190159695951530373903998605409272042922825353823906906170184061358384504423078379191580981040589910304628951911708229095241019410565841114402437841069090536485098781971406969360820773209995167015728354424378655383612939699326716043853129461904339316142968692252490276851710024602436101656540081297420906238216374589751516672644,
  986513117675382236672313748219794256532632722885986702037837205598563343249897293167767652958983414838600508890010485827432884750055823529200227570152354353885036931811647230752968425124344530131309342789115837507913872176549814594303450195670296421422653603042575997896777322754790028009820706957408376482275966145517894184891586771179761875994838079594320576381066662417205251753706648248439911394145691316981535,
  644707328849959807218346513360638460937144878640986983821463922431950699961542233508022684618134707461063026190651388765074407942100328202711259198360851883804903299348052021954637542711322552669227154560386250196878894343835772275482566576150106685359657892395513629248263177174116499387538400291804516067739499515820971876339650576075033055429845700554856745182743680912601985712229600699155945550246533408329177,
  1034788881548877716604973218390165873896354034224912138654543020591518834652755343658828885420684636968174153589991535588144324933505385680375779238681597462910441088785025399298536410411565708673687676971394769031461495530765225922967429327820758501003676660077650653273723188998912354547642797384204134051762244625290447433930532375646090238638839439183538866112094818118913506166414800378531818056986357467136635,
  646606781813131157019797056961320067001754775715453448414047817630535843076578211504124357526906881539899879080518265450570303294117796265675440405781532584058805107904279134967021638138732250902230736853780515402260231019147376253640140706196650828098621968289445702923278462445101862216555261963217572171178449082639976264713824065910590777443153887678857852382604248958564154763500142408290648045277310677957820,
  1157123848089495474918071776987307851699029689836730381317950393039432094792851915615674074316720810038620379436032753711044254774438591467607994226417830105236237547142860212058886329263513063097942123444703644689577523810115383232788800190633566257559249322247929375192039655242858846348513851061974362158421644070365972804552872733219414730595204838068553489308753312331887116451637775589025491271513291251661390,
  841935181678334438268563883425260291212739296444182014091792327169362089977133738807690581571428072214145193674343924767037296122456348204007303386968676929153540780045802041731837168600453772846454579243728881470824873510948052054197819238706019028133545794669478588926706623533766877880240149511351632564558968495830758561358880778281009765011722627002210614904373510515345954146009919776385346236549881830277010,
  644887125283963467569653620916873192098626119456966557600271884654165903896311082018025577206190438375800623489642019643076361878858760615595905923750453153609216539895639073955517256400564899299922767751590467884098992496588741961382105153369098193182197421251753081991941577791489326116262915865158712820303323373025195277668415340133840112552229964184137327243134768667863691237941607181964855893552600489633506,
  1134048959046305145125320852323839442773709850827759815704113462380323789085309760202220747689099541082865013261318115629547604250334096744639319178989652674133558857790077023856916866722668462506386903253631872656076918551049047368279201971938516008148164063029778309090160439836119502649884982797866626812187402609486022932856391311735222805119363434235595730954317615311346299106783398793265653004860216411070811,
  802436004106265790939424093746854748268546597582215220820062812235890764458754780212905691974238321917047908718182248623108062026369562999776446205611938290163287842377552480726749195231703023324662228158600377181119188945469757515142295711814001797166167875447318208865143277132561179602685988999312074182731992585712134300847491622479316483506819075638248510047400128285842604550922877801490332259203833604538627,
  662469672051553271010723113516514293417484473842492919949228752174792899627094209694581107086524301343745129238493687272825738492140153215142091304611205261149493696868126848388791773082817987105457859755895338365440009037218697951563192357162084329844694416164259057917293395223783918715528958297740935748070862365438684185578574208318088818128047362195328116714753275771661944581392294613686981908370849011264891,
  1168958201946293586980943313054582411924227477896870117352941342841781231288780802165348832212161892998932458042466248707199874968268727319790369596644961455691894226328310103787468622808923953170501206787885056178611659973914057022520589874540393969722943597837674375481501886375228889983224498286485023148469335120863388752847783153379471056538733793560553162335224021816291420776176844177296402261701522572515803,
  639764477652346771383829793951839024774845827027536290187184053210174010086465032993210093152893956010949999725924328060905304465452666818290586542312845144852977978279428274202620002172815999763502305121455009513762001830068699017405561511986114352387360490753121247508350224206232105766620988786493842549490587103354599961603130731151433285448311177779388333522845895425992397431001406114613149445672729414229848,
  1095201456530909988787317692974566639528097261601226205422147008805138990063979525883717330082309646188402229957446547742318614692337018161104647670010123887619394382952163625726272447444791332180112536160270241405898241030139259089579552484867795283511824374899981029636088324351084303531283938102126247599334362299389102433785438319683785667233013686206470788074076737484619303851700125571800216000358954462898082,
  1144192218929137128625132820807045392329891350442478022997558560647644250988882615906459352752559169808525946124122100994363346989681235340134624640107925357751388206393196131064660307495298253570362040617352559910042290527203723077223193135450421861186734177990271117204259091693589686346291700220482353620288263616216906413423058945368831917909853262327392899524398290470444789448832740761837259921259427392031795,
  1080678298676199338917745535138288943800924158399384832900692924590042027988792146566164171831468752910608345810507358198075687089469451677678735768320416794609059385156457774183514335143625879307610314673664938678517785563312435933316391994375109123353257114332638785674798959119196667856992750580572430886038657656061708659044112987282599897734800587432344020374769525811804007162099709581380561852523999900429828,
  845861209492036264464241723999449771672042815331865856757702749789560985146482344891122060201704794539105065802182923328563133164403213675262121284937628126816235376894253923515810893946781433541996369694428555468003394884712568704631285895808217977860743312679801440610270929085523100221717146156031970196351491970265232786195588625086279029938176311544273442213693208384154772534528153069602177184039331571119301,
  870266824342066092011020338000333450525838568355989222755392570791706268239497473917732274428991263787714339911928945154583604089953501737318098941089519342603465580524992215510533359711182115532447222583504202562829351880228557174327974552032722021950733840851782155732450567846731752422830611640028869622644952717446038744949880647806434494221147805468923808901824359173592517442853471352025657910559452245311707,
  349097472508937740089133539615806989131038626709179182256121784817800295259904229522218852740872721673792864280920958805861825472822293749982460901202837513686938452494916363987369881444035711548140235578287582602593294624680967530326343832201955346980790750164651416050285806536075554]

private def model_packet2 : ClippedChartReplay 64 619 42 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(-5680635331/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(8604629107/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(160411639279/250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




































































































































































































end HlawkaSchatten.MiddlePrimal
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

private def supportWords_packet3 : Array ℕ := #[1218547249421383182448344480899630325558070036139093906579986950541790283166160079327089736894162971067763750783661141462605526185384459770305766321544866824353938973505048796369850845969215776444233421969064072502335933962045894554328836805131349672869281146563799967940702374733051035117159038181447040428052458965632665547082634857715062594278465150268714900342591370735176851905989702747397643884203581588304359,
  656031080094832074836266871443367855992397617482025629730992502291941996247134484504491210807349476001476655663757606446381244289558510045058672522590283485012804693955326342972276631286308214922013737639070832521376422215826797056153818059186696347951851610577838492033672619432917193715429671994972635431469605404529350489537354895642409313277118775487986123873770680672240277588793154021597127709403841870776889,
  747271070859841838041597299333823221292083613585195370560172179994635631600217879395874362803472722347626346081667831049120344781842557040115304459833026281080461456618217894213804121394851667895848657843716015411342949966337278387624692728882572967797108649959293516467362157832560191714751437201934663005124599388925439169535175524504997538755924564092516873029703304557579188554140572167688585192473317369818800,
  1195316696268587501656250472878012067283142953575590380713929975198358534558118544972948990672898236753676334272492946798368922484434144490951627443191027854123089301602846126771566935367171003061969844062244334338119088605345618831828566063270917199160788727877352023179846165966295656607869963697946999808408391586028101027678225237763178370250618074616969789112560920830468657113726408898548801935775332018444106,
  669809927760262883286330067640832285335306145671701743302410303401592849116764262940510087102995903446169146095590004654879323609827602658889102652101344532131087283356501320194436352272271466248349927224387936029312203835753125179748842414066371249843336538852337403359778880602403245698264177842682356453472888972893237307476124864458618497615822567078667444883899585698356542140056900274788836629787033321445590,
  1069222044560296029426075791603352871907221377195660405458336777059921791135989675479934776530290056928886960077000023280705619923175769340808036701008517722422491902704762174153850636707508228540395367817066950220581188778797642483549086392928429146207453562247853947811349029643242910691705728910437617256334419068186258877847837274842767211483294635664397879627778941274449834456956710864401194571091822968056633,
  1121262727526024110030694699875595231039175029988281873814526905839194357977462150209026565275002827598447555507538353334695127478074365696437407535192344499408941665323718413814529604579160671392633003864503430710437878697929936279309833325789063134744911659496530683852198859450294708034387995334987168188348334062091494260992028745678815492240499886226864296629025377474904872000533769885866427738408345205800208,
  1045322515901248561757459404543297110213890097666761197307854759942554002295491846235256648739442287323404527829800084672608525473810713931800630156849168433798017917789906915427544038838064161496516300231693343310352497754911755574510009420018981294122789861703059904473418602341551100379766115167719340838602695474222961610617554424872352758859309736471182759582572915607551756929367069564598031906525396616449397,
  1070700564729699787814241932446382063362816561950075488852582973119053601234069347173450521747189967086132967889518056560213369271045818706319376603438928573232516387603673932949563310101862742151461527723307374251762740244252809485777448957938909564053487283663148762135272283607958604378027034469196894070350845870192860518928714482144696186132155615993753125287524882550432643314370805259024597739025371899137555,
  853231274617188659413541459359044715644247979013746741934130469899754572432377682880701312776542577799595537793924189367229534672479043368339584571214258129649660963446300743825087421019276628739778045318335452458748904694461644072126457140865747654302990296350106119263933793408146044644749154030641966040883132493312560006133695347520284433604024814828519736682511253745426078507718144925280953445263877695294589,
  1179388860474743443378874896541544545029191427707055403946094253546391936693166504492223748652240054645657960319073898724359829920828886628824834874707901841298721775153206968398142109232558604002014005395339789148512581081987718467589195762908548613014282424792621562223354733264254131368263542111872588657337660067287011018900149474215158003847555205938588159825183598537569580734130044231511444958310177584386344,
  615085391580820544259074300880706549290197891157649099794993644339845030648741627193348988786249660730696777387149374355864912465491262362264902296640970969335206242552767618725237729350923525585042216665995085658244310506244801785008722590132518103170441860423467739270283123348091805311333881287326598904926085266272398153213419908548004110975968859593021331563263414569265065482250819903758412083189901153701115,
  703990170718291987544760884659958510865654607763393091120380438870148254525025886913652446186018583463308498072132014469656615916908604761796830067482038484453949616339464731786161913229227698693789933785937827706608844697972393886278544384034519459854254962553428313123111099177610016243099590841852189399431748091043127965936195539524953331768884828426714595720615668520090794953107124705982021491748027354983890,
  819090916885098789525021559096698893032925515452947107885422814562089760870828273831576321914970358607193033430478891561685346360151972985623000716770608505571593195209663322803984031212022625297089395886212881847741752144083836415744352455697683114651700077465937450331191537342191566585420235378863884972065858546257774111559749010008561441042531628673119617069407694365047403304826723388296799199092463155735382,
  777853270974596267321617397779844186220515200203363394459803921113970285894055139464498950479093652934504034946835381116817862445379513976913333797015876436294485927411408194082855797173797211572745621449959622145442009584791035972616155518509797265547112797461444607200693128091004574883463514400414219656494587170202994357234955511128941096082279206728073926444372035303201749911317179279781003400218442441160364,
  676593466580718329668528141681861724627624351657504874158239829418426273531996215998797216138820490351607636669132264185932408812478978216017024303488405025947429777013249032192482283789700082280847044385806372002458984522147151554709869134845127556685233557521866244384848157198792752829072416202294737413372584324800521506444019013123347749322991005310864024407617243166817963680910537862322028836924238932324277,
  1219567451036214841029188874401114427527997539976786525802988578404234404358453575283226077145158083168480030903092688376190683236706630650721802748427247908390445263072207618133772860227672084043111875519039160522562017227393744352897774612938215856223699213747583830455281057911705520530357765416099637945194166651007183054877591183688478200475170433929787700888374506087450535569669678265602742877373666060780098,
  614348632619147520670564098459555043081491864375819090805357260431032585403851346453276831075159866640283930529387936775114959074016887066113409820681737904621989152706280994085075540451458885290342817765796953885940092119401750205371972778182277371166215050973151902769515796521390066676541123578649826160644783900180649520707636322777747888550434579460634501248189363437159941260918523747394213701065178474711495,
  679562389595803236532625169514979228280672505382067945214050228389511986880005510263983777354663792532168204233947807821985982112535180795471086897011273129959644575457694225337815277457547293376898036031496997913462576413501178400529754110624083284024960730882135313921664575622082795106853165514772732575053992885773187036939099250477255504872286356142500414559600785503809193997083548403282164639896306009281189,
  680195743386506198432877181738679137573811140712248009734715521854042881734665479320819882872225827054078743060983811019238315213591082278070611641436303268761706394036210681334250363245546564346087737154420594742796790986032793533735703763902282526967843902551142880383025866712410434435413861357515278683819195113445446523795215062709067836549326369829075205919805563428892184794026107855174875019132521225055257,
  650845072879756304230660379463775380979286073317721868606250245667767878251274730936450284278913680987734776861746520001305102851003735752230966693322980393068729212833193302241191860813326106822692667885253868852671561744292871636588481409586195391246392078601680602109697168213890508910625042362623588674522524187606173532756929387253757227618686113914305132660405244289999880295918105718696297152470398379968135,
  1153673138345822884166045445305630008313560766109462127182260886117305995782264326778261302139325043767721535902187615391583507088301543395758869465466096851135133095449815844224446583143132711217247147445237495651878808018379715397617361983472232433908139907426215267531843627131369328459779601040499025574465895907506208069292512610073753670683389397713513456053854265433849024994380064656552142710851556608105362,
  632213288447955537095936587339804921159883051609342419259391212981883869411785399864578742734312638808867529595765952006777267454770030766287437516592336859157024301444492640355813355239477753597759077200447021412498131548036423794586792422479325006488349689205749080779473921880947950436840677287550971212486259079837894272905043415143465782811947134554576388882635210576242704835225566777767923947304066155828280,
  1195919896294117832479435095633764014212708928477801828652528703455336608846653458546597994934996666595705820448643725616773822572157010397190788284851600939683462121068181782887998743366707438276877178802454095773442402998599732906621883892755381959474304793644085017957695833623528447658285875797463005249824104293510247229702905376054400856317715942866377415792734816075132342402872104497093092245154689192180626,
  671916782864664365500910109881209665827086248576693383965154167557573451004394699987603033681788505405693522562486232110953091422646565340498660942770170208598269222075432140619477015109486748532487586343811565922657495054160861083649103100543090244650884473933769896289829463080868713641391522826584870906714062119859896588731500845327945082867015045813440646759448744674766151134934565372117020470742807072059664,
  613168176946923863091038769313364222791198181976689579265213567263001911350373431800407256468349145690833125616753545945704192018734995191321750798829462615946025221931149932217971987769324051673242120023451182582199704823282864816820284153867327766144766673007302340234187228858865832149052549057494588270874935639972830886567857247489782451453606746280311851904849844520010506941890843090399154806884106734174438,
  1107288656923729071095835138038011314021726748345787576955915288037987444337859150828048049303835055274894486464011997237595074887872233411805886621103584512868158902246404968645960569111170883618617939005856372676829207302831028058427666920083931616861655449171604117723623498451274159291347393285897145911033819614996183219078941820071763185231806557165068295658301440017022136191431406258833088001672609173541129,
  1127403647713462356928451795136261714204406994621382146252683506845270263727866421572026176663175277037884189113393453769692013061833270774009600356483226710535087091662016235729310015673018532182227069118666455700507867471952710922557044212779606657721519527346884989193340449377601669517014522880247488871202389077511579016028647697558815351279651317587871342841433504476454153040152359430962030648603362353750008,
  782400838197259136447607592258440088836698361128451607266189572355761477475281642733466004018192269627115921060827468483565513525592482254896148873495126060093558018767749135360842559477694421672567098688296454199755363283605418501773853487469383450223439932916292051656858952354964601977434150127931601833873982108463304633291565738008274127326525822687015121043267169826165183933615571491186652477185523526325718,
  1228258578122265311495492093649221409327586840494149336613561386119109639876648327054510739713163728049933588746377789861913457657055857637894730346427552207677305762049015392924296698047879429631389509280625618211662657323637889768160163102901725816455324290968834905577971637215683291424351304704056842282019614244873131564773487012808910706587025790305490395583788029934445319014159498462080756926492743587773208,
  1143656747459859651193529172958494097216957589464026520491091855940526997185727848504769964800317411271336208094140853246445330618444929412195237846472972154754316712139779522960799134869261088063550369256375242645673589429959151533727021381910351680007280593552986087697761093002367351143034938329245430228861484505672881264725177500811663202095400936084266622651670049717101943624486878754183056164419149959097659,
  718065970924198193572608787771165290586670532122293223767783850208036818851187419499828183503317461234325864573499317215503696267852284547438306088784731954708186177529031268922089862311923291256096830055916458679704194533414006165976750805283904494698451158655744200756524711790614688712681335045748840143618624030701854390420905268982126555304259141813288828684088722419492715623845152708230709285524684330205335,
  1228341254686226322167618787208375985210236537930953286094451341088928468951286384794194587613736117646284748367848329056126024287104949741659954027205269486409228686081212748048765037948476357611300974209369161185779022756009736459734493693656578357939932652830945591350140321894388790347690298665905351526274148224829934196724322658142628039365496637565545393538490630232307924796740661482756491202147711105093684,
  624809279327069292020177936501344664126687014526395077816432777232722534894361582583696387212575598700054044352976669696820579456153951132275680766985760700675958466890873947566030331277755107786439841440203332848813442904985871037796540381668192779409224250412969559585288512766430562720231482817873207979933466413507050052360878393849958650604949858047555283659046574593022527264361367892858471964331760454821210,
  668069456379653219361518088414747897526166030702216422874462816046423203701656791407632662386603332083567128312849910591226830530029744529803713415610653410352548490108974699946579064953420241741584443092763914057196645389498916137277987185846766052059105270919520747878749016509725593486963717860375233068000785214731308080555413242208528375827318116055359177758147954831676903003002912242140198466895142252969267,
  1061737232350037497174721262345745142038538290070882813792069397830350926785773881131985959502814845635756277902224997618086555535310078377058664412416504376415108410416180217356290415901415020323377451491829566134833219273327413573230719097292409137930151087465419243883789994848838979497576380556944449713669112673165691180887724016165275727457476048422689284117234108634332957322015006848382347866765326265541553,
  1155605983316987981411209543438432590730556150881095431418084264108908235220526716151394270102183590240770066464592684491072622896356346221233531456893565735560782659149663451970048669462510477700919554990181426658602035338534852265029125599007149809524644994773360894344229214462012176958614907492263208689294773721144211619930817476145179607001247886771133878115370957159534838197957056198292179298367855795027519,
  662181505321398064806791100969868132612937558684962832695036114862279938363184576739818118937748570207678889642706609003282533772647540756701169664006405631784913365724565782548553394440444429232648912321578047285450914161591353402483606835863037068841461832963636762130582273388678829506460619619135192533577464111407389480934283477271288522826102779980336625686421174041645988480987494918846192607166401765733275,
  1187176768761783573993360803622818402264280006095020233180233585712479396777674066695720278842293750409000150680211678554652546277163037504911996947649294204559855796148130523849314071431095449111074608152120072599594360970050074110704157889525551633745115077383167611580584089166304375591756337031004330343079491507133745779703187969373852658509483673984246909513623837022088096096712003518628517621972213188046139,
  901222232584418508419271457035676877008760058195150309416694720470581121575746425442069582842295666478792489318050582790608088954515627159897013944905054501611545533093024668790179501246788867058252417232644470980662127799318991362377958520215864903875434281581632198818037411534063541303555333393987571048435463038630043798378248791557810165518558243511664579829303572760582068793139289881045987659116663209697762,
  882636256555142388641349578658394380783942478969702578356819191454573754295733301922454214410254345904303141334787277424130079828963522136117571044373087062051418858211819144570333939898119750380289288135848887070005509704992813101138832879360474500373318335262258645601299639814702290765930980038678550465142638949987382720814804342738054284939898696956400819562210037103966136640558876139773230037772670827697330,
  349365253109564137458147216119874820681163504172947785955713633271615658132588851056237829171523417845702523470833238575093350113176128804021434535885921569623137276142351715808014057539351144277120633556557065113382301742218307436955596101618162735412553341413329101083681774400536628]

private def model_packet3 : ClippedChartReplay 128 667 44 4 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(-226392228013/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10686984368629/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(497771118341/2000000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(497771118341/2000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1734218320569/2000000000000:ℚ),(151338194053/500000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701797271263/5000000000000:ℚ),(254263052459/500000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8766181515587/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216421563293/5000000000000:ℚ),(25350077907/62500000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1516059214141/2000000000000:ℚ),(25350077907/62500000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(34096853121/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302989402329/10000000000000:ℚ),(254263052459/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7047163655277/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5759814274221/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(484228746517/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(560815580403/2500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3598603238481/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8507642970133/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7230412759537/10000000000000:ℚ),(254263052459/500000000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030990597181/1250000000000:ℚ),(2120465407129/5000000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486213838791/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8259661343597/10000000000000:ℚ),(25350077907/62500000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(798228381989/1000000000000:ℚ),(2120465407129/5000000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(3204381949519/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8888767990121/10000000000000:ℚ),(151338194053/500000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5759814274221/10000000000000:ℚ),(1452373638331/2500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121931026293/10000000000000:ℚ),(254263052459/500000000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP251D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230185370998, 10230185371001), (10462033523797, 10462033523800), (10695531002572, 10695531002575),
  (10930664660319, 10930664660322), (11167421647322, 11167421647325), (11405789400193, 11405789400196), (11645755631488, 11645755631491),
  (11887308319827, 11887308319830), (12130435700504, 12130435700507), (12375126256557, 12375126256560), (12621368710262, 12621368710265),
  (12869152015026, 12869152015029), (13118465347665, 13118465347668), (13369298101033, 13369298101036), (13621639876986, 13621639876989),
  (13875480479663, 13875480479666), (14130809909064, 14130809909067), (14387618354906, 14387618354909), (14645896190752, 14645896190755),
  (14905633968381, 14905633968384), (15166822412403, 15166822412406), (15429452415095, 15429452415098), (15693515031449, 15693515031452),
  (15959001474425, 15959001474428), (16225903110392, 16225903110395), (16494211454751, 16494211454754), (16763918167731, 16763918167734),
  (17035015050348, 17035015050351), (17307494040521, 17307494040524), (17581347209332, 17581347209335), (17856566757433, 17856566757436),
  (18133145011583, 18133145011586), (18411074421310, 18411074421313), (18690347555702, 18690347555705), (18970957100309, 18970957100312),
  (19252895854154, 19252895854157), (19536156726859, 19536156726862), (19820732735859, 19820732735862), (20106617003723, 20106617003726),
  (20393802755563, 20393802755566), (20682283316530, 20682283316533), (20972052109397, 20972052109400), (21263102652221, 21263102652224),
  (21555428556084, 21555428556087), (21849023522907, 21849023522910), (22143881343333, 22143881343336), (22439995894684, 22439995894687),
  (22737361138974, 22737361138977), (23035971120996, 23035971120999), (23335819966460, 23335819966463), (23636901880191, 23636901880194),
  (23939211144384, 23939211144387), (24242742116914, 24242742116917), (24547489229692, 24547489229695), (24853446987074, 24853446987077),
  (25160609964316, 25160609964319), (25468972806074, 25468972806077), (25778530224952, 25778530224955), (26089277000086, 26089277000089),
  (26401207975772, 26401207975775), (26714318060134, 26714318060137), (27028602223826, 27028602223829), (27344055498778, 27344055498781),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP251D80N64[i.val]!⟩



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

private def supportWords_packet4 : Array ℕ := #[630873290972558523399175563116587179013892129677699817173630383282223056692885418835043387763340011424806782017727540853086813927914024112493552998163104999385453377826641829191935491007289114834388684319712016123192996753801737480514089223012275323386393136271894609739168034725225668278553482754940359601626461531703860376937896454015555307123946392918956693829067343383500042187648061111965219591074365096313777,
  951942623605560686086001094369571503891565208417605302196530278683906788416799012685330732039034958861992823048603815146989473394777398648296313985648362313637192768456325349056396409421636381883249670404609289982146760592518673695996139007792592154953912951124536375465885260962448261398117543212977644634569152512303150337540355652068042017736935824575880803555296364520289790744065988033336239848045502012537071,
  1177041949842210443269387205878314048722894906617648905834444692191954208481719735352444693198817702048808929995976864299183669935816692833518924220760441405636785548067917967206123414677428915364365627703176411809693533289624305148226342811869180778301593537682545975659972971290177344223400446058503847154460363840859943549669608281915126639625473475709779254724911619704001042101380916437701793854507392709931565,
  683381318909518889859287116388117096134088461151804100716030685524323252884629260642110110479641919332748166396347922876124536372187481884244965861901424916933908262854329573258755421640671609274264884410767911786871360687166825491118311007431424932667705213728429569476550995051277286078778390619958308954606199232343311800122972583412836517370339585408038517398612892186822492627614545058049958753372607119514079,
  706062773725916139960936196319130033034766588767734481986160879627700534645197572724156859685603854734776974193828317717675434191464720722061798517597179265324998164839544692459456647037460865873067884321447345985901483682759682311765674969064995991427342421199845158959418467437938841770813149755526906108050311159521296264070470173290453817775936998170817743700422899284816712054571295527152412723284496293141895,
  1039954713817822263428702694388516336628872823389769168043606795267338911691043095338620324654455235168331970357448726513394817746318068230810698136092603441526289050910135199193471363480924794261519891902051698666123122544301439447830480679982263465179407183991751632842960212646904899434416727014259851616590170255503450924864004870561947858695034341345090982250468734527025145829547215704023602643711668942210394,
  643890318551910588329061697043764333306024484043879597117072670958126622890266771225956468251105471256166151523458489719803860330594353456433185476771297329960654227432316929482410220308211850391418471316690762425859481832692911185508142289610112816565801142271672769754232208069897174475233797528539330337032588542915069153059625281950940748200765458061508213878344911024768614218516577653477706428218092349847193,
  759506809047662946408203699122664538433233240833978026546936070164882284262083296615753877628709097545872757975068469776551366965459521754017612280900129025513532096811047113624376886993139112321174531440648120502998399497354222710197500542913467053113032128365877561929658483916894062469870523701037135425671235062516714383560551961569146673558967300653425970282867123777192876116198809873221555264612877580842565,
  1188823664448739024417296863133417056285657494393186743113019378515615659030401727444914211952305096963924839110454409547582626593860437588116745217946263533173900829734360991449149985735990090662475325033711125815756742535844717651560281981299907462566104578932705773193360647693958169516007622130675703997108991649272636011860050835486795019481443067242367086615471988664643334783478809596798386143558559552483023,
  1033329855430080123886632679072065097135470121839435494301173750290780053296894436966433840753501983639577037386905422655859583072237940420288521021264934947798793713793886653544872041914913148838992926798955434309622704023207585553976827611796149389414706444711075977822901270748319192931238335345625459967064756171430340567012487676291015913201408029394778738858947430034268542760377421734334412691426493809034108,
  614965766508923532629385131974728500910884007106083049435805344021876564502501703124319179245621067860053813027034671879552115144294722030911443964031062237355058095369630944948322318423650372970823726581199672378995468150129037553040406599294538335932492460991444213570064438660850722435602630222256354130199467092432303499461179636908678235661759898489366461816897570682233312698294458879734673121596776318074906,
  617423699802771932404972720982328218003420504000627164578903025813852329949855744915462966158986580527583268540535265248489348423194071193134938095736909684868396786378125778155516334006402930134383536117976109314586142520703740243987330328537279084862684707229078373301610550622332250989807740514630636390084677131797065437751846246960341994858281074741592203838353484207269727803981284440021636860446701634082973,
  1046292160741245866738538728151364414193058123706356303318249337395911293571205294930587748207065187038902622590333493308326888791662317429367847994790779263568479682074777847144104064702541446050612637036905525934651818419914632628136196122327930750667443659017520874524473189316261448365429829365683368791309169228677742901805308744836417643964216613168884720543748646520649515818601906124658703646149456023019091,
  1186206509637445348091478059023897930309100712568433659582952452765211856735628583673956497159489749305745927460831478850811633184114959234870262956881169425567808484615914284159543193470717697975526273670090123522949533175029062243727988977032371851514395732259346740373951312495925191734376677170150341949847051840183314604036768963832269624503350338433113539748728159671769780306376735259220890188796378976127758,
  648582743288954764327559671666500204125324440751649809440214282360159462776421787672675147877671721141056910699298495956182330929549671107365790020564637975923800965241646108394314747849684402839481500437311237549878942024357364953012242859358376556691751364439009903921720810838628874809034920032951546231086691313826155786092025663515023545926431547570613330135219396278873509807239922742825072309967729323303803,
  1131066533121560655223838271351193227205624898280558446995105733570681790038131485220962913400182829488177196008561989015537863046428988975209838945828421973112694728300149294026176782747398216849269380708866525725136155376855202598208047064750743347721111841726709269100279664440714374791782255641974976833011590857972855792275695359395462160612100009148489339075904048957455596756174307729741440494297785877001922,
  1131013848999867221670660710862961734126911223571515222145874834083254266120089094575685932949289859787830666172660453302421565252869602607561605510674273848042257294840512919862101618327986096012020011169644603186047503294678060741865748111943834337151336217560108523207029633711382526337240023972616982121597142099626978931097616156528542898643590076565395834204229616371998957971813086223192392494108929643205000,
  1216051961409238924233173018171102239169883103497924544289361068298365680235832277599695774560836100606808949097060048142466353955717918883485096371175720523243083891548384684234060274375606933976927884097756552018326041487567949821934759811342540487120282271659132115089271684336466058985094396033514057621951880123611815715983576879489405548190622964773439707726196410510118773533740123830935379303371604552464297,
  683390669977153153237131399204477743981341345377432314216360052102662661467620108828081644788080755818147874373279933717844787556449885293210128447497832158300032423214684959436093709390222574251812089975877765035909154652224286994179225558019144672538888236404152524011448130397102149552528294945675051599104696042658929979806407744343396673334364950194787536960937491406555503869439823141406033515550729752565435,
  1173815727957845701906242945968630203155628437743516959751665074267986215712938773643282316221976755319358044412486846590931253542032382326066492343669889204341744587666904045452623979253463331016317358675295028186030647853371025516506459897572214824683728072716076577454890575423260663603016578206588951227944227779596920360120186595906586229824176355674811756408198456160417652339573235827864253400051965218776306,
  1048204737354803168778978552454024639181659324940420128698293698546133182217999835398727637354329999869286846874500525044902252568749586971022070343626351784132354429458091036282125947403356952166510290897243136521398317144481616171989374648453413075747466761216559001240470879784206813562630877216139775732794180587705663768310238466770325454002735911618030921155075356518662177659470040712022230619369479675248443,
  644154954993268065061478992565848489488356609966693323530859197400817338912873551718835312770090057970751467957731628019163038709407622297587934323730489096466180806847808588064715557611152931366827801270693532614147925107360220547199965085343549834373286469689913997952378288678446465552356915286737154748101889535129599662888802503198502699935953462602803087233299041533177303607277828657063922835469648176137447,
  681389543440442793420075167577928381447592113135520724326844777875302926043359804243610595027745631008897326906153169400027087833144246320706424360561181492398204007097194298692506622364313369854391552256475263936634892358404144682403797123474149718352861851403920336253705570522104147058451387859137281399588523605063114710652545186533138682599302719878770469294962918648510726812287169747876986068954377997016606,
  1103239710762860289248356183491822879445604320551333356667504791887114771481593728023769513268497171196032276568080996659224729184324184216525219043666630288133842044836370958062868863294312909662289800668408925938202040483582093006554254599268713822011084875952994021178692742197977114952448593150875115014956244688141826726060844192430853935006440822114308609690382522097681755553141031979604832720098765306931420,
  1183356020626818782006900829636037961678010282158407771073350648185817553058837173255134949283184079718512050605271605978163762882618477323637407539181211236549489816877471067648245430910513780979769525330983058660717688820125173709675061554120685483880489589883796760974516673394391482904436872627444666375726655741020619327199345503888598627970079464856844179040962244513018352921448023395627846701757154449381443,
  652952209610995358213833533410825187966003993673139237709705756601405058183932155025950789147567737922569319250071560924496572888538932113084161381076042970536312444514881961378043273147808184554798573416148525849034874291920486101845380339611171632952384204317360172833562896955166879105767648235183535597383376964125640943737388440530331426002910303492160957921486891038438470237117868976771704103455030867681974,
  675333523774670577096544368755785854381756341590696409726306674865118386825465189444876028846460461180373623813061520457773439226039393523485553196519393844960256546362361544009141526437834672274003626472870711426413190191435496586441881604043338304859703582649534811050082423107322855136296584797955719586839261887481051785813344539194984210492087246086925098973026423454335487225782751001481410401473096599064404,
  712137022880565983890025009966771546905684967670538073937208066600267842281000407035513387266055187036463493747700675637901404834108915842138066942570386204680331661531562413013419615044451262306009768384232173125842822956865776073616613261966089036310240961504358276888609002549308388646845868538744020475114256969397722236802673530033303162794155614062726486397753351095827195452947394289563877847283947275527934,
  651958425506202679377538520658403786502643853261206648185724224474963393663014559690712561371356234621333308646385191446736678568149643353553129411782589579251505966219030900371603092758003405553289233332817183679525491019545112641345942753432600642731420460803654568761966757945992545462185442187306490620731463473617332747046705885214782094934813374229997146245042037052768488363502401465324509625408191847408340,
  648881299565978157041214206160725942147710221087435124863605989051060306702235684638293220844248749321797620681674002549387003058879459855205699300213415705979719550277405482842639618470459235502419310825030962130794678052232642352305304125592158978533138213199771568998270026187586453598469791289507747911109883362787077220570580111594778306812014018426376403665084329910340860761079320461121060858652290707702979,
  850088440935863181659351976994059876533654500074220137566277918571713180496801831842833671670530304898246536510072460264911750033641009501029681443460909298910684049979613562507554461555312648248475444910717484867219103478729236823088639834932977933231585228495210261322960805339948405746893994099869864614020344586630840161379312259421842121264959089796423137891570967837913882155976437383169589822077340748410309,
  1222889449147444831472358445394985872299686394809025750750147310195469116203443561470064784615460660156439622262685306051701063626952671593947837825106319447970192300625376797437492767049581929410383249071400577038882030020301685549705790761972670701517611262901099887214837130922213439668313986165175872218243747720052641312978372386884557656278879986916314779168001897760315053930353832680708062818753352380620962,
  644072554889067071884176210062019250866211760914568951555350158404405041766839059960684803099268754300362913220923279605123987727888128174361552415574078882769213016821081487441912300954760580234733109316989770932271525736065473714870969669031043025317101479765025917784070720985354871818298353313600877022286159443137986554073179240162858834521594390653599947094557277048341427336667520787875242232642523474012404,
  861500503873342266453420590653390419845666787603250955144743082705972413453561368512824256228729648163092648894546452067720644243870081168261514514092782295821288771917352187279171931575013324505823571461676825183954180743776881060515583943594141558916797239824939243923743722687659858985648952359352898303957757354433656249706645774818989996795915411998334246390180351977327345043128550187466020976822966541272767,
  1124058095210364575178516201774674998621175729456295898807605332521319159132080400308712643225637869478503165893363262577217138840342607471997577071055237331750794826444689307859131170005448608089678097278262616750157767038781941101060974561278764052473599979890686806508328864510123715182708369198395752089369622749952255889132061972826236102965008743166833090552399652557354355809393793492208328829232629704340021,
  693019236298656156931068845393593705366496630122641297353494924453810778079385900895557917144375154075460644825879612744516035160899582142914804982530791390650295643491035073771936773210411952673336463322027880243941321254625283966618838583082966525205706423770304571476025350180164289658280434162510206140537772000069589989589490909071466376484691925103688793516572060780276404952634293950020692354353354962627552,
  711580176292723160375944266874850449464931271094996059515173821445663777166376745165015412533270737912910522137331602291183870482303559178437922233010424243859098814564303221225667317525215826601531965130946720238964453664953259511767932844394999425491084849499453651721867426905942209915894493392775274877224149596730193204243261883693270089645098393354709513623702320190234020808816135551527334364379747274572863,
  935492254143673609192567649989768307546260015000995320516424771857510284329851468264643814376993574364921234469942128514997000402762091441235714382679977382244839970946815803219874727818164288017470043012898080520334712172186988237298537407383790120681277912050231803242716908260236690313503339153083098919749924429883914351912177825739345663237943264551798879512723834628005119050456962393560729539170268553250229,
  293440071627988755566648604659342303085337035618000010448127283644860639679199]

private def model_packet4 : ClippedChartReplay 64 611 40 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N64 (by decide) (251/171:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202512974009/500000000000:ℚ),(-1342332545279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(45851391617/100000000000:ℚ),(135104415693/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(640107398887/1000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




























































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩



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

private def supportWords_packet5 : Array ℕ := #[753144319974588879888009230758584363759096951666667525513303139926517753037905168224122202052018673992992210359173511377142837545273072186645106110445888799804135075651193327400238771913426132736113983170655951577061814933675099041595702743312608604162950608195733774173844259067742488556601240827466538738292431155866458523769199681864189595355972038728989902323514893879508422759296829906740685240367776814883130,
  622872451931776484618045247512431557452680337808854197961974484586217326801734361548463640855951513119546203673106324952659504901337307500637298767459239560276047884000481217482494621279613480709011490823277319477328236760477903792578777107950672014982107401596610406129255383223108792714058054283177569367871054329557025929058696623351619861943652409186515584725956388803140503041792342735220474244327862124123648,
  1165713614378127741731286656440229625393178907056307469085583377964650508428124210801434722094160249207740426344929274943369115099818416390336964780384490986431769200543803167993648575599135852205537454619457616918586173145653165954645730902600591684175432906542170621612270442575265768144086571942322140964714053723517715144357893136146810628330039141150073129734466119673930647436091966726357318684486075051724025,
  621985312007935945338392884820746471877673711930983737938798071518252845612521851478158843331488714211606938777140558101033957475010194634461984893837219611909301876226465607253482874340115243513686462155892840342543412579032354330265935708624704139248577345965580602732764681724177792885431957243171195024453282711971743237908549653085076882308742561199611706795891214679320767919651498785441324104427544122754499,
  984891614054423014407542820852178888880812529512820417476903961041313854724350400901487857417538096463945509542013345735834429881805018323095381939974317570209901976748110023751003734829403663303189133511477165406336206611511620284658536873374926415982060415969627517763165496130958817126646295283583720888475078493304488243469084847579434429260290696365946797589068970261242586047174742122885126025143686718021986,
  644948875933507433966171281243923675000392456586150522796510357176419945954176095146694043270755452863809779290592436129686150316402733576444901968870467032045396175242665811374156790028018524938447117260862005521834827837359768157968240891373370875216888442707646287436855532473830977454406629226731254014322427938128450632459609835212164102536393510798403658234495745778849133007907429486456408827854744059330083,
  1167374456596619087171111725708445423620905601029149814150794713469356218803365147172330705148869967652145647965504273326827417270565940191353939770474377471832195572184598390244719845896031509039272586374991329089376027090011307007424885313881236800531730011335961017184009137160480252062699867019190955072562114099921541769178307463830206095736841825745594189135440023778167032694889486750164530605291632428556223,
  656887581535634515131727051713184510037730787376614218111084563162779472199241984069605805259700763272938756305766967171025926817648426152920746581760127274548335272509127242548355004798267516261942811446187631844022809807091945768523671311751107882336711774989327330253368734254689311531564233715464569958553016278958319205498458742197584667319382812808774414777226869413213257121576446870842682118911256507414289,
  818592295666089995087828207147237146248380417062860279262717175559674074766776855220210117564378478971391233157154466148273288597827644012318095768330878458451187438068918395419617539641949892804238792450745350297379276635380122641736201007300417072050075687338834806989926647734659748811642391928578718270807562643189504875627211940831976835419779041519067331414575437890205344560702678227460972731747765794589868,
  621091536326712909982097410459983107609935697986113072620175151855326039672872351398054685435360194036290058842178453201463310987711192916827853890792371322369719151473289496109904979437756897174502449351653291596764282569371387075920205161876168482122253820828700343845466191137628932091435365749613415279410276722412387683988877977925044721221159106308949727104310005185791189673950755146873744009491490743041885,
  1020239121738338605097919323731204403277257461324796680506139845439721381147433885512011012011876457023798104158035505755671398835502449994383393435667782641599119133722611985778787123371180647803675621138349941622111146117160600863356266141582790794449324276378260861443337810791199240678145570419793669193642009049616327498188254981150363105914781119364502152100864409440568321938827484334475996587883615527768760,
  647293979372868638229574889722611171024576521643612076056351089744243177361178157276041484772177135353049508713186017248911387542636549154811648041561851991537156459362160584686245432427747240924605439244432949763952002570885549687188247809336092750634785986578227431128838232127771367041668268308208140131821769595805808027023791752402699910878414520291027178885660566922562206038691153363312018005439558152399380,
  1138746248719150600396589288724187762421237936120843421833885694139139188173456764568619918599263209945668469614946795011689156776897301885141784655157999059926488194336136116325356776637080201785445139869731200961732957271944689381353863958596133165661106759057228415570871620760104516664703658970223481931988284767770274228572617804823240761644287460710534532296090993441848633282751135286197695264986573053475873,
  805778933816187150145552020738423338671256607896992426559492498741180349851739867811145147197524374795551832676661589233973103547544663103276230120766374781924871808913423027958794696948062599924462670273406951378653321642533218127436972151411411696283885434504520081128472978174059419816079708828005583568613924949981906690608026310246504369892849695312162659838050911219925117879649078426203438382247578048325523,
  987855160289362362268938459131107655554980016207156834766875539821435849180283520272759860902417715619357311378277554661436828419408872736072571923182347654054954343970847084872286635224545506624440727217251833739065055932869446514322328731409230630065692541525944808122484968249713394024072579935720520865102220713515746235086515631680889403443763294581273532409955380718946840932190686401735431916496109396572186,
  675910993905248966262945220755985614973771295029571779104222715696150771318420696947455821571562974893353170087780536263764112799384583725597738750385852267220026857274367090047226294746176189209743775959948992621428720018647362021846920168440778428223889861192753778625594131933293110558644701475961575441561898130148255896930607838277499983208968875690137843114412249473756816583178461908534310613856251683873296,
  618454789111525903223584413833460382179233667844884332024654521511202957314664504542132529874704371501965964103119607590303626200564283752084716896347503429233127462747993755583467078354831447031478878603069989342182044812897881257313310038037053368078253261617871639767880170195212407086841803520174606642216396500592732223975442090347089470235779019247519215784584008762561032925289601358450173940453147262683764,
  672080999233465438647549722743567462765526826118607316889289245026183971319051161579887012510182274081788051044116107913550025284930034821697426690798526005235351543978094644052321139886095844357438037600400811703439700536438768303223818442567278099935330696996197350437635155427606834437574852877753240863946936123782357393062112079092607077760503997893340383126907754288758463496270824569164175175654659878870515,
  681773583709242886159672187052344212082124859402934916478862005059699718579689764008518354577331706987008350209323871330134288294208810481726948538943880198060651223460030930575309220180993449269477790061078269572688855804177561679912370472755937604569289792043308269594353360863390338613537413439193005583068904914967243602505411950545403628878679347282983091785985842575218019527144243612040792892421653884003069,
  1044243241646783188130923899118821150173196349686542351428585007322695944189372783784544994133197725243264863044509723526816433798150751226144437101156318453576681600340849041637641071691311850344856675683903077165516725291588673823653450122274528093407352207620439256837941004044425038388816633926209217468586169831105101449076256421747662425229580484105731636255607300882133543799359101986697293861834466206260696,
  685438385053716918333688329365487210603656498010134081442220912031500972464043725217756170658979112750022972085356547600875943245057993752678768639189802119531113766953088981323003949575062579031658436903568937145004257060240430622878720437046868415535429334530508200326308121807984342286864832288584126102321238930210760810668797956927613485301313483546882057690798244048793498135799982227566724818223743556936562,
  729994963066781889753671621225275767310806042551737789886128654434701780473930791451864848374022180414472289318616980602056446001890729924050939487035562232087690850826080770433375047458840941979727895864856285177524892748165231743146977856888347684155214642949339978588898518634260855347008263760939857779241233784079152781948270616170739531222586940490878263761284043090358581640411350574962529623010168405110906,
  774815317437579160104682745308325977343433225426895592728761186229442486687885784054753604257362271185374870177529286664999231424926001970101526602561854905789844446925492282790569343450980783253262152234730410452938477359318506864744859890085639097280393877419396673265936527726710390814774846334044536572556518656518646371161609232729932854734442530072027500229509527162381428066787489341140299189791621847724944,
  749857274300913287838992589105043270590958668036346084484381811021974094303166761160163312176878286923626578472706671802698342162577359247881500404229179138142716966115106378185943599205692891582808784243384083525135936357909453728042299587208243990992297331788468228264285630586606978786711351560042409758527088600224047760834025945072954233231063402649382954546665042893646000468145447024755331576614688991214380,
  1129337286229364757135777179662090350715543298687483150187441979030317179317362343251453638264355549778030068530669378665787805778368286002900822472379846412082989873211005479758932524592784583062009403388683166422685388775171416284622266783757572174245007069024677132621504218013835807985723824730705161627106123164215821331261698710012281656246418890212865088067814862053430694440286301395361215805875802113449854,
  806602713873591552603897380188704604952186267074125598613900102455060437439395656033691812309075293586629447183844830644668768815731627829757748660170718840514082545377354731550606558923429246417976236752047962011341729992478428236334020399866160998755044547081466465939900897091331849911366857087084164042992880961379436780612645679324321556279414187607588898239178797944066578049026351616201050925863991965423746,
  1103020955252003208561727923064209665446898292167158604444323433204138415578576562315301651039151225409367657504904805083391520227845367014348678967977781709006102453188899322368250632991692388551798344847713028869898422792122410289398413732084748798000324058312061243083772977614066572690776900036278169151698892314131185824487691316110909090804622516905594265717557396393286291742487678746402865436130998312659104,
  669630087691510831753962308167943642173157774605221426660095313249326268001725137673558117396512909334663493479011545749892887062959122669224593518874392410983786906307362878256221776780739412758845377756030024781052874823023086689127833955098999935780863745484432779389942664942489909557987724009767320507053613016856697942621313366446740980554546934947265996697187794188315360407385951269938647811720167820487058,
  1160710199742670494467607346689295916645902245658586379024484802953431501380550946938073108023184287534372374015106522542575165801345121717056952572315353671040495996294444106010694524338619067176501307122585091613270130018785390657304257479185530346003133011853607274005198599980075569195320445999947799368097509396167192832115640935426950288179377755485466522350553902622387119341946818285184896629331437690337535,
  1185313428237823663208779641756107729444147711212008014842642881031038232145661369045288655377933956518047135258775208876900822895544646028179630354546812010599737581787675746706822627185280709874547773530413624888444284657760754671625871684119350845726685154694998689912368153287058653536467531887431420229011407766806375540564174366978565455271374537943213239946519079967977818183359932787725653763563409258120781,
  872021924928510673868662536551365250159122223955775213408027945038257806382924729937364549229189808413790936316475779388862452764289575318563572384741088180949453770903869214891920549779195852980185555444435901276676375757621087700402299382838972822886651662648802884193863194426894829792037301295117133900170987454088667631102581099581502947778670083339350126679103057580771308923271094366073578886230075438858926,
  667404345132161284732045648371749497345288468780340569591528362509454840348212431452469219832621238103277107034024469470158197950271885416279804978139094461207043861026609087044859786175794554516978254985303830851335578281992732512521021854354925600574081991932114563233408894550000498326669014293263209184163814853308169447046076636644008578052381139216819843194981008686896363549961028272658746007119727486031498,
  1183596591366919228263748017781329325374547774751130817698878358195844338393657643683366754003350558900381216916709266899131239551154842209530576110160833009034962722467707368418438029764683442157899744959068700534520428567036808264963595967034733318927355091156777973706450915761379884416247774482788088581458468724733530961629252847332202455488558734055598872477268109914454457355006226716300028078237204822498452,
  23405612022032893972436745054653711787350659626199900911560012623779098181329387566926478225429691523821473880564309124617144247671648261307709201411494145344921612501635670088737046772765246916116286868026576536737151625060812010843367226786894942742608066739178890167250195045637419619977235457113758521381518]

private def model_packet5 : ClippedChartReplay 128 540 39 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet5[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(71518301931/156250000000:ℚ),(132549331967/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4385847946591/5000000000000:ℚ),(395715801583/1250000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8678004648201/10000000000000:ℚ),(150227235463/500000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530469398747/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(68824027301/400000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(1596432339423/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]























































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩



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

private def supportWords_packet6 : Array ℕ := #[621434904661312211712197186048466520076993629579437220899526846487258035137976994400355803105257515338443542178308298237433997031302059657807455354498143042041814892651754816962047834349777368230692697241617373816239834511114484529947839762340668453599961313936130414312223805956774336265560378798243647405154327802632186622939473877861283903353904935362917582900998299237413060284007094608141831195117092093419322,
  626139008582311650701164314889272360058503496972808337862506890088414099425038110582426527202038871469011776385487326593740471027296445518608974293749818089224386751738934421471900623265013869958043440354124427410764505689406221055529500905612059482637685241762201361041550027887277067128217074145190183376790863954829516779225636222299906290674850234447121314907892479347549945187138318671949414762883158066055229,
  642861245203568792942922402806524486103661387267174490040359206492277169743585232165102660995200079968302544765624258802144337815169370663916633177993318962042943783756500478626362228489030675282759445782767347299337380023593435787275747404524523851923144315624862735510676393147027708629847916685357647783021762400516951448910870896221786385940447982238677918606142862166632806063968605446459959893866833122086621,
  1009375764411209817466315970894279471236187583980883979441996961738497807272841778707459171770282290934017460224968961860949794048734238386395097702986963319969333822056053275652041267945778669673704039404684651546119032475151367015251434838048271047831581152861752430797617476468060508908761871297028471447683940556446884519166225353588414212621700790888238704824387102235801053737108586691884473231675081779336784,
  1087804266806307749151079303733998855789838431338652838051680114427747924709013496881809020414096706958377257029809822610541522074317798420491252426343310978963252615116932781413201291145900007349739983202436438051538182181553007771665046599592875145865801717014361965726473462650326231449573268845649139236919805568354744365487041449523185558853672458293549662745647983496458224814932239398433198677690756146487753,
  649438224988587392647005509887781313505470486574049581556613491873489179375640658806883533256784296954958401746473228209355324152151973062440392244733370534245414360745837251187044627357132066953980520283482767062904634157910986192069682349683205851306779799313602856283757053238054922544923079048513405785673131728845200195115900263712818058756682282293695380534991410454921797551555261651715463619780501759400449,
  649486600754914193334946452482081479587914404041025289163585535006267168009276112283902520421337184237572473280441270262274125017968733220058519607384363377331224586076201763710687689105626290409082833288060750990279752037591951917128343067910218103330773760873254726391797441948414632991606844794708516920913902687717323004212833405462300373596958930090071120322976788535981750773334357003980880542136135270503865,
  1195515729070792913595159037394791043836006732467207270835905328841294426950038554382934094823193730980511391228402838452851632378556591110997767115057947204218018834322652232611544865515158442493449017705689173340646746827995877107616931896291348708988780690811211149226592616946987172263150068556448275463873812262101296259858837381610938718048634336533350749103397666614449840627245237329314280817579392066955930,
  693119409763911891148034846116197603200136386031602006702405509933715752636639685759829505616083166073323060599885686854044409803503616689517083277774951400598472627221448783958888341765142828669938921102128563347948215357248890504012770925702622340222172821555274793307012072549152536787664820730983314294475311244103548348936526525708758371574119768875964621530351962991017860672872620653293963484379874880446788,
  1182859918269980332975748315473160076925045327310211620747840482960802061978381662911150185300253066854645713672957449514947491297530097044520947463556844365959106626318572976136331904597228909008082249979116804957530474807311381088189128739425499627231137747044110356147309977685851931383215469920075878649854837417453723311550017269170516345488462808368855695877930749246361830079302051472385281010344158104971289,
  648095721817357632065725645618140469006515444762001501740355298870165706434035682410087664844613510300650298376545490869712722772817141390148846452920220683186720403505571630293971424877430343095647944385467276578587416375664195382166680181103429195852612191189553273588193089695972676809946745402545960179650809414780022409397873062179714303782996993550962116134088864458306114046277148013290853106867146968987500,
  1146980212567782396692187797536948155245429555684827282347485465449536153490507219445577900752660862122101775032498679595716962856211461786439534926755453200166173346965527069074246614616402129618597893836025517151266806593819731882971357690908620426327647119624604261701961526258969941891308168255337118631747185874199958727851514719547816111386407763262144552595371465991754553355455070843230995219872237662877625,
  1138339906820297277993971242144014732925505197756941815095881462703945321509906310348119172591614868307465528989835049926886425081367686219151352873568045794567029988268073175313658532559094394329796374810731898359657881572444366853553137051053448669478146444545887405353741840867209896729480969868929224835747900304861527686964672958376916427579442922704813676113229835806585407734571856300185946342425025342540575,
  640174690007597994188885261008515560702567579277484217502145532904700761819180001160616698111141917358985311600082030670610636375061885284066063989412659397483592252981855424896626902773150701063638276459496577655603992685016024929575299687011592042164122775043108997083934156588432938586267022347583133250285693104531510095771663959543168152519996884447532257280849196755797891071786431453133521034350401626118386,
  668639105237845239184363012847996341857939939026300688003413916396833585447358167990732911749669620093583549377341117475230135012728874046398997085197664861223130771960353403817008990945445547485625787215052789753645588826337670997969617040941008199500750652352336248232190832266486573083387591997232441273978804318307870326800932661664525740526385520799866162320517706642549637069445834759765311227923223828353866,
  615482432090539377285538797973948143556960998607160241730707157702963380665041137381100879696420702462693217069818006042197759109053250268460543199107793610540609226528656741625220105661946854310141318558642654654186995160255287510921288033033126859426116501158675750717141285548309368318148215830082426619796073279831836363215895928478429811313219879799793357959255115774454635396536501692996871662781802422884057,
  614397592188198943800197003189721671678556708548674563253008584160757223632049709604263587778535227264475420242336140065360329713692928070724287487420540235757240224282440522050533876488245571440617773981320016765703001762449736291342768343822654505329255560507702571537863659240656456603651462654857668891619361147707823337947323769310467763709107790149785176097113033358015595643721868910798014816265019098370852,
  1225690394891349615033035805343501558856208638106044339841044399477771926519958171651423089444548064560814663055015504290475191818999585280849291198567667273611205063675280668372432789037799461377726267860489996723088356230456369700118065373292211112213010716995113959624351418589012278991086411961694980071473203093678935856914194987671471956774450327468161656756355068629619664573868591475693230202142175397644658,
  636835016827527219140141221469900900794138928391879417653065653646459681498519717002439870983933527571873402395794826049738526518063925328224509159833787301710055475660373512772694074751563420244160626159286528845263756837110339519676313314461575029945864534413140797744187969354909644697874614515474367923347021080738204874997895546767644813867730201353517632987219062986864901509814444789057138729846365398018283,
  614426264781862793487080411250068998582825991477240438426288692335317554350443273222805698639610872984012381592332765501055699435543698848544873366024721059028303035895210136594966008530924401041323375974240438455144666166593701375962554364808896410460641253007800637864344073042438946854200127095820237725276564958128371187141061856422195576989652091075699929142354160338346749187301694231399734363347210745751612,
  1123662253270248471089705495055361019232478309019116395471643576186411504737994754931980192951703617588250793682077194443663345122696721695914242076602832833318307283380800187598475988279295210038345127525315480129404336264745139050830142271229426651991003794419112641190482667230625236057176413652290714498513155585351498391089750061415226626089638197624999920445733313278295293101192484590913237221394952575827670,
  657367858393941699217166934063874951667998762895125863135176156107734963228482322596927016002590884885485892900718137515950385186425503097506417073169597284120050849592064163775405598524352620013849613953273662820983452031186316228902790854400483327111298207751776492020929365963301613414233624130886456806925589268072670875972468344756060558540716843028805812051859274646121364788097127031655405007084791526017049,
  901788055003683108639010420031998830891587664265339076192399635859261528920863270184879017152512899385585102622155404290421010458402610661764536398400142463338854250678479716768157646660225924814009661754815587563653855937643850484787197034061366008465787629112353429279849097739453700722652190985605365660799354059463801568280966314886065625852956345714657281296030516808807714818230118593471437956136183833279677,
  1196071217353041363302811489796692554642729438127628386384936003907853641824944506271371710722928117282747255916933971957924468968842088063754381117385567615190986899832231860088961304976519739053240415840028945543674507014616596157026543625477550763455703001682506742490400815266200789928897290036434082561379357837089136784565486279499592729492746519532597799439910576488453046703888087421146540200323528813428560,
  786955114522686648410252998218602980465934194381375377748394879881831735404774856742789830462401840241200016211244535974527912771309721144388347423851099780757848931744077852004339675520152636618490191879615468341498514581979239441994867244823798371385842228108599305006569041355698832674146755978994845032463439678919858914597843905774996466653094290790031965991083854408589033050080277159398360839304497199321521,
  1181968200732575347399088598954941397829018877832917965794638563449399034506309521621952933504203471086993767401898457334056034114014600296232517377312835058021795843683764155283983518115766522021786703429264816696908433704274028942103854427727766828573117427998750996839923155849391874830112433701235419335829646149186709865202825694012637976346986046880227254306407335274632156028980152917139731693704334059944510,
  658664209300228418191063735520636147052845116026122179183596287006206777652115946550243406601035345659049514813308910819419225008439337731367981936368891918650000921237955665855077340127943119243574419285810325691079021334523039228337868510385578817995522934710131385054650557264127232584356926633913042346310748463270441293109656561624267299506309808106622423435162745058536179154422557887024564816399848272905638,
  747175542258764114581211795742173298823133633468390572848226456085966201824314061392046305965772187162257468686406578500010369907939441373973978420181424199399559872617592751706342543961808315695497341145531978342280671233849081012071366023403571023077142196491923707617320810688295399223098238855286958957056519998274791147137986218666228698112359378480919295439629278373275011914723971454147050475918094697153753,
  1178631464022265745656003245541269069388663477301971433524980602589861890054274404063768170678666255656524914653980450539633045539283688747966718018602333181092737412469448111122426432420923483468003313723977855007591699365473559057787710857067324166041385108383450416294997560735297862086402106400382521204524222951885139989558644468958730517152730542794664914125134993333410177707277941557782987817001638466704588,
  1121029903303685244607465198551863187012988253509749871968173509634373963459521754500488501936283592380522131384026816468623173779001263778434797549801540786950832168286603189019328288453446944378884085117627554995272134426222357720237394127172426521703355792998122170601812229065359228794193780094886666781140662665780303828028665768981042319806551118238759356897718303525950667925912142840643711335873059487466723,
  652306881570402792036376974185403648176096041766262762114291376307146105253794127587184885174946360248220352033567592898134086006869359271075974423570693179979322115093433842750554796785490467729547188876316318974419421623782765862879113674340996486314116373040120158045271173787162758144599110972256621813205925819542993520805363384837258779313768125210237239145083961779815372090883982221938087862389337642073264,
  648214032458055331275828848215785959376434314303090712099024867500830211880319797566698016494695007438556396798733503130979055391843041767054737682148279970917768714864106815733731069150082480599226623094696420634264759509637271516660894657807190963180318000866221910696482843431860631300830445881910669822586299106490104884057478296766694340117831813241688497438271357526160111372058253063377049184351131546186035,
  1147057846272678790367565219831742695961831001750212010281550665492808792970599415887178582471423206201852081256634165727309321883956356967638509470518682931231196098345786972642056702116800408208098680498861038898908441606962305914966048089894050680709519374419533879104197559879861703493391484472716788392281294363971538697461449815758792311031995867033745503128012537557344800402068889173329741283051050471488549,
  1028781243763529353933855629041739281245689385640319087382858417885653903561555507125664237479983500368577350165817703123721079091942869956226713239013747620034668059964257739626219264152431876339325942639399290785462677459362100114483462128379866035203242600201479818473326894374007858751908756600644922386630093206984721040346896685439718497943449095055591223044324599490250285843600103439942540411337664512792143,
  832121325891676124989034417941772688336049580539785067521901728388263124926983175242288442711152632123147616076852905760244899223524756424124633845228726555388915339506940508053725778183291848482406373140849601745517687704983152960643014515897239096902176819218272690820024969745530242766868509250741029346128702879136704396698695573482278157199800379147083112065893139642914449622708297095143633185497281326231104,
  1861172526584349057283270721677995035961437797656815624772538624307061255482400256766892845559503030765353822760804958659805018120217960759691110564711184972898672586798512727012047528183984129376045972441612474885579746959878319328809341412422041187141117341853889376746364744057981056292185697390229425216681688015975713574510136991607]

private def model_packet6 : ClippedChartReplay 64 573 37 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet6[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2013702761249/5000000000000:ℚ),(-673687921737/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩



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

private def supportWords_packet7 : Array ℕ := #[619219237929687579866957941563923853794401051944951665078161910297724640342709947204248820536983720079486120602669187676748525440964955581497032415883081410407366691424020053815576638752115324895844070541863116032072427737691810969150040496483305728042748556154527788262251224648889829894143688966663101083278213023524763173802429328210054314317231861142315890896592363932100486508916841489273063293512552601696300,
  1167164722030039152488427957971386444427662517054427100171984863994287503247554986234121660054512566413721519513388639900342681498982880131005963884589517471257031548573497452548613122955309789083987389668418629346008945369348866074852444009116822373967005387675260960604092765390175526289432698601564645032117632169557908753464851275300762222561234861814373236156077502092586618025484011957617470192956079221773660,
  1160154877527735434576469361944048004248136309398567167610809285504152925698784488416710686132826939987272105515683464792786498665625997682881087724554594254596662977479669056245247653389735633120543620177126577575254223783199131376874462715743253063556661032306741221641405211854951639734244408832980688330339926368707593239950371799999720024633232637391144844741142031522600063880900227836945457796882298930661930,
  679587449469007987927550384323176500230253519374682033715055642416486845672715560998598979521727353853320517642065356204429344170966552082177083991816677195424518102844666722154862280331807603864591924745415393357585351028489126729819714696045866508919804941355940117208939789804863440407275030702772678292811602320631586013889398708434628126608557870933491075916935674004335803888932930407258581339814688077411708,
  1172119577415775818542961138589375774439746462736607402852793935295804367318638532891440610467186980192667559253713358652538159480402731460276965841969843138093612776002920816287843283177188271366002597016454640047822225192336565789279649775591689074338160495850324309102872893710244588933709718065734872987503394071495156868887582103588161326292531475147383283604889554589635831588491839715708561166224419792879658,
  758001717237018249151536937325782802697822540721313754328916484470329443800475515121871681867015061474886381083833748949754632203023699262532347465407361612023187912778472410463263473209443579509893981879986924610094035584682204033052279760799584282774396985164738736352136979389688800803847234297264739829677509002608824412125438543350089557735591570318119999331625782292178915524979097172440376926376497155131171,
  1071188280856353531495829993613288519757431308984254332928178640863011210413374470583233795108166245942850289982387142870054399261422903734202730934130272886073289550231306368827326514633146944737306378702842879261168648452579519612204484251725120561689621783166576978837431077344058795195365936796891020507828801658260628159397346981594550561042095602007536107568787088711641843582379699551560287694365890714815791,
  1188021031939378500845357312597343167997655596686738583623609364633117334351137457096013742097877476808438582684714007022867789717535884322712807437455588563044017330682836628563249808268903147393291718638775868451282540997123853078873273721643608818839107965771434704346472467678123349653576382190718208103051906523310700630985720832258421237769904619869936185544651158148594127107989404699144579269526191050360856,
  1165665508830684436605193752692376061324915700323401195280401797883696641741422027065942017609683395347910380885428418833186213759531021417803997311714978581059382862053307466148330221161032665338697216066474730811012135508448478225352109613487147434988549543353925567656227829025470382315818966640047894786443210798481984374882185687855649508064554311537543105125411061212398003924209828639072664897922048024320099,
  1165793317805795064493561016072917534644083508098706397627878358877627560296796936993970897860489835560961754546528005105301799441949967305466336065376662036424761048983085393281564541888794283939741191735169781712976063347272777249432298236141246479127671759278141152789627135275369569283485717204089305016269202034811950216383523705417376364810031980388135820684941996493818681835846267661010527136403544045791207,
  641286188143371859036374813711960171159368387538276131661519956212594771690621866219425246109308919744019491393491517297144690355843405681544356540169609536606009927378379917856066437095767929856901720713569554865001351237460807670326826009061896909414703779040954494011464478446235137183104248852738663070590825445084815163430572768287596940222412501972315170040579448487466509217267683551771128779582323639252476,
  650703531981603794316700296024241696329436738329870302490098616045437655685846647438424917066082120726060045306712126610387997441467488746324163141525065694808651878266360126897019613942346139431007213386473129052430948451291076401644641894391882730278287968794008187879161188866350508311199300137036760100354096464452863000204636976025009299237696412903785994050090069520323298183593285526217595805379639334763519,
  1118766144428157971387546744609129120497046505670081429928439164812565390252002215429018778939266098062578675660882895735190705658497081785565848027561226445148498721475921475264869486970703647302297326720763565633139797635941998024625311909992255778145912234340408895876863860366553526247503966491942943026635022923512349643457105207846895576270269003978212156783123449161127232936947158961346251086943749166329299,
  1205418553064772687104523206713178360482713136039252190547958967155199510608188549072716376020674348758129560715487813635138153336928778486847640219801541999472694238595622476020528245470166588622962004105374519892109700062219585029001393228829160938731628759836250264614586444768907009876148312394365065904171016066277141600834297396273675016061311254538669790595000669251110269239550179785860548730849034902735409,
  1216404760933359954012378434071538156262960742524979447076893388925555478185360771819002942976146802472260739866649370652375702380423813570600141760024344027634625678202479427525510748539728639845658305959612696674899608499545908730111287165989386026540699317009526249167771351833905915686577753454092558039925649305875312711653118100174175135973718005967927712228635638178982176041277568824380586614528562532190268,
  1109304091075934321918759550713762016128908754719381468112715980162844048579024527269781123481545338162600022596303500059197392020324303500699410432468287950039538669388168886014806676863090055932642698863681218010039308301535079158302446336219260223402927883643209726205077939140192084637683075044757279418050410653293411482044692498201302071880065304042405257360599643101804161686675069934095661356381741847643101,
  1209052266660854867854105466054205736531589968831397020855485890464915663498063314462605476488964919717168259374344766723426006616846876960420074814010915919639846765087260284653737900040623878788670965641771161438326263793321000362306492705136411469359166703819366326175234565191904953926413635910137989664163181672587326610772402528703144884268587304181168899200371175147736361824050223305712950901967132794391933,
  1111889882701261843326899487904839390613822130661507274844020417042681297785774707873899912918150586181297468253078920737965030574116618088257356999701015841184888933053736996241551141528626603578684423721787799072126762387818643875859842020602369679606256863456672775871685064657652155548718897925745746326299315114889295875955005857067063646979444221679766682800638369148936491866482267535251646207978222810262004,
  1192639215531622115400522471075578661262656988216936942185472596665300518759653038948873130590108844876024659572906617223530424941625867082562352105611006711907214646227023659625042918954977164621467656933041263974814327245281099159347091105228901768771243792366650549993740014374379704777197854054373034747587576998503007756221951332015592332865172589023945877858308464351781488427942887739341486121883278369876808,
  1228690189482999200685652380568167766254999945081095606696984264564098540163396673266056201163290239393642439858333226161574160483926221068918122228916512842417900897009236285852572663944082293330002513806578941667694512312748090409189593442200607231549675643424945697816274603711604065018263727999157169044930473557463822137433819331707899188221064761831540817865393473205078207824351379652881620005587372861744430,
  1189206125866522106031191786724432631314908422592766579389062222405237693858861145191054656752963702659317548351054396367981389076303772057018500901573345878183577088448980756454249641945161783457724268628104559814184675697767525296596375651277435315076276647971183425404118951013621961801479885236491207051658906227426490556405467882270416189926223293126632002860654377488063367388434335313052877580576356426411716,
  792510338016570500545627701766065044434520560752807925816537759814399077869712336160213171381669807639520188706250940144242308785528315590064194331790742968627617492707343854125181341613684602122963908114963681702512992838862665208250169066335507979077018835553696263914326061340842278169431452463275825160083146651607834459337569926672187890741932753541896939491704109767582389065154724740827641541707601780333270,
  780387074092462476026020387198962869385006149641305607064297947261664754892437006184612042321115668211393753943090767500465055373074724697682986526873934540171324090547741697030244371495080134098362088762701276347564803691080650515659304005081525388206613077797521495527722524179847334831393057877486237402905099009317250224950799663600915018557139658303685684501888897007396617786796211112183951109833851326307694,
  732275200541855176968398280375555688436486005631662066009526220977229897075298993924759852431619176171980100370146815071310177083637245144161204427693407571625216070575911495593072887763266176565156575811052230446178937126889878954165877662572928139272572420251299192075061139126558410898970710799773451980944345630475083977394952431795436272620158400781639456842985756514859965128725054232227734421629293196877359,
  651552814780979397456124664494128868307167566781076479507776067171783679911272270298520429517968829490949105391958042497156282629343683811306035595572235718559155483081733215601752312350375327638379809466577886712490831076138483176794350286118601735425350329274874694303965096434572731563395362703629047685254946725344199611447453857860598253482373230798139662221154178546392333887508228743536234298035961065177730,
  772635266303986619176125939730062949629207906173759044299452999922855831478160607580668212337216859505687311568337670447587995011623919376649688194424446118622375604746852587014229725721228973420839425003692612721486629456673347680387084250223809659313499462343759503054085147227798396927816850329638120862940055094579323016426842485336381873725952487042930206913757268483029014993416001534106870631843739646121981,
  645125711909500291057812782932447383964557506781354823660519269873182378443832284080098494393754904963474666926635385246788647987394707694780148153007738166067163366638908055938612868252399225174072944235843218925461753525233366184381783245145964560074376494883078382920406535601929563985313957026578311487014486649762736910158591545101889829039029969358964051369885903894107939342955085427406392520434062106319717,
  860445263954157696118485636642231771818748105642353581963789718215800639171913914296897123823663126389451258819918703556649076068154830681502216513801909034800542085534753582785118853270493515595600375677212772280827434826879804175969838844498209474172354879730779799421798132956048064079848563837669798835552177575014293714784105408814973130888430860934450747471039326611699012172360579881725498245367086843786215,
  8521928358270924844017468780262868792966270905590282716850385762095227332414655793894219884335007216299184628024603208146272813719327292257732906570426776554074966903514063766150410]

private def model_packet7 : ClippedChartReplay 128 455 36 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet7[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1584993817929/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]


























































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_34 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 34).1 (representativePattern 34).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 34 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  by_cases here : p≤(497/160 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply Hlawka310.collision_cases_Split34S0 p K below here X ?_ failure cut
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(497/160 : ℝ) := here
  have above : (497/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(249/80 : ℝ)
  · have below : (497/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S1 p K below here X ?_ failure cut
    change OrderedChart p (((1740731983/1540700000:ℚ):ℚ):ℝ) (((18513794583/7703500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(497/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(249/80 : ℝ) := here
  have above : (249/80 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(499/160 : ℝ)
  · have below : (249/80 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S2 p K below here X ?_ failure cut
    change OrderedChart p (((291254637/257300000:ℚ):ℚ):ℝ) (((3084356037/1286500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(249/80 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(499/160 : ℝ) := here
  have above : (499/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25/8 : ℝ)
  · have below : (499/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S3 p K below here X ?_ failure cut
    change OrderedChart p (((1754323661/1546900000:ℚ):ℚ):ℝ) (((18498477861/7734500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(499/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(25/8 : ℝ) := here
  have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(251/80 : ℝ)
  · have below : (25/8 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S4 p K below here X ?_ failure cut
    change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(251/80 : ℝ) := here
  have above : (251/80 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(63/20 : ℝ)
  · have below : (251/80 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S5 p K below here X ?_ failure cut
    change OrderedChart p (((887355589/778100000:ℚ):ℚ):ℝ) (((9237751389/3890500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(251/80 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split34S6 p K below here X ?_ failure cut
    change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(127/40 : ℝ) := here
  have above : (127/40 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (127/40 : ℝ)≤p := above.le
  apply Hlawka310.collision_cases_Split34S7 p K below here X ?_ failure cut
  change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]]
  apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 34).1 (representativePattern 34).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_34

#print axioms solution
