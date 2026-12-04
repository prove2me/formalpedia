-- Prove2me | solution 1 for Hlawka310.mixed_cases_331
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:47:11.451575+00:00
-- url     : https://prove2.me/submissions/ca796fd1-4938-4dd8-b6e3-524c495b738c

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
import Theorems.hex_c4.hex_d8.Thm_Hlawka310_mixed_cases_Split331B0S2
import Theorems.hex_48.hex_ee.Thm_Hlawka310_mixed_cases_Split331B1S0_Split331B3S0
import Theorems.hex_ce.hex_b8.Thm_Hlawka310_mixed_cases_Split331B2S15
import Theorems.hex_7e.hex_7f.Thm_Hlawka310_mixed_cases_Split331B2S14
import Theorems.hex_da.hex_98.Thm_Hlawka310_mixed_cases_Split331B2S13
import Theorems.hex_b8.hex_de.Thm_Hlawka310_mixed_cases_Split331B2S12
import Theorems.hex_b2.hex_28.Thm_Hlawka310_mixed_cases_Split331B2S11
import Theorems.hex_04.hex_06.Thm_Hlawka310_mixed_cases_Split331B2S10
import Theorems.hex_51.hex_43.Thm_Hlawka310_mixed_cases_Split331B2S9
import Theorems.hex_8f.hex_78.Thm_Hlawka310_mixed_cases_Split331B2S8
import Theorems.hex_7d.hex_ef.Thm_Hlawka310_mixed_cases_Split331B2S7
import Theorems.hex_d3.hex_66.Thm_Hlawka310_mixed_cases_Split331B2S6
import Theorems.hex_28.hex_3d.Thm_Hlawka310_mixed_cases_Split331B2S5
import Theorems.hex_b5.hex_b3.Thm_Hlawka310_mixed_cases_Split331B2S4
import Theorems.hex_70.hex_d7.Thm_Hlawka310_mixed_cases_Split331B2S3
import Theorems.hex_44.hex_d5.Thm_Hlawka310_mixed_cases_Split331B2S2
import Theorems.hex_82.hex_bf.Thm_Hlawka310_mixed_cases_Split331B2S1
import Theorems.hex_a7.hex_51.Thm_Hlawka310_mixed_cases_Split331B2S0
import Theorems.hex_c3.hex_9c.Thm_Hlawka310_mixed_cases_Split331B0S15
import Theorems.hex_6d.hex_0e.Thm_Hlawka310_mixed_cases_Split331B0S14
import Theorems.hex_ed.hex_c7.Thm_Hlawka310_mixed_cases_Split331B0S13
import Theorems.hex_95.hex_a0.Thm_Hlawka310_mixed_cases_Split331B0S12
import Theorems.hex_76.hex_a8.Thm_Hlawka310_mixed_cases_Split331B0S11
import Theorems.hex_f5.hex_4d.Thm_Hlawka310_mixed_cases_Split331B0S10
import Theorems.hex_6b.hex_50.Thm_Hlawka310_mixed_cases_Split331B0S9
import Theorems.hex_0a.hex_39.Thm_Hlawka310_mixed_cases_Split331B0S8
import Theorems.hex_d8.hex_39.Thm_Hlawka310_mixed_cases_Split331B0S7
import Theorems.hex_0f.hex_13.Thm_Hlawka310_mixed_cases_Split331B0S6
import Theorems.hex_d6.hex_0d.Thm_Hlawka310_mixed_cases_Split331B0S5
import Theorems.hex_da.hex_a2.Thm_Hlawka310_mixed_cases_Split331B0S4
import Theorems.hex_27.hex_9b.Thm_Hlawka310_mixed_cases_Split331B0S3
import Theorems.hex_8a.hex_74.Thm_Hlawka310_mixed_cases_Split331B0S1
import Theorems.hex_b4.hex_dc.Thm_Hlawka310_mixed_cases_Split331B0S0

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













/-- The `p`-norm is invariant under coordinate permutation. -/
private theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)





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




private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]



end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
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





private theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

private theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

private theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

private theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

private theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

private theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

private theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)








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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000


private theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]









private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem frame310_bounds {p : ℝ} (hL : 31/10≤p) (hU : p≤16/5) :
    1<frame310K p ∧ frame310K p<cyclicConstant p ∧
    0<frame310Q p ∧ frame310Q p<1 ∧ scalarEnvelope p (frame310Q p)<cyclicConstant p ∧
    (877/1250:ℝ)*(3:ℝ)^(1/p)≤1 :=
  Hlawka310.frame_310_bounds p hL hU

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem ordered_signedPair_eq_abs {p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s) (i h : Fin 3) :
    signedPair X s i h=|pair X i h| := by
  have hn : 0≤signedPair X s i h := by
    obtain ⟨j,rfl⟩ := (chart.permutation i).2 h
    obtain ⟨h₂,h₁,h₀⟩ := chart.ordered i
    fin_cases j
    · exact h₂.trans (h₁.trans h₀)
    · exact h₂.trans h₁
    · exact h₂
  cases sign : s i h
  · simp only [signedPair,sign,signValue,Bool.false_eq_true,if_false,neg_one_mul] at hn ⊢
    exact (abs_of_nonpos (by linarith only [hn])).symm
  · simp only [signedPair,sign,signValue,if_true,one_mul] at hn ⊢
    exact (abs_of_nonneg hn).symm

/-- Distinct dominant coordinates and coherent actual signs reduce to a positive chart. -/
private theorem positive_chart_of_actual_coherence {p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hp : 1≤p) (hk : 1<k) (hA : A<3) (hd : 0<d)
    (chart : OrderedChart p k A d X o s)
    (distinct : Function.Injective (fun i => o i 0))
    (coherent : ∀ j i h,0≤pair X i j*pair X h j) :
    ∃ (Y : Matrix3) (a : Fin 3 → Fin 3 → Fin 3),PositiveOrdered p k A d Y a ∧
      ∀ K,tripleDeficit p K Y=tripleDeficit p K X := by
  let e := Equiv.refl (Fin 3)
  let c := Equiv.ofBijective (fun i => o i 0) distinct.bijective_of_finite
  let σ (j : Fin 3) := s j (c j)
  let Y := transform e c σ X
  let a (i j : Fin 3) := c.symm (o i j)
  let t (i j : Fin 3) := s i (c j)==σ j
  have hY : OrderedChart p k A d Y a t := orderedChart_transform chart e c σ
  have positive (j : Fin 3) : 0<signValue (σ j)*pair X j (c j) :=
    (mul_pos hd (raw_pair_positive hp hk hA X chart.raw j)).trans_le (chart.main j)
  have nonnegative (i j : Fin 3) : 0≤pair Y i j := by
    have product := coherent (c j) i j
    have pivot := positive j
    change 0≤pair (transform e c σ X) i j
    rw [pair_transform]
    change 0≤signValue (σ j)*pair X i (c j)
    have fact : 0≤(signValue (σ j)*pair X i (c j))*(signValue (σ j)*pair X j (c j)) := by
      cases σ j <;> simp only [signValue,Bool.false_eq_true,if_false,if_true,
        neg_one_mul,one_mul,neg_mul_neg] <;> exact product
    exact nonneg_of_mul_nonneg_left fact pivot
  have equal (i j : Fin 3) : signedPair Y t i j=signedPair Y (fun _ _ => true) i j := by
    rw [ordered_signedPair_eq_abs hY,abs_of_nonneg (nonnegative i j)]
    simp only [signedPair,signValue,if_true,one_mul]
  have hPositive : OrderedChart p k A d Y a (fun _ _ => true) := by
    refine ⟨hY.raw,hY.permutation,?_,?_⟩
    · intro i
      rw [←equal]
      exact hY.main i
    · intro i
      simpa only [←equal] using hY.ordered i
  exact ⟨Y,a,⟨hPositive,fun i => c.symm_apply_apply i⟩,
    fun K => tripleDeficit_transform p K e c σ X⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem find_minority (s : Fin 3 → Bool)
    (different : ∃ i j,s i≠s j) :
    ∃ m j k,m≠j ∧ m≠k ∧ j≠k ∧ s j=s k ∧ s m≠s j := by
  revert s
  decide +kernel

private theorem three_labels (m j k i : Fin 3) (hmj : m≠j) (hmk : m≠k) (hjk : j≠k) :
    i=m ∨ i=j ∨ i=k := by
  revert m j k i
  decide +kernel

private theorem sign_product (b : Bool) (x y : ℝ) :
    (signValue b*x)*(signValue b*y)=x*y := by
  cases b <;> simp [signValue]

/-- Any actual mixed column selects one certified receiver branch. -/
private theorem actual_mixed_receiver_branch (v : Fin 3 → ℝ) (s : Fin 3 → Bool)
    (signed : ∀ i,0≤signValue (s i)*v i) (mixed : ∃ i j,v i*v j<0) :
    ∃ m j k,m≠j ∧ m≠k ∧ j≠k ∧ s j=s k ∧ s m≠s j ∧
      signValue (s j)*v m<0 ∧
      0≤signValue (s j)*v j ∧ signValue (s j)*v j≤signValue (s j)*v k ∧
      0<signValue (s j)*v j+signValue (s j)*v k := by
  obtain ⟨i,l,mix⟩ := mixed
  have signDiff : s i≠s l := by
    intro eq
    have hl := signed l
    rw [←eq] at hl
    have non := mul_nonneg (signed i) hl
    rw [sign_product] at non
    exact (not_lt_of_ge non) mix
  have hi : v i≠0 := fun zero => by rw [zero,zero_mul] at mix; exact (lt_irrefl 0) mix
  have hl : v l≠0 := fun zero => by rw [zero,mul_zero] at mix; exact (lt_irrefl 0) mix
  obtain ⟨m,j,k,hmj,hmk,hjk,maj,diff⟩ := find_minority s ⟨i,l,signDiff⟩
  have related (q : Fin 3) (hne : q≠m) : s q=s j := by
    rcases three_labels m j k q hmj hmk hjk with eq | eq | eq
    · exact (hne eq).elim
    · rw [eq]
    · rw [eq,←maj]
  have hNonzero : v m≠0 := by
    intro zero
    have him : i≠m := fun eq => hi (eq ▸ zero)
    have hlm : l≠m := fun eq => hl (eq ▸ zero)
    exact signDiff ((related i him).trans (related l hlm).symm)
  have signNe (a : Bool) : signValue a≠0 := by cases a <;> norm_num [signValue]
  have hmPos : 0<signValue (s m)*v m :=
    lt_of_le_of_ne (signed m) (mul_ne_zero (signNe _) hNonzero).symm
  have opposite : signValue (s m)= -signValue (s j) := by
    revert diff
    cases s m <;> cases s j <;> norm_num [signValue]
  have hmNeg : signValue (s j)*v m<0 := by rw [opposite,neg_mul] at hmPos; linarith only [hmPos]
  have hj₀ := signed j
  have hk₀ : 0≤signValue (s j)*v k := by rw [maj]; exact signed k
  have hActive : 0<signValue (s j)*v j+signValue (s j)*v k := by
    by_contra! h
    have jzero : v j=0 := (mul_eq_zero.mp (le_antisymm (by linarith only [hk₀,h]) hj₀)).resolve_left (signNe _)
    have kzero : v k=0 := (mul_eq_zero.mp (le_antisymm (by linarith only [hj₀,h]) hk₀)).resolve_left (signNe _)
    have unique (q : Fin 3) (nonzero : v q≠0) : q=m := by
      rcases three_labels m j k q hmj hmk hjk with eq | eq | eq
      · exact eq
      · exact (nonzero (eq ▸ jzero)).elim
      · exact (nonzero (eq ▸ kzero)).elim
    exact signDiff (by rw [unique i hi,unique l hl])
  rcases le_total (signValue (s j)*v j) (signValue (s j)*v k) with order | order
  · exact ⟨m,j,k,hmj,hmk,hjk,maj,diff,hmNeg,hj₀,order,hActive⟩
  · refine ⟨m,k,j,hmk,hmj,hjk.symm,maj.symm,by rwa [←maj],?_,?_,?_,?_⟩
    · rwa [←maj]
    · exact signed k
    · rwa [←maj]
    · rw [←maj,add_comm]
      exact hActive


end HlawkaSchatten.MiddlePrimal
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

private theorem pairOrbit_pair_eq (P : PairSignMatrix) (i : Fin 3) : pair (pairOrbitRow P) i=P i := by
  rw [pair,pairOrbit_total_eq,pairOrbitRow,sub_sub_cancel]




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- A distinct-main orbit either admits a positive chart or a certified mixed receiver branch. -/
private theorem positive_chart_of_mixed_branch_exclusions {p k A d : ℝ} {P : PairSignMatrix}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hp : 1≤p) (hk : 1<k) (hA : A<3) (hd : 0<d)
    (chart : OrderedChart p k A d (pairOrbitRow P) o s)
    (distinct : Function.Injective (fun i => o i 0))
    (exclude : ∀ c m j l : Fin 3,m≠j → m≠l → j≠l → s j c=s l c → s m c≠s j c →
      signValue (s j c)*P m c<0 →
      0≤signValue (s j c)*P j c →
      signValue (s j c)*P j c≤signValue (s j c)*P l c →
      0<signValue (s j c)*P j c+signValue (s j c)*P l c → False) :
    ∃ (Y : Matrix3) (a : Fin 3 → Fin 3 → Fin 3),PositiveOrdered p k A d Y a ∧
      ∀ K,tripleDeficit p K Y=tripleDeficit p K (pairOrbitRow P) := by
  by_cases coherent : ∀ c i j,0≤P i c*P j c
  · apply positive_chart_of_actual_coherence hp hk hA hd chart distinct
    simpa only [pairOrbit_pair_eq] using coherent
  · push_neg at coherent
    obtain ⟨c,i,j,h⟩ := coherent
    have signed (n : Fin 3) : 0≤signValue (s n c)*P n c := by
      have hAbs := ordered_signedPair_eq_abs chart n c
      rw [signedPair,pairOrbit_pair_eq] at hAbs
      rw [hAbs]
      exact abs_nonneg _
    obtain ⟨m,r,l,hmr,hml,hrl,maj,diff,neg,pos,order,active⟩ :=
      actual_mixed_receiver_branch (fun n => P n c) (fun n => s n c) signed ⟨i,j,h⟩
    exact (exclude c m r l hmr hml hrl maj diff neg pos order active).elim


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























































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet0 : ChartParameters := ⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩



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































































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet7 : ChartParameters := ⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩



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











































































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet8 : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩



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































































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet9 : ChartParameters := ⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩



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






















































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet10 : ChartParameters := ⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩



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










































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet11 : ChartParameters := ⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩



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


















































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet12 : ChartParameters := ⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩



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










































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet13 : ChartParameters := ⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩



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






















































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet14 : ChartParameters := ⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩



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










































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet15 : ChartParameters := ⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩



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





















































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet1 : ChartParameters := ⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet2 : ChartParameters := ⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet3 : ChartParameters := ⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet4 : ChartParameters := ⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩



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

































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet5 : ChartParameters := ⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩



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

































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet6 : ChartParameters := ⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩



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












end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet16 : ChartParameters := ⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩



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























































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet17 : ChartParameters := ⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩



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



























































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet24 : ChartParameters := ⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩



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































































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet25 : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩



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






























































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet26 : ChartParameters := ⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩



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














































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet27 : ChartParameters := ⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩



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










































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet28 : ChartParameters := ⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩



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


















































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet29 : ChartParameters := ⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩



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










































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet30 : ChartParameters := ⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩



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






































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet31 : ChartParameters := ⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet32 : ChartParameters := ⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩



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





























































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet18 : ChartParameters := ⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet19 : ChartParameters := ⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet20 : ChartParameters := ⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩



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





































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet21 : ChartParameters := ⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩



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

































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet22 : ChartParameters := ⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩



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









































































































































































end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet23 : ChartParameters := ⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩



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












end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet33 : ChartParameters := ⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

private def orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![1,0,2],![2,0,1]]
private def signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![true,true,false],![true,false,true]]

private theorem signCases (c m j l : Fin 3)
    (hmj : m≠j) (hml : m≠l) (hjl : j≠l)
    (majority : signs j c=signs l c) (minority : signs m c≠signs j c) :
      (c=1 ∧ m=2 ∧ j=0 ∧ l=1) ∨
      (c=1 ∧ m=2 ∧ j=1 ∧ l=0) ∨
      (c=2 ∧ m=1 ∧ j=0 ∧ l=2) ∨
      (c=2 ∧ m=1 ∧ j=2 ∧ l=0) := by
  revert hmj hml hjl majority minority
  fin_cases c <;> fin_cases m <;> fin_cases j <;> fin_cases l <;> decide +kernel

private theorem positive310DynamicRepresentative331 (p K : ℝ) (hL : 31/10≤p) (hU : p≤16/5) (hk : frame310K p≤K)
    (P : PairSignMatrix)
    (ordered : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) (pairOrbitRow P)
      (representativePattern 331).1 (representativePattern 331).2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    ∃ (Y : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) Y o ∧ tripleDeficit p K Y<0 := by
  have pattern : representativePattern 331=(orders,signs) := by decide +kernel
  have raw := ordered
  rw [pattern] at raw
  have hp : 1≤p := by linarith only [hL]
  obtain ⟨hk1,_,_,hq,_,_⟩ := frame310_bounds hL hU
  have hA : 3*frame310Q p<3 := by linarith only [hq]
  suffices ∃ (Y : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) Y o ∧
      (∀ C,tripleDeficit p C Y=tripleDeficit p C (pairOrbitRow P)) by
    obtain ⟨Y,o,chart,eq⟩ := this
    exact ⟨Y,o,chart,by rwa [eq]⟩
  apply positive_chart_of_mixed_branch_exclusions hp hk1 hA (by norm_num) raw (by decide +kernel)
  intro c m j l hmj hml hjl majority minority mixedMinority mixedReceiver mixedOrder mixedActive
  rcases signCases c m j l hmj hml hjl majority minority with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · by_cases here : p≤(497/160 : ℝ)
    · have below : (31/10 : ℝ)≤p := hL
      have hStatic : (112769/100000 : ℝ)≤frame310K (31/10 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S0 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(497/160 : ℝ) := here
    have above : (497/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(249/80 : ℝ)
    · have below : (497/160 : ℝ)≤p := above.le
      have hStatic : (1740731983/1540700000 : ℝ)≤frame310K (497/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S1 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1740731983/1540700000:ℚ):ℚ):ℝ) (((18513794583/7703500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(497/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(249/80 : ℝ) := here
    have above : (249/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(499/160 : ℝ)
    · have below : (249/80 : ℝ)≤p := above.le
      have hStatic : (291254637/257300000 : ℝ)≤frame310K (249/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S2 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((291254637/257300000:ℚ):ℚ):ℝ) (((3084356037/1286500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(249/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(499/160 : ℝ) := here
    have above : (499/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(25/8 : ℝ)
    · have below : (499/160 : ℝ)≤p := above.le
      have hStatic : (1754323661/1546900000 : ℝ)≤frame310K (499/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S3 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1754323661/1546900000:ℚ):ℚ):ℝ) (((18498477861/7734500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(499/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(25/8 : ℝ) := here
    have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(501/160 : ℝ)
    · have below : (25/8 : ℝ)≤p := above.le
      have hStatic : (3522239/3100000 : ℝ)≤frame310K (25/8 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S4 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(501/160 : ℝ) := here
    have above : (501/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(251/80 : ℝ)
    · have below : (501/160 : ℝ)≤p := above.le
      have hStatic : (589305113/517700000 : ℝ)≤frame310K (501/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S5 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((589305113/517700000:ℚ):ℚ):ℝ) (((6161053713/2588500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(501/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(251/80 : ℝ) := here
    have above : (251/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(503/160 : ℝ)
    · have below : (251/80 : ℝ)≤p := above.le
      have hStatic : (887355589/778100000 : ℝ)≤frame310K (251/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S6 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((887355589/778100000:ℚ):ℚ):ℝ) (((9237751389/3890500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(251/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(503/160 : ℝ) := here
    have above : (503/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(63/20 : ℝ)
    · have below : (503/160 : ℝ)≤p := above.le
      have hStatic : (1781507017/1559300000 : ℝ)≤frame310K (503/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S7 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1781507017/1559300000:ℚ):ℚ):ℝ) (((18467844417/7796500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(503/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(63/20 : ℝ) := here
    have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(101/32 : ℝ)
    · have below : (63/20 : ℝ)≤p := above.le
      have hStatic : (74512619/65100000 : ℝ)≤frame310K (63/20 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S8 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(101/32 : ℝ) := here
    have above : (101/32 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(253/80 : ℝ)
    · have below : (101/32 : ℝ)≤p := above.le
      have hStatic : (359019739/313100000 : ℝ)≤frame310K (101/32 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S9 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((359019739/313100000:ℚ):ℚ):ℝ) (((3690505539/1565500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(101/32 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(253/80 : ℝ) := here
    have above : (253/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(507/160 : ℝ)
    · have below : (253/80 : ℝ)≤p := above.le
      have hStatic : (81904297/71300000 : ℝ)≤frame310K (253/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S10 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((81904297/71300000:ℚ):ℚ):ℝ) (((9222434667/3921500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(253/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(507/160 : ℝ) := here
    have above : (507/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(127/40 : ℝ)
    · have below : (507/160 : ℝ)≤p := above.le
      have hStatic : (602896791/523900000 : ℝ)≤frame310K (507/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S11 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((602896791/523900000:ℚ):ℚ):ℝ) (((6145736991/2619500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(507/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(127/40 : ℝ) := here
    have above : (127/40 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(509/160 : ℝ)
    · have below : (127/40 : ℝ)≤p := above.le
      have hStatic : (453871553/393700000 : ℝ)≤frame310K (127/40 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S12 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(509/160 : ℝ) := here
    have above : (509/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(51/16 : ℝ)
    · have below : (509/160 : ℝ)≤p := above.le
      have hStatic : (1822282051/1577900000 : ℝ)≤frame310K (509/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S13 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1822282051/1577900000:ℚ):ℚ):ℝ) (((18421894251/7889500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(509/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(51/16 : ℝ) := here
    have above : (51/16 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(511/160 : ℝ)
    · have below : (51/16 : ℝ)≤p := above.le
      have hStatic : (60969263/52700000 : ℝ)≤frame310K (51/16 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B0S14 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(511/160 : ℝ) := here
    have above : (511/160 : ℝ)<p := lt_of_not_ge beyond
    have here : p≤(16/5 : ℝ) := hU
    have below : (511/160 : ℝ)≤p := above.le
    have hStatic : (1835873729/1584100000 : ℝ)≤frame310K (511/160 : ℝ) := by norm_num [frame310K,affineFrameK]
    have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
    apply Hlawka310.mixed_cases_Split331B0S15 p K below here toTrue P ?_
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
      failure cut minimal
    change OrderedChart p (((1835873729/1584100000:ℚ):ℚ):ℝ) (((18406577529/7920500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
    apply orderedChart_at_frame310_of_constants (a:=(511/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
  · have here : p≤(16/5 : ℝ) := hU
    have below : (31/10 : ℝ)≤p := hL
    have hStatic : (112769/100000 : ℝ)≤frame310K (31/10 : ℝ) := by norm_num [frame310K,affineFrameK]
    have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
    apply (Hlawka310.mixed_cases_Split331B1S0_Split331B3S0).1 p K below here toTrue P ?_
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
      failure cut minimal
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
  · by_cases here : p≤(497/160 : ℝ)
    · have below : (31/10 : ℝ)≤p := hL
      have hStatic : (112769/100000 : ℝ)≤frame310K (31/10 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S0 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(497/160 : ℝ) := here
    have above : (497/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(249/80 : ℝ)
    · have below : (497/160 : ℝ)≤p := above.le
      have hStatic : (1740731983/1540700000 : ℝ)≤frame310K (497/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S1 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1740731983/1540700000:ℚ):ℚ):ℝ) (((18513794583/7703500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(497/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(249/80 : ℝ) := here
    have above : (249/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(499/160 : ℝ)
    · have below : (249/80 : ℝ)≤p := above.le
      have hStatic : (291254637/257300000 : ℝ)≤frame310K (249/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S2 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((291254637/257300000:ℚ):ℚ):ℝ) (((3084356037/1286500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(249/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(499/160 : ℝ) := here
    have above : (499/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(25/8 : ℝ)
    · have below : (499/160 : ℝ)≤p := above.le
      have hStatic : (1754323661/1546900000 : ℝ)≤frame310K (499/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S3 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1754323661/1546900000:ℚ):ℚ):ℝ) (((18498477861/7734500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(499/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(25/8 : ℝ) := here
    have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(501/160 : ℝ)
    · have below : (25/8 : ℝ)≤p := above.le
      have hStatic : (3522239/3100000 : ℝ)≤frame310K (25/8 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S4 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(501/160 : ℝ) := here
    have above : (501/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(251/80 : ℝ)
    · have below : (501/160 : ℝ)≤p := above.le
      have hStatic : (589305113/517700000 : ℝ)≤frame310K (501/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S5 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((589305113/517700000:ℚ):ℚ):ℝ) (((6161053713/2588500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(501/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(251/80 : ℝ) := here
    have above : (251/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(503/160 : ℝ)
    · have below : (251/80 : ℝ)≤p := above.le
      have hStatic : (887355589/778100000 : ℝ)≤frame310K (251/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S6 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((887355589/778100000:ℚ):ℚ):ℝ) (((9237751389/3890500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(251/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(503/160 : ℝ) := here
    have above : (503/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(63/20 : ℝ)
    · have below : (503/160 : ℝ)≤p := above.le
      have hStatic : (1781507017/1559300000 : ℝ)≤frame310K (503/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S7 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1781507017/1559300000:ℚ):ℚ):ℝ) (((18467844417/7796500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(503/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(63/20 : ℝ) := here
    have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(101/32 : ℝ)
    · have below : (63/20 : ℝ)≤p := above.le
      have hStatic : (74512619/65100000 : ℝ)≤frame310K (63/20 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S8 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(101/32 : ℝ) := here
    have above : (101/32 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(253/80 : ℝ)
    · have below : (101/32 : ℝ)≤p := above.le
      have hStatic : (359019739/313100000 : ℝ)≤frame310K (101/32 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S9 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((359019739/313100000:ℚ):ℚ):ℝ) (((3690505539/1565500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(101/32 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(253/80 : ℝ) := here
    have above : (253/80 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(507/160 : ℝ)
    · have below : (253/80 : ℝ)≤p := above.le
      have hStatic : (81904297/71300000 : ℝ)≤frame310K (253/80 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S10 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((81904297/71300000:ℚ):ℚ):ℝ) (((9222434667/3921500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(253/80 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(507/160 : ℝ) := here
    have above : (507/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(127/40 : ℝ)
    · have below : (507/160 : ℝ)≤p := above.le
      have hStatic : (602896791/523900000 : ℝ)≤frame310K (507/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S11 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((602896791/523900000:ℚ):ℚ):ℝ) (((6145736991/2619500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(507/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(127/40 : ℝ) := here
    have above : (127/40 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(509/160 : ℝ)
    · have below : (127/40 : ℝ)≤p := above.le
      have hStatic : (453871553/393700000 : ℝ)≤frame310K (127/40 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S12 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(509/160 : ℝ) := here
    have above : (509/160 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(51/16 : ℝ)
    · have below : (509/160 : ℝ)≤p := above.le
      have hStatic : (1822282051/1577900000 : ℝ)≤frame310K (509/160 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S13 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((1822282051/1577900000:ℚ):ℚ):ℝ) (((18421894251/7889500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(509/160 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(51/16 : ℝ) := here
    have above : (51/16 : ℝ)<p := lt_of_not_ge beyond
    by_cases here : p≤(511/160 : ℝ)
    · have below : (51/16 : ℝ)≤p := above.le
      have hStatic : (60969263/52700000 : ℝ)≤frame310K (51/16 : ℝ) := by norm_num [frame310K,affineFrameK]
      have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
      apply Hlawka310.mixed_cases_Split331B2S14 p K below here toTrue P ?_
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
        (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
        failure cut minimal
      change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
      apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
    have beyond : ¬p≤(511/160 : ℝ) := here
    have above : (511/160 : ℝ)<p := lt_of_not_ge beyond
    have here : p≤(16/5 : ℝ) := hU
    have below : (511/160 : ℝ)≤p := above.le
    have hStatic : (1835873729/1584100000 : ℝ)≤frame310K (511/160 : ℝ) := by norm_num [frame310K,affineFrameK]
    have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
    apply Hlawka310.mixed_cases_Split331B2S15 p K below here toTrue P ?_
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
      failure cut minimal
    change OrderedChart p (((1835873729/1584100000:ℚ):ℚ):ℝ) (((18406577529/7920500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
    apply orderedChart_at_frame310_of_constants (a:=(511/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw
  · have here : p≤(16/5 : ℝ) := hU
    have below : (31/10 : ℝ)≤p := hL
    have hStatic : (112769/100000 : ℝ)≤frame310K (31/10 : ℝ) := by norm_num [frame310K,affineFrameK]
    have toTrue := hStatic.trans ((frame310_order (by norm_num) below).1.trans hk)
    apply (Hlawka310.mixed_cases_Split331B1S0_Split331B3S0).2 p K below here toTrue P ?_
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedMinority)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedReceiver)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedOrder)
      (by simpa [signs,signValue,Matrix.vecHead,Matrix.vecTail] using mixedActive)
      failure cut minimal
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) (pairOrbitRow P) orders signs
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using raw


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (hL : 31/10≤p) (hU : p≤16/5) (hk : frame310K p≤K)
    (P : PairSignMatrix)
    (ordered : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) (pairOrbitRow P)
      (representativePattern 331).1 (representativePattern 331).2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    ∃ (Y : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) Y o ∧ tripleDeficit p K Y<0) :=
  @HlawkaSchatten.MiddlePrimal.positive310DynamicRepresentative331

#print axioms solution
