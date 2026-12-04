-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag2MinS8_Box330Diag2MinS12_Box330Diag2MinS15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T16:59:58.973641+00:00
-- url     : https://prove2.me/submissions/ae637e5d-6404-4c3c-ae1d-2ec78f7d9446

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



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP101D32N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229540140587, 10229540140590), (10460723932239, 10460723932242), (10693537972675, 10693537972678),
  (10927969168018, 10927969168021), (11164004721251, 11164004721254), (11401632121263, 11401632121266), (11640839132456, 11640839132459),
  (11881613784874, 11881613784877), (12123944364804, 12123944364807), (12367819405856, 12367819405859), (12613227680446, 12613227680449),
  (12860158191706, 12860158191709), (13108600165752, 13108600165755), (13358543044319, 13358543044322), (13609976477729, 13609976477732),
  (13862890318173, 13862890318176), (14117274613292, 14117274613295), (14373119600038, 14373119600041), (14630415698803, 14630415698806),
  (14889153507798, 14889153507801), (15149323797664, 15149323797667), (15410917506318, 15410917506321), (15673925734004, 15673925734007),
  (15938339738547, 15938339738550), (16204150930797, 16204150930800), (16471350870262, 16471350870265), (16739931260904, 16739931260907),
  (17009883947100, 17009883947103), (17281200909768, 17281200909771), (17553874262624, 17553874262627), (17827896248601, 17827896248604),
  (18103259236379, 18103259236382), (18379955717066, 18379955717069), (18657978300977, 18657978300980), (18937319714554, 18937319714557),
  (19217972797373, 19217972797376), (19499930499274, 19499930499277), (19783185877583, 19783185877586), (20067732094434, 20067732094437),
  (20353562414183, 20353562414186), (20640670200908, 20640670200911), (20929048915994, 20929048915997), (21218692115803, 21218692115806),
  (21509593449414, 21509593449417), (21801746656442, 21801746656445), (22095145564928, 22095145564931), (22389784089296, 22389784089299),
  (22685656228370, 22685656228373), (22982756063467, 22982756063470), (23281077756534, 23281077756537), (23580615548354, 23580615548357),
  (23881363756805, 23881363756808), (24183316775167, 24183316775170), (24486469070488, 24486469070491), (24790815181993, 24790815181996),
  (25096349719542, 25096349719545), (25403067362137, 25403067362140), (25710962856467, 25710962856470), (26020031015501, 26020031015504),
  (26330266717115, 26330266717118), (26641664902766, 26641664902769), (26954220576195, 26954220576198), (27267928802175, 27267928802178),
  (27582784705288, 27582784705291)
]

private def supportGrid310SharedP101D32N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101D32N64[i.val]!⟩

private theorem supportGridValid310SharedP101D32N64 : supportGrid310SharedP101D32N64.Valid (101/69:ℚ) (101/69:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[915475728656313748228892665944711973943165101379665768866551914767075875551175579928561061075899391800188170001972883965999108618465440140234744191418234445074050083231588488427659089484888878141077537059964424627120736858710702352531274646454218060522888840331491796274406984753816910433040631632054255396298714088120771298172230009944130533774851768109594415589471609874134175262243403250167918557422036867887472,
  959716153293211532130705570681282617636932590906678139026334783319198982595501202365599343106381693507634177159475063932620048385335171253704581781166889190318474388110744537034888421609784792625459308070775442786127829912659954677633366382524394156622588563400402264638873408279369474035613106938191809424797869848419566903472163749477342962721430551591164823149967769148463115492108105237744328993193085528173556,
  397922872708012233016858735148759717952105760357523417221179621857911225573084316581229900462232836395296038792367946677196323697431893674062333055016046372474511225919348961915880459030334561327599869689255490991717375234904473305201647713178254995111889416227992837374804899765726087999026649192316472681174505112261393490356862845145724042368779307588860410721719409836974576127149599026873406660575361240036755,
  374533024030015564537190435974933273452224354013470421205511194893295402547187103234481363054910716697860967930284529048871475617446098605655898516592006190293297844908993526787587187391684543299080295408184836734506434256383147620373035086248685425699124166026576849401773374117092026772880111730554432786669330803284496213011621863511597545954097955052649307646801058583055321785640754460625976075714065422374342,
  861062122115500053285411058824374147546027912669894752313986360682411386435003113443267604794671922692969201306434242814206595643453277541258858179504384245659276439046973115251515455871393783832045772058299985067837744705977784396379836944434377880486168824031397682375743711276751186270387518819253162408342159264900210077439001301878370815054665997205507520635330461128123947950190068576520697708007674472060398,
  888833705665055665044745670503841294799467636181389193583423756599812208824983301808377710330097280331089526269423262740971058999732395420849571572986155213192318254297579901531001435922334059285387342518618674325047528573799927680084237955318413620955816478753684427011325254021503065563815608563250381059508005305800709730343015688189484320133496110132716880110240290764256842407665523358954063926507052809221235,
  855882663260815977581905987181002139223521475183807096299472655879547645896671249301477186772851371074602965253980503457811687248647251880815695778200337451266244066451508709180923475324984241214404169944277074117102924030234722875231099395983328473918233998315017013603364507468919834495452778367347055037552215944542618614413723241404711761708989213757409228377597911449550912517338225737416394377284286796183937,
  21312598312452119192828152839465145170517869956393721185461453705817362338626732182940391927191443817902167125343538705123181959542005147880036418297342805137920461584477015400799633533991666642324819928887695065902114355889291101364]

private def model_packet2 : ClippedChartReplay 64 121 11 1 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101D32N64 (by decide) (101/69:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(8181/10000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996485882687/10000000000000:ℚ),(644069/100000000:ℚ),(3629/1000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471043/2500000000000:ℚ),(644069/100000000:ℚ),(81801/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(8181/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156140196823/156250000000:ℚ),(321999/50000000:ℚ),(321999/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996485882687/10000000000000:ℚ),(3629/1000000:ℚ),(644069/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(181293/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(1604681/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1603127/100000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1604681/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 121 11 1 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357724537041388586212151461672481644058946501967290989470877582607280847993997439208175970429159974235232265611616761514065264950188204917072483270214306710496064816499382057268657959953351796565343284855798675521233489598020113882221835745849473 (-52450486411996341317223/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357790071120736265803199761002394360512257512514804918773715167227715475720357214123727832127771077618787911031862306302893526132183529854193525704293802297863192650470925821224950370548097448634314109548977055371577093414293991523883950830600450 (-20980603919093102665821/5425000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357727923142467453322764400738353629060698821691756065953699846459231191207054540449059862878290066901512063309711940675186840507076231354770483436717529221077396536274905716980176282483648867269187969604379288449729447603289630069763279217377411 (-10490107739491114842201/2712500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357834194622491331034503608681344298807057246056795770883578655781512713121088177654938070030724971308806494783206643016723079520156200038034545243151774885090464125013941132562321474648191056358348796896498395053139230882857607373118914844508421 (-26226099561455284642239/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357358681843246559904511265329217240380133532125794840111669719145096299648002570167546235285155052456881284388625768838503786790296482852564844729573718680294995228910056967388598168902751762319760107031480376068799013517987642593473213852107013 (-52444771188265892373267/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3349314087087016482252820936049312888055470575452220240646943648956074791104125327314858855105861825831116722985657944590835453276342859304426935122426568944811280010430883505059622295948076410475442804231727881942500801959295946653229650706514178 (-104638217455468677351051/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357729720380732380967756314853296997204605033823556857382759633210860521453639992377474142875221876659911098674327872040257647897214160404090119360033326342390839316422852883919619470337586822183376782404979680055537605351825896791228025988792577 (-104901135978413764171191/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357172081626851415435700191183618130398856693245175857792126101999520480340396915398926589276800371851019445153411799572007541840229112695117140623917811172850428668814819673731086231346751706632391652268175382162884485624946735560982076391244033 (-52441855435566486560973/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356196077061170049932665104001953671259673327615763861430862770869710901899935746348247141022103732490445291559767279549501989318695064873856888487318797049122821650617411276683872328018968561076971521783002947980987968997487604757031097471418625 (-327666319491782920221/84765625000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357340475038213436311219752552574949517516208497716734414636778362953779179645034546624118982331074235174549961786699842708763210551603311562438429902216823769869061875265402750949592019966712392031249901628025100209591664173641584317625975230592 (-52444486989362843945277/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356991029406840376461311747297473599796258954087668660124229373368149348970822149672393580598385111673625412543411345113304955604958498959925855620424692566786609565294114281252198210819228327561205001201621724881746057970807072663398020943446144 (-52439028667564716392223/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357894962113397307638142449451998141252926261475846958344279003173170340663618783551477972580605634792534373892295889527278101897521595086929446472459349678524146368957105713547388358031898576555806262569484825492141906990270071080797809692582016 (-104906295768124173827583/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3345771131387058815843043355954143497269960898319041652056067445024708146070701265912153255622925503094235808333715708525613134329778820273142181559532052773040111355201690445973758558944307504534335497453897753051042918603416296795620955516125448 (-8362202230085455317/2170000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356335558378701583732940834821427930043337942491976250272200202484941082529114588820091239269997650895890606465597882286166786587329127163327359120351461618012619014744626892376260827723673605604079806426783741883684485177192801124846961012887682 (-104857576894850966746191/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355911384101203767372299931247950038967372663610457174825489861196282311873429764997537950975786243600541752690823500391334917187671400990476363521398642828702878362601772962745386996477732469337205896742007446770464256765767011916064113225158786 (-104844326232661739330637/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342258858972264533722172154754123281516575422518755868609385594483542801865509650295360698799546888934906483162811891086760934237047321779294082797746486173023036170228631361229532558205437429376533091174215666043560400216725215401134680281944194 (-104417797434204743552583/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357684607095585198957433723634786802411688857947176104795882234364629042728812918699294794833515458148287550011319332145201707604506491351290237393686814802164112819688573291210777010777944436918846760463281101160786963479717127737575588982243594 (-26224930924750095621339/6781250000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤121) (j : Fin n) :
    Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough121 : ∀ j : Fin 57,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet2 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet2 offset
    rwa [atIndex] at valid
  by_cases h121 : j.val<121
  · let offset : Fin 57 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough121 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 121 11 1 :=
  .leaf (decodeClippedLeaf 16 3357724537041388586212151461672481644058946501967290989470877582607280847993997439208175970429159974235232265611616761514065264950188204917072483270214306710496064816499382057268657959953351796565343284855798675521233489598020113882221835745849473 (-52450486411996341317223/13562500000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 121 11 1 :=
  .leaf (decodeClippedLeaf 16 3357790071120736265803199761002394360512257512514804918773715167227715475720357214123727832127771077618787911031862306302893526132183529854193525704293802297863192650470925821224950370548097448634314109548977055371577093414293991523883950830600450 (-20980603919093102665821/5425000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 121 11 1 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357727923142467453322764400738353629060698821691756065953699846459231191207054540449059862878290066901512063309711940675186840507076231354770483436717529221077396536274905716980176282483648867269187969604379288449729447603289630069763279217377411 (-10490107739491114842201/2712500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357834194622491331034503608681344298807057246056795770883578655781512713121088177654938070030724971308806494783206643016723079520156200038034545243151774885090464125013941132562321474648191056358348796896498395053139230882857607373118914844508421 (-26226099561455284642239/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357358681843246559904511265329217240380133532125794840111669719145096299648002570167546235285155052456881284388625768838503786790296482852564844729573718680294995228910056967388598168902751762319760107031480376068799013517987642593473213852107013 (-52444771188265892373267/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3349314087087016482252820936049312888055470575452220240646943648956074791104125327314858855105861825831116722985657944590835453276342859304426935122426568944811280010430883505059622295948076410475442804231727881942500801959295946653229650706514178 (-104638217455468677351051/27125000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 121 11 1 :=
  .split 2 false packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 121 11 1 :=
  .split 0 false packedTree0_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 121 11 1 :=
  .leaf (decodeClippedLeaf 16 3357729720380732380967756314853296997204605033823556857382759633210860521453639992377474142875221876659911098674327872040257647897214160404090119360033326342390839316422852883919619470337586822183376782404979680055537605351825896791228025988792577 (-104901135978413764171191/27125000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 121 11 1 :=
  .split 1 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 121 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357172081626851415435700191183618130398856693245175857792126101999520480340396915398926589276800371851019445153411799572007541840229112695117140623917811172850428668814819673731086231346751706632391652268175382162884485624946735560982076391244033 (-52441855435566486560973/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356196077061170049932665104001953671259673327615763861430862770869710901899935746348247141022103732490445291559767279549501989318695064873856888487318797049122821650617411276683872328018968561076971521783002947980987968997487604757031097471418625 (-327666319491782920221/84765625000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 121 11 1 :=
  .split 2 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 121 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357340475038213436311219752552574949517516208497716734414636778362953779179645034546624118982331074235174549961786699842708763210551603311562438429902216823769869061875265402750949592019966712392031249901628025100209591664173641584317625975230592 (-52444486989362843945277/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356991029406840376461311747297473599796258954087668660124229373368149348970822149672393580598385111673625412543411345113304955604958498959925855620424692566786609565294114281252198210819228327561205001201621724881746057970807072663398020943446144 (-52439028667564716392223/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357894962113397307638142449451998141252926261475846958344279003173170340663618783551477972580605634792534373892295889527278101897521595086929446472459349678524146368957105713547388358031898576555806262569484825492141906990270071080797809692582016 (-104906295768124173827583/27125000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 121 11 1 :=
  .split 0 false packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 121 11 1 :=
  .leaf (decodeClippedLeaf 16 3345771131387058815843043355954143497269960898319041652056067445024708146070701265912153255622925503094235808333715708525613134329778820273142181559532052773040111355201690445973758558944307504534335497453897753051042918603416296795620955516125448 (-8362202230085455317/2170000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 121 11 1 :=
  .split 1 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 121 11 1 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356335558378701583732940834821427930043337942491976250272200202484941082529114588820091239269997650895890606465597882286166786587329127163327359120351461618012619014744626892376260827723673605604079806426783741883684485177192801124846961012887682 (-104857576894850966746191/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355911384101203767372299931247950038967372663610457174825489861196282311873429764997537950975786243600541752690823500391334917187671400990476363521398642828702878362601772962745386996477732469337205896742007446770464256765767011916064113225158786 (-104844326232661739330637/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342258858972264533722172154754123281516575422518755868609385594483542801865509650295360698799546888934906483162811891086760934237047321779294082797746486173023036170228631361229532558205437429376533091174215666043560400216725215401134680281944194 (-104417797434204743552583/27125000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 121 11 1 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 121 11 1 :=
  .leaf (decodeClippedLeaf 16 3357684607095585198957433723634786802411688857947176104795882234364629042728812918699294794833515458148287550011319332145201707604506491351290237393686814802164112819688573291210777010777944436918846760463281101160786963479717127737575588982243594 (-26224930924750095621339/6781250000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 121 11 1 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree16_packet1 from rfl]
  exact packedTree16OK_packet1

private theorem numeric310Signed330BoxG16S8Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (101/32:ℚ) (101/69:ℚ) supportGrid310SharedP101D32N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101D32N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG16S8Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S8Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP509D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228697150141, 10228697150144), (10459013079685, 10459013079688), (10690934458853, 10690934458856),
  (10924448265647, 10924448265650), (11159541774312, 11159541774315), (11396202544380, 11396202544383), (11634418410277, 11634418410280),
  (11874177471452, 11874177471455), (12115468082989, 12115468082992), (12358278846678, 12358278846681), (12602598602513, 12602598602516),
  (12848416420597, 12848416420600), (13095721593418, 13095721593421), (13344503628493, 13344503628496), (13594752241332, 13594752241335),
  (13846457348730, 13846457348733), (14099609062356, 14099609062359), (14354197682616, 14354197682619), (14610213692787, 14610213692790),
  (14867647753402, 14867647753405), (15126490696872, 15126490696875), (15386733522332, 15386733522335), (15648367390699, 15648367390702),
  (15911383619935, 15911383619938), (16175773680498, 16175773680501), (16441529190974, 16441529190977), (16708641913885, 16708641913888),
  (16977103751659, 16977103751662), (17246906742753, 17246906742756), (17518043057925, 17518043057928), (17790504996654, 17790504996657),
  (18064284983680, 18064284983683), (18339375565684, 18339375565687), (18615769408084, 18615769408087), (18893459291950, 18893459291953),
  (19172438111023, 19172438111026), (19452698868851, 19452698868854), (19734234676015, 19734234676018), (20017038747456, 20017038747459),
  (20301104399896, 20301104399899), (20586425049345, 20586425049348), (20872994208689, 20872994208692), (21160805485366, 21160805485369),
  (21449852579114, 21449852579117), (21740129279791, 21740129279794), (22031629465275, 22031629465278), (22324347099421, 22324347099424),
  (22618276230090, 22618276230093), (22913410987238, 22913410987241), (23209745581068, 23209745581071), (23507274300235, 23507274300238),
  (23805991510108, 23805991510111), (24105891651088, 24105891651091), (24406969236973, 24406969236976), (24709218853377, 24709218853380),
  (25012635156187, 25012635156190), (25317212870078, 25317212870081), (25622946787064, 25622946787067), (25929831765089, 25929831765092),
  (26237862726666, 26237862726669), (26547034657549, 26547034657552), (26857342605445, 26857342605448), (27168781678763, 27168781678766),
  (27481347045396, 27481347045399)
]

private def supportGrid310SharedP509D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP509D160N64[i.val]!⟩

private theorem supportGridValid310SharedP509D160N64 : supportGrid310SharedP509D160N64.Valid (509/349:ℚ) (509/349:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[872408342089398000558643095970796876968973310464107730896070542912060106616966275571442477214309596157470833542225748742091225996499382417151166937764716965514091603824041890047453559904321329626498393479589867521927543638555695999933094979526006972698431408846850510866255652643385421602293821078895409372018900901553473601970760244947347009844476651467707735841533444287129215839674893450204971171364210957653809,
  955142167903187639554876719482469827023502309996597201040259982581605575911670816378623660207801728451778009530311486177385133894560566390279434349710255348645216895832995629442797941606439970487580127223189567724710295839297167183934985767097955340662446511831536245821323668099416254017585648461322687896205134661258897774500051669594203176844961849813794965311204529525705960231428342243338737886762832061465932,
  874283269759554377524801580560477730252375626411789658734560432697459371271552555215681950634021038208061723259031884020578456393857507259168164893017125358643489112022338876500845040257500152030833689232602245141495743663547420894021911287952656940019928177968954472068352281263560588830358166280048794264363472074998856291128780360021095241667036417769605838834332871957976045302200005745704226723811603725241537,
  960964325478095380519331216728477397279280444411097393316530547984254626006707537592762521373536061432256485403373859750975968297931355310399954091562955295005762433549432319268508174462811499555322596402744692835761612571075343941454283337672518376483910348198101553947614456588062666908545174575782429517677871635201463203683300227402281610162136622668319148480806696379534243879199300199000661311216795890570317,
  962131787094541223379576666944566277712826621448854453053717575035373764446063254142477536137290925390815489541258348112081270104544780203684526407447307980744668990063818988927724046150913536475946964880534979003060293964500485069759379129107763924111702314448268636676438465146090760590566148800223455002242281814956842593581641490505342531470522275959314540090923418847035823779645092287117708687805379987510654,
  857738041395766789882222215509558290977033610039220103628637740611224662637797911857649175748696150121891731854180374077221088497743744339719909715780152538027648401354719476949541172321719712109786207184567874767518223394617260372491008166342284807991325223711816161451179356649202437438627370435112925545993540095872954174818037097523723738581673512976005254536710820646207778968427352213621152691615508508247931,
  868991748671671844117912834585024105858886904795048257477195332378487080355830734882642146354012928257220093387132808207481898791139523457333567626677530767007270263571685373177917429112739810980838757309043561498677110347995273603958948794262851983327139953333454278536717286762326587626465118896704280748962513884445692882843117716752402479058859459971199039096585228734713417846047349339062905930365408901179629,
  964252569647703831097861814991121169673949756614069315012391590432892193072509773228706383690546170708212550541713327148875814825385746740447743864682293820175901935469320916251875852647131096356253895643130943275117840562309361745503825698783280030235349912732967009744143084957251376197801931826096217179529184859332593513143745173481735071111963223565515621618070226512041656993384041527607086906205622843715170,
  387125388752823122579074123650891100102516783082511704639991417153265578802518040690165754452572504333051073881008459798683516330489696307846047168359258751408099391628990973222471100245270353926187857813269697623306376730850963161153270974906289133629361224508258966320292236186767405804259238514605555817378352928682229618037124789431320589319911983747793048400532999845041460415935587369795210499545391800807688,
  856970323443788235153970690203831798196666296631405475793728470849229217506369610194824968355282746575945747264494083077191484588774472078692022923003383980070659093536398102373287038657850799692871892502097921339334191017686005341078184670227192448966259162845644885056532275239230616613457745699261985739813378917198574576078787289133649392675201383206206734729252686410121728907102794405517234522046750499304148,
  890357830890274601869045370591358566722676572809245550958486708371660055890604493970849872706784493073861062362711080433598091644902736891662860954044725944777033134273127422775428541392414258619111875863895422282784063850969149501076896257898241168850186005724808958892095638392150487712190284853910357633921388095225186878450909402105388995108337728928685895828954079931760868241187143884924392031992701334016103,
  362445366444422660715150331270277290809648367930755803395136782651230190987240466301829122919499312881777872239777695972520647254475912493792059523280607340915941302911329480346436068713160929878737433082722995689817476824989441824229890381344304433929102708889159420583627270409204699]

private def model_packet0 : ClippedChartReplay 64 187 20 1 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP509D160N64 (by decide) (509/349:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(75731/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996673535279/10000000000000:ℚ),(303983/50000000:ℚ),(341813/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1220297062/1220703125:ℚ),(303983/50000000:ℚ),(75723/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(75731/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993347787173/10000000000000:ℚ),(18997/3125000:ℚ),(18997/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(75731/100000000:ℚ),(75731/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9995981637971/10000000000000:ℚ),(99299/25000000:ℚ),(99299/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1220297062/1220703125:ℚ),(303983/50000000:ℚ),(16769/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9992031541529/10000000000000:ℚ),(818611/100000000:ℚ),(397089/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997622149673/10000000000000:ℚ),(397233/100000000:ℚ),(134677/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993671138711/10000000000000:ℚ),(409343/50000000:ℚ),(134641/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9994664712971/10000000000000:ℚ),(18997/3125000:ℚ),(99299/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9996305113711/10000000000000:ℚ),(607959/100000000:ℚ),(134677/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9990714972779/10000000000000:ℚ),(30387/5000000:ℚ),(818611/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996673535279/10000000000000:ℚ),(341813/100000000:ℚ),(303983/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(341531/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(384149/25000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(48063/3125000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(5445136893/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(5445136893/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 187 20 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400859427515991848187448287350281799685421027527505272118621980707969692569735034576451335077271814471839007902585776084305970854299830543948803673721670838957213219923266858580498320556574600026403176387433717754404179192914907619478926645796993 (-771061124249981966116731/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400865105747032387079078538256254124382424883421549992423742184929500585979100095162087793958338098414646953315380766198570796211384507426662796188391614135435156897445910003855651994364595171157369968844063610735084559634430894345401669903798530 (-30842495815588351017/7874000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400828640043102697959667057046483867632772116302387461413796704868718961505172265028548302774537760005395459047515907810003830431818395743817111691324681288820330612538947792718351410737157302841971451077291916014190749056041606851229487183986819 (-308421652031069969466489/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400496046776331639298784462049356852429898504034604067236625046710379185509530546239956454759735472094076497196008192483548164715207250550184853766424904366945094900453414913622955148563329084916980589989704348267531903709506390717424945762017411 (-77097872737083445887/19685000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400522927209513691615876810785543354650146757260405051172306414108564417472472243982050401664967150310509589562599780619284838917666528488168932044362500705050373659532594400942272685757625092118947742170523558966660597009599978509097728714821893 (-96373102227108289840989/24606250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400822388779571827845799318951908214694083387757087981941608836902078756499489035180445696336025869861635299979156257082793460303542705296984976197105322747112262869623113440859961192631249520348832332850295256043899110228238057041685633473007879 (-12336843243750025064691/3149600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400806135494391599735106856373434529466618240078684934618395751238277127822366451610759468203876898701071395354279511070762413427625177608882567581564525755587316024381726575457309666389888490532274903949775087431259042785180365681849741735448841 (-1542098055377382750156699/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400801394952880745583588041721184043112372974342668711975550010663192895565505541019415059416759438110329944560142881026000801947015934851483657110447038392690383460824024924143693247175920549952570050538171232175434147561488442864880661146718471 (-1542095906825918355663963/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400784829104523996787457896104817188950625282145158522180411182568184739217253317470412155516458220390916599002463263984318315924290489422810216510121695914852683267648512908851912335136888426418209935699372682344134869540605637654963798015561991 (-308417677690651193973087/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400792565043143092476069329717893720373789180899027921086442351377818449985046162127758660044948468520847588484353534301622416989811710480169457986581929031523939339584478811225395370286868366357880208621815031281907356742778332377760637016166665 (-1542091902427283269928139/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400775243833777081549753926256628996337197963140490589707629617929654368308231550969924688260468307797868544452002350608893276819202133955087014188453906516253891304570084776294171930144701210904246745874556565667727873445518036179401179805602057 (-308416810510756667852913/78740000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3396738151798638848680000263972822944243762350458337758893380881711411083763109622099192144835978299184231831605415718007317900668681956012580524521911409029527570787741688516858815447383583182688633483693552340548627042677681152881817781944275212 (-1540253441086880506877199/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400531079899035248056681037435080477870789863264907463241103945406499948154025147789383819882260131742630822418291144083911630257514034075291604959594702821239520400341014009292488458661510557158155783742672944386772333170977541324051033201393794 (-77098667467263273687/19685000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400795326017869773201975714279896106152594977174285474552124995752191244364791923367428530432659090180888115165702861436058520380297060905878675420502137359837265449117042587300974624470714249795233949932526281846896941220090888138656241261564165 (-1542093174154821474536463/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3392120239240693089520512773023349393146096883786926067269059958844756544855465392748495427682115609361395991825545933193325565321807664711436395532768058898117806603786752920262627896786232115778954015573096615316573013562645922540884948440142082 (-769079731591271115872949/196850000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3400868569988905918834426613588038245110689182384546179171093959958106719602162283801865472921794691207554697353181698688248052969060523177208721044280884720034129823167734266870108749903901118322670216843200492126089749609296446728029580693164289 (-192765793700588277908211/49212500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400568274917043667932935823462182666392988379470618124345886656850825904330907622620150779513393217837886009265564048245006849002374536686437651159200012106130025478799578385507542000028039417058041220397116761685060996308845671598017042975379713 (-1541990226738379438258269/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399747718437828574933122260699918017451249882243855961015495438469663016710449220173344993823296871403643686548441947827237666313953152544317821375669301225724390878814117161829513029053428952947299962213562147510284726568862445508467976280035585 (-1541618103997451977213431/393700000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400773420548580310818211551321188955997372714164443824872904162230638469309701733424366401849068117654398479633217789686182181919582453733896441377903879209928485912762594440351972798400675819097439822011128079900594116567217924339821997175697536 (-1542083236865111254981731/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400454085169880528697344764487255230294438753649478345165673797402263651239406148920414276708068343201016670774633304368382047501708998107562873822666378492883587295317988212934274489123334457726471002402440938552662367300593199947206477368021120 (-1541938401705445638883107/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399390953618738234323859199037908199435749608522467685395161455793543051647703392034021470531290503992284880602429810647607993793775074665093947725470946559447250181669408369059477414444795354388496369656509768533990461287445699873063054812815488 (-1541456361696927947767419/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399184792156878102880558831871070240140141845744081064633863122784806093187645946660600897067399071836238447787969920017113599568303220488443749116040952072194268044510153729857528790026435697798473668896355302970443711361218773274565815238492288 (-15413628562988236149/3937000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3388720776085698674213275889219097761305833591564826569693987486851801970047984231440867180004327268922732927786809485039995575256596121101084335113992807266634445535247739300063729059104093750364148723308504266648626997167973485998477549863784721 (-1536617970729541265962257/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400440644953289774207283091194744668273295905493690607840655524674146693466001561670743586355094510147084320228930333043443696355062461351300369774441997217025159649005851063785828444334182399588341177148238755646375501988407311073946269441937681 (-1541932310551171797787581/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399693228257385287370324217949383093936597438364071999362961904132089254804400923411370911936877861625817176971911296744513754810466122771946001714665910099866199111320268211404182718994514193504294010939705960594291394202149393595429386302980226 (-192699173517792295808211/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399179660911396233286810338264944949284042654590242838390768775188437359379523846443936557810763987122350499138660454476601465089737629215575922571273976488531808528815020881376412810516500203327108171118171683954684314484220941402873515740176514 (-770680278459511702530081/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384539878942420688235260061053856775880442877810962128804973935207784174014677158583208702037171427826551571516350064219110715782548493843533205060493202531257101304787993821248388639662238589215556774826768774932968483841837659129614286131339394 (-1534722118600036548757581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397382005895382564351216222706095692717889703348444063535299200820357030906139899027695834777301614330195728889323699747735622941745464061091248057933126812144812167179042718803621837485687372544968433495814462900657819280095237130531086388187266 (-1540545406370088349897257/393700000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤187) (j : Fin n) :
    Fin 187 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem supportThrough187 : ∀ j : Fin 59,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h187 : j.val<187
  · let offset : Fin 59 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough187 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400859427515991848187448287350281799685421027527505272118621980707969692569735034576451335077271814471839007902585776084305970854299830543948803673721670838957213219923266858580498320556574600026403176387433717754404179192914907619478926645796993 (-771061124249981966116731/196850000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400865105747032387079078538256254124382424883421549992423742184929500585979100095162087793958338098414646953315380766198570796211384507426662796188391614135435156897445910003855651994364595171157369968844063610735084559634430894345401669903798530 (-30842495815588351017/7874000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 187 20 1 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3400828640043102697959667057046483867632772116302387461413796704868718961505172265028548302774537760005395459047515907810003830431818395743817111691324681288820330612538947792718351410737157302841971451077291916014190749056041606851229487183986819 (-308421652031069969466489/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400496046776331639298784462049356852429898504034604067236625046710379185509530546239956454759735472094076497196008192483548164715207250550184853766424904366945094900453414913622955148563329084916980589989704348267531903709506390717424945762017411 (-77097872737083445887/19685000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400522927209513691615876810785543354650146757260405051172306414108564417472472243982050401664967150310509589562599780619284838917666528488168932044362500705050373659532594400942272685757625092118947742170523558966660597009599978509097728714821893 (-96373102227108289840989/24606250000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 187 20 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400822388779571827845799318951908214694083387757087981941608836902078756499489035180445696336025869861635299979156257082793460303542705296984976197105322747112262869623113440859961192631249520348832332850295256043899110228238057041685633473007879 (-12336843243750025064691/3149600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400806135494391599735106856373434529466618240078684934618395751238277127822366451610759468203876898701071395354279511070762413427625177608882567581564525755587316024381726575457309666389888490532274903949775087431259042785180365681849741735448841 (-1542098055377382750156699/393700000000000000000000:ℚ) true))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 187 20 1 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400801394952880745583588041721184043112372974342668711975550010663192895565505541019415059416759438110329944560142881026000801947015934851483657110447038392690383460824024924143693247175920549952570050538171232175434147561488442864880661146718471 (-1542095906825918355663963/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400784829104523996787457896104817188950625282145158522180411182568184739217253317470412155516458220390916599002463263984318315924290489422810216510121695914852683267648512908851912335136888426418209935699372682344134869540605637654963798015561991 (-308417677690651193973087/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400792565043143092476069329717893720373789180899027921086442351377818449985046162127758660044948468520847588484353534301622416989811710480169457986581929031523939339584478811225395370286868366357880208621815031281907356742778332377760637016166665 (-1542091902427283269928139/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400775243833777081549753926256628996337197963140490589707629617929654368308231550969924688260468307797868544452002350608893276819202133955087014188453906516253891304570084776294171930144701210904246745874556565667727873445518036179401179805602057 (-308416810510756667852913/78740000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 187 20 1 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3396738151798638848680000263972822944243762350458337758893380881711411083763109622099192144835978299184231831605415718007317900668681956012580524521911409029527570787741688516858815447383583182688633483693552340548627042677681152881817781944275212 (-1540253441086880506877199/393700000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 187 20 1 :=
  .split 1 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400531079899035248056681037435080477870789863264907463241103945406499948154025147789383819882260131742630822418291144083911630257514034075291604959594702821239520400341014009292488458661510557158155783742672944386772333170977541324051033201393794 (-77098667467263273687/19685000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 187 20 1 :=
  .split 0 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 187 20 1 :=
  .split 1 false packedTree3_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400795326017869773201975714279896106152594977174285474552124995752191244364791923367428530432659090180888115165702861436058520380297060905878675420502137359837265449117042587300974624470714249795233949932526281846896941220090888138656241261564165 (-1542093174154821474536463/393700000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 187 20 1 :=
  .split 2 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 187 20 1 :=
  .split 0 true packedTree2_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3392120239240693089520512773023349393146096883786926067269059958844756544855465392748495427682115609361395991825545933193325565321807664711436395532768058898117806603786752920262627896786232115778954015573096615316573013562645922540884948440142082 (-769079731591271115872949/196850000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 187 20 1 :=
  .split 1 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17 : ClippedChartTree 187 20 1 :=
  .split 2 false packedTree1_packet0 packedTree16_packet0

private theorem packedTree17OK : packedTree17.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree16OK_packet0⟩

private def packedTree18 : ClippedChartTree 187 20 1 :=
  .split 0 false packedTree0_packet0 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400868569988905918834426613588038245110689182384546179171093959958106719602162283801865472921794691207554697353181698688248052969060523177208721044280884720034129823167734266870108749903901118322670216843200492126089749609296446728029580693164289 (-192765793700588277908211/49212500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 187 20 1 :=
  .split 1 false packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 187 20 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400568274917043667932935823462182666392988379470618124345886656850825904330907622620150779513393217837886009265564048245006849002374536686437651159200012106130025478799578385507542000028039417058041220397116761685060996308845671598017042975379713 (-1541990226738379438258269/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399747718437828574933122260699918017451249882243855961015495438469663016710449220173344993823296871403643686548441947827237666313953152544317821375669301225724390878814117161829513029053428952947299962213562147510284726568862445508467976280035585 (-1541618103997451977213431/393700000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 187 20 1 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 187 20 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400773420548580310818211551321188955997372714164443824872904162230638469309701733424366401849068117654398479633217789686182181919582453733896441377903879209928485912762594440351972798400675819097439822011128079900594116567217924339821997175697536 (-1542083236865111254981731/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400454085169880528697344764487255230294438753649478345165673797402263651239406148920414276708068343201016670774633304368382047501708998107562873822666378492883587295317988212934274489123334457726471002402440938552662367300593199947206477368021120 (-1541938401705445638883107/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399390953618738234323859199037908199435749608522467685395161455793543051647703392034021470531290503992284880602429810647607993793775074665093947725470946559447250181669408369059477414444795354388496369656509768533990461287445699873063054812815488 (-1541456361696927947767419/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399184792156878102880558831871070240140141845744081064633863122784806093187645946660600897067399071836238447787969920017113599568303220488443749116040952072194268044510153729857528790026435697798473668896355302970443711361218773274565815238492288 (-15413628562988236149/3937000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 187 20 1 :=
  .split 0 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3388720776085698674213275889219097761305833591564826569693987486851801970047984231440867180004327268922732927786809485039995575256596121101084335113992807266634445535247739300063729059104093750364148723308504266648626997167973485998477549863784721 (-1536617970729541265962257/393700000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 187 20 1 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 187 20 1 :=
  .leaf (decodeClippedLeaf 16 3400440644953289774207283091194744668273295905493690607840655524674146693466001561670743586355094510147084320228930333043443696355062461351300369774441997217025159649005851063785828444334182399588341177148238755646375501988407311073946269441937681 (-1541932310551171797787581/393700000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 187 20 1 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 187 20 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399693228257385287370324217949383093936597438364071999362961904132089254804400923411370911936877861625817176971911296744513754810466122771946001714665910099866199111320268211404182718994514193504294010939705960594291394202149393595429386302980226 (-192699173517792295808211/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399179660911396233286810338264944949284042654590242838390768775188437359379523846443936557810763987122350499138660454476601465089737629215575922571273976488531808528815020881376412810516500203327108171118171683954684314484220941402873515740176514 (-770680278459511702530081/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384539878942420688235260061053856775880442877810962128804973935207784174014677158583208702037171427826551571516350064219110715782548493843533205060493202531257101304787993821248388639662238589215556774826768774932968483841837659129614286131339394 (-1534722118600036548757581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397382005895382564351216222706095692717889703348444063535299200820357030906139899027695834777301614330195728889323699747735622941745464061091248057933126812144812167179042718803621837485687372544968433495814462900657819280095237130531086388187266 (-1540545406370088349897257/393700000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 187 20 1 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree30 from rfl]
  exact packedTree30OK

private theorem numeric310Signed330BoxG16S12Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (127/40:ℚ) (509/160:ℚ) (509/349:ℚ) supportGrid310SharedP509D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP509D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG16S12Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S12Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP511D160N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113939773582, 10113939773585), (10228282885425, 10228282885428), (10343027644219, 10343027644222),
  (10458172378630, 10458172378633), (10573715436907, 10573715436910), (10689655186512, 10689655186515), (10805990013749, 10805990013752),
  (10922718323415, 10922718323418), (11039838538448, 11039838538451), (11157349099593, 11157349099596), (11275248465071, 11275248465074),
  (11393535110258, 11393535110261), (11512207527377, 11512207527380), (11631264225187, 11631264225190), (11750703728694, 11750703728697),
  (11870524578852, 11870524578855), (11990725332292, 11990725332295), (12111304561035, 12111304561038), (12232260852233, 12232260852236),
  (12353592807901, 12353592807904), (12475299044663, 12475299044666), (12597378193500, 12597378193503), (12719828899512, 12719828899515),
  (12842649821672, 12842649821675), (12965839632600, 12965839632603), (13089397018330, 13089397018333), (13213320678094, 13213320678097),
  (13337609324101, 13337609324104), (13462261681324, 13462261681327), (13587276487298, 13587276487301), (13712652491912, 13712652491915),
  (13838388457215, 13838388457218), (13964483157220, 13964483157223), (14090935377716, 14090935377719), (14217743916081, 14217743916084),
  (14344907581103, 14344907581106), (14472425192802, 14472425192805), (14600295582256, 14600295582259), (14728517591431, 14728517591434),
  (14857090073017, 14857090073020), (14986011890262, 14986011890265), (15115281916818, 15115281916821), (15244899036578, 15244899036581),
  (15374862143529, 15374862143532), (15505170141602, 15505170141605), (15635821944522, 15635821944525), (15766816475670, 15766816475673),
  (15898152667935, 15898152667938), (16029829463585, 16029829463588), (16161845814125, 16161845814128), (16294200680170, 16294200680173),
  (16426893031310, 16426893031313), (16559921845988, 16559921845991), (16693286111373, 16693286111376), (16826984823238, 16826984823241),
  (16961016985839, 16961016985842), (17095381611802, 17095381611805), (17230077722001, 17230077722004), (17365104345453, 17365104345456),
  (17500460519198, 17500460519201), (17636145288200, 17636145288203), (17772157705231, 17772157705234), (17908496830773, 17908496830776),
  (18045161732913, 18045161732916), (18182151487242, 18182151487245), (18319465176753, 18319465176756), (18457101891750, 18457101891753),
  (18595060729749, 18595060729752), (18733340795382, 18733340795385), (18871941200310, 18871941200313), (19010861063128, 19010861063131),
  (19150099509281, 19150099509284), (19289655670971, 19289655670974), (19429528687076, 19429528687079), (19569717703064, 19569717703067),
  (19710221870911, 19710221870914), (19851040349018, 19851040349021), (19992172302135, 19992172302138), (20133616901277, 20133616901280),
  (20275373323651, 20275373323654), (20417440752580, 20417440752583), (20559818377427, 20559818377430), (20702505393521, 20702505393524),
  (20845501002089, 20845501002092), (20988804410179, 20988804410182), (21132414830596, 21132414830599), (21276331481831, 21276331481834),
  (21420553587994, 21420553587997), (21565080378748, 21565080378751), (21709911089241, 21709911089244), (21855044960048, 21855044960051),
  (22000481237102, 22000481237105), (22146219171635, 22146219171638), (22292258020116, 22292258020119), (22438597044192, 22438597044195),
  (22585235510625, 22585235510628), (22732172691242, 22732172691245), (22879407862867, 22879407862870), (23026940307275, 23026940307278),
  (23174769311128, 23174769311131), (23322894165925, 23322894165928), (23471314167950, 23471314167953), (23620028618212, 23620028618215),
  (23769036822399, 23769036822402), (23918338090827, 23918338090830), (24067931738384, 24067931738387), (24217817084485, 24217817084488),
  (24367993453022, 24367993453025), (24518460172313, 24518460172316), (24669216575058, 24669216575061), (24820261998292, 24820261998295),
  (24971595783336, 24971595783339), (25123217275752, 25123217275755), (25275125825300, 25275125825303), (25427320785895, 25427320785898),
  (25579801515558, 25579801515561), (25732567376380, 25732567376383), (25885617734474, 25885617734477), (26038951959936, 26038951959939),
  (26192569426804, 26192569426807), (26346469513018, 26346469513021), (26500651600378, 26500651600381), (26655115074507, 26655115074510),
  (26809859324809, 26809859324812), (26964883744435, 26964883744438), (27120187730242, 27120187730245), (27275770682759, 27275770682762),
  (27431632006146, 27431632006149)
]

private def supportGrid310SharedP511D160N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP511D160N128[i.val]!⟩

private theorem supportGridValid310SharedP511D160N128 : supportGrid310SharedP511D160N128.Valid (511/351:ℚ) (511/351:ℚ) := by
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

private def model_packet1 : ClippedChartReplay 128 77 5 1 where
  core := ⟨⟨(3664951619/3165100000:ℚ),(36820813419/15825500000:ℚ),(877/1250:ℚ),(1213242281299/5000000000000:ℚ),(168388840201/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N128 (by decide) (511/351:ℚ) 16028686602507986398514066062778274050617349588489227178617974014785774185836464451696177484911542528193901294411325132498569868258540111379166814880593848437339661302956602513123233055982473808983604140185064164000544008131195884821625551691291039254313017358345630584381638017879612675736027068030813855478515749136656653514911700507929929221675562549453550060940579783735685896193165926696943819282673914385289029051392984520836591274263779485298178112788825445864827159768276958696358677303151438827998510420143969586134424965373144806029250071918887556615268461788676035146237269484016158768484907095524666217561384752530800540095546663997605829147531661211508178765552888964868706339645871590526662610423615807573976696562073657230797672977817538798467833674945091138662770569762863825314486059398133667783676828066644847705232975132364967142035780899843471086139901733972323468242760329452001699622244686285256696482247330134014362418073388114653875301459609345194283720734104054319569410443673869158218081660093522715771697235954760321977018052710683382392196663221139104496820212534351180510151987228730432581437277815992526239798964171105273706642673916666911545016568527251500148883362282132475699036718734284338094338299500383623452123837741484913188651743135981017767249912629055610142131717702068117635312360108698289540765471218528315462431259850193823815002694111257884056507556120535905280956163435019710119196547928731292191130959296479252246539871276286798628762381709749732787390145101754841826642002624129460222167950475757049470489097116295359250833385845665412816630617750274223092808129478877124171966213111072132065860882255540695755695114479244683345271113934686621399805878178051019561468022158547607287241174288697464766619790626779601544962237021665735612696223980198200555587228820088093624119366385284046388760692838894425413036716462573567145256559528884078924501491445870319933619148715545080750707158026128151126963297387450600598389987951587097869822241598428 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(41163/12500000:ℚ),(41163/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4985393696261/5000000000000:ℚ),(2666313/100000000:ℚ),(329007/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1497809/100000000:ℚ),(41163/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985393696261/5000000000000:ℚ),(1496467/100000000:ℚ),(2666313/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1497809/100000000:ℚ),(1497809/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩],![⟨(13139490047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(13139490047/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(13139490047/10000000000000:ℚ)⟩],![⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(13139490047/10000000000000:ℚ),(13139490047/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩,⟨(29991096819/2500000000000:ℚ),(29991096819/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 77 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3427315842702628926436448843439679783099303144652338165284121549585329221759372280790492832207485518543351262636962272321095250699273036030245857175450510724976698627320688871315543629438372536498361975853543938062075784091465023780601258834759936 (-62470684782381258511971741/15825500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3427023570085631681653218681575521967704919878844470616652234377557763828093390548219477303380437688373784921741434185457942748991012397955623533238105926928553608025472435212339263270890286795995927829527577775854727355357006837106860478255960320 (-624653576898215867517/158255000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3426030218263652241434343948449300589245794279651077184891841512204805419359961453374126285103702563609152793407030905650134256058615623998407792310935037150183235368697589854244426662477106127048950143200359986108687358998485687915901885883453696 (-31223626081364261850482247/7912750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3425257900701350346983716626095984470492468986287910473787167120109621523503186798029404871944842942921691209379991926880081897536320565222693378944767719218204389998624385783520372548856562702069826442366735440066843947676075257888133107426365696 (-62433174442535446277292753/15825500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3426448505934658295938430993465186153167007937666491211950138736144145351804521807022692702333591017568324014747593822571992833285083200235333774898611031148060147607303609526445447861348877742241099800891034297059383408706543716567281037738291328 (-62454876152463973925264181/15825500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3426950247973801886052778236311727479274748086405804806048669603764713897104392090481642200078044267736052749325553635843564716930635436667109270785714835321226621599719557166291695506535356864856864983685082474434320727193044466651186741828751617 (-312320108876801802327/79127500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3427181779146824251414401064253102855365133263892032577245804596963871878464589598241794047009847113073821886410753158148035998766558908671841262962184714463505245310883327693801535254272086356684368605164251947970065635930908979799286881421463809 (-31234120831097702649421533/7912750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3415175888925767004296721340712710928899002294289192463091522706119957208371349970681256591382362612802144389490026415034982396813046680115218037987837007173581472498046199899667522230796998043943594012384009463377601936718438221632052644195176706 (-62249406808700153094107247/15825500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425500319491689080593622540800943717489872883054910673049079227180527060696848900664935441537507287867895021768803930084775911974623398002265366855155223346837734189895278959494696677587901926688715421489645307208816374937110320416550660111962370 (-31218796837298768211117753/7912750000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3427177611637804207591198357103412464348767230355993181273892664296086695166805008126442887473713188498932469866392447868175313000631111719895781867948246401631408435761856610900091628707591127417768010749218176106395955611173748912009122227261570 (-15617041230724339161480357/3956375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422089057076780917433684367832062622286622289751019083895188340679816086530621553542201124509937891054301836994968686576353310247863755595463147918237543001737657417242134451051446032321115586814165471049665643069030419801502898478962448557863042 (-62375415430135544959964181/15825500000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (1021/320:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤77) (j : Fin n) :
    Fin 77 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N128 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough77 : ∀ j : Fin 13,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N128 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP511D160N128 (511/351:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h77 : j.val<77
  · let offset : Fin 13 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough77 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG16S15 (p : ℝ) (hL : (1021/320 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(1021/320 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (1021/320:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG16S15 (p K : ℝ) (hL : (1021/320 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36820813419/15825500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3664951619/3165100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6213242281299/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1213242281299/5000000000000:ℚ):ℚ):ℝ)=(6213242281299/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(55118644393/39062500000 : ℝ) := by
    change (1:ℝ)+(((1213242281299/5000000000000:ℚ):ℚ):ℝ)+(((168388840201/1000000000000:ℚ):ℚ):ℝ)=(55118644393/39062500000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (1021/320 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6213242281299/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1021/320:ℚ)) ⟨6213242281299, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(55118644393/39062500000:ℚ)) (y:=(3:ℚ)) (p:=(1021/320:ℚ)) ⟨55118644393, 39062500000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S15 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (1021/320 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3664951619/3165100000:ℚ):ℝ) ((36820813419/15825500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S8Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S12Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S15⟩

#print axioms solution
