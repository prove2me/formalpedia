-- Prove2me | solution 1 for Hlawka310.positive_310_box_1_off02_max
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:27:24.735952+00:00
-- url     : https://prove2.me/submissions/60bc6664-fc08-4951-853e-9d024c60ae2c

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def positive310Order (cyclic : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if cyclic then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,1,2],![1,0,2],![2,0,1]]







end HlawkaSchatten.MiddlePrimal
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

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩



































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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[1016017849274847660839152850458449929514622009897968373381294618732427065173187610310314934227120988605340238120677231098243782728248865145393183108401499378831935712879194123170676235528856450621059418092140981825133057376227999539640672852401109460246416407310120564512909063028650563765748121294258586045037045490090617769645974323911630831339997365015373273468029336967699123301959247185642955852440630282661796,
  939041534457637287689283754353885827666131448944393135893199462736275178129253392026765972013291341205159821902179813564410899316133729733734339436856118065158765094128741155568376832194191151846877078441049356080416287546571918483386251538933428730165802908243665230699815208223333689091870724592459897342278455081495509880936987588259203800299973585955788561123220950303718314757049846863360335088838957209532047,
  935309071986570673389930848661820021294389047096417637117985573227942728406796901177204734379051410929618466719415201835959257830414796829054760432165938148991038857500564957934217315151034100720687634129856957772440919791475235840829193935643759495392463781449501300134847581887381987615076808496079808179221344649428128080545193647359941737872788885650893734940240621785461829834141612521869471558612938073627234,
  1010514884537515596642810591045960916402862603479752229275114095048260659696181371677241745986647365126706456054137536330799277139707274495975247126595795593377424470914224635795260920791220671584705139221461811878400416054470456493646058727757191775614911664707203453580700454616830309664712780913472995432149415644758003554082236523754944142746309610532315942243293175358147448207049735766098817767201824514175715,
  947289309406664924835105891445010420318285889305557229537607703619685364270540955875580333616310713751188644938812205615585572238062677238768096415920682772948315579532740536088001439243049364842843934139692474189577345269065438279889380062174735846604800711785780753383508225150749601676857600322487862437502111627852538871466761351117288756643028854843343011688880681367496314861660215592632292907749463547006076,
  1000637551317249877167735090585785817754019673015076426922641282644644291312503695973750620749646682769276347775801590505123518597651203160071621170836144392645276419243571478080418607353678219831833819225232999072930928148506714722341671813946057391300351588672451945492971645468965097275649185850248045187847494898487315052863104435744252368563786236300506350396051438494486784513047110708346582163908780735455168,
  1023443540117705851917632856015370889044358206048850775193790524669937272745019395811414989760084463285344088228456223636362336451647172774534735710134302343478546996407776338616430680187733889258970168316774282482642862845716580491089284221438845246418370568693401362529154497997102104040268513424546911171529110566473132802335036580918164692199493481790039817658274589200845295509989786695999923831516939070096444,
  925732524893007535983408859238938453817288778002604669995499711273393024459287861142768896962930881885766380404556862130455427699972405945910637567268119087875021732001588374330471440400581785744397425197088875308419671681870707993050450275150720679416372527406396144484994072917948607840857326967043130843348855682228733105865810588142064387236487727567667070719524389746652055478169939794836271737708116562489719,
  367602133013709287109166384106760253074388454758189640249712563856457514592031851272887030321157309507202423097965455149714382398007466615342690534806320244179437746240342554788874305008544722473219259390893062562654788049323168233009563708962412995362082615188200942737044594643342805520219096983913308598669219466496600685758378210369682814370042205363327614752355328369880173327396133378353666911212121186622617,
  911621838988628829641384941793472427570465519353093861644692477930323088085036986638428560522284040059565449884950298020749079433405045044468937875122700538834357779326983436086399974658770523025768757926567104693896775114758476962101233006131909505761291703785860499140583668316766795974850692789897124193599523792530787289248273111737609580527586664886329967208020166846926711778524761005817812765790823808508506,
  282953981019126027278972848473087237925322014846421066958552892744681517865586]

private def model_packet0 : ClippedChartReplay 64 163 25 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9979444210929/10000000000000:ℚ),(12836081179/625000000000:ℚ),(594570649/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(8433762317/625000000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4987762835089/5000000000000:ℚ),(12836081179/625000000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4988520548131/5000000000000:ℚ),(12836081179/625000000000:ℚ),(749421329/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2493125718999/2500000000000:ℚ),(6416026093/312500000000:ℚ),(1507134371/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995896117733/2000000000000:ℚ),(12823955267/625000000000:ℚ),(5095556137/1250000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4970388027591/5000000000000:ℚ),(6431366607/156250000000:ℚ),(5095556137/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1251278006917/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 163 25 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269195992249974245476299686091447010342636046281774936841114794554390271143144218487113079685212021012326304566671367988517781399999942710702172361052912964455837021146294190156528152684030164506145941815777557685965425051630805730169854510428290 (-1882676325386813421/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263554904133620935892795429484450549779998173001195803503120507271392865346899666082813073315470841478625922533663874691441956958758051473288512795331192788324347198137505442771472567539853381308881709512407256215996775840339106672103117529800834 (-469856925110688249/125000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269847504144543134567279123632127924807371201900314856054474872908545851641510357798108129381993739501042843457570383265922621333099288130483246839743533404478648186743588498367101071205606270993231438424039460020805043566845527678656191727042819 (-1883051561458189731/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269822863747459173176879971316532941935381071109937326393452738088892437629424331718051834663269829271579581322450927372259914239686899360977874319494602441452555368537918987159150555696551357849036033593400589747829640647173493887837315333521670 (-941518667630276151/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269765873061603154295974757842012616022327921811653340637062369994145061762463404024831452548109630354741113135201895651255188970801691838246810710310648052044832952427159746073218657347346234036630964268101787781863931877746789034068653069774976 (-1883004531070446733/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269772150372065567573258126832570734896238131694068095096264772611399542577909089953649049181111803107807521171567375748798285474220705687525502808360731724401725458428904547663958410483630806081508231527213732827510583899663624321538132952002689 (-941504057183368773/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269873655263647328044660695753749932600986240723168737082664958507004594353393874850151799929162904953182034115480594310071971971682139420805563490892945383581956576231326724645707761552854069679914938385126022372073208425163330407552848259612934 (-188306660538906051/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269727349650094387650369588381483699735418283276184019132202509769525496698503715700882230126709178365888571920303007053083700106129459127977989789609975809528371241046933484118702572602736610660420323138529986511610972936139147606514229829337350 (-1882982318974079369/500000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269844534794366312832569666561405826111614119129911400012086018550887666773752577896646450377808078959426848179589780728655548017930318119509547089126625295005596755608226435234974877340618556396263198411444806546213395752923238327081562415038592 (-117690614027170877/31250000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269873759451373099658622007073683373754276264827719485420020779733794503950752427398274460626583388653648449793628647057939658811225642543905691459845902715483761555189491059493618572222954732957668099234131611088417447575027626888529046396633353 (-1883066657519671401/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269723416563456605988023948234017861865085666379581454427848118487858658156061076841508087776221076192862677329421072912750371722219889165961925526820554580575588420921427853954790069756255368645291856154052816727315277866260153446505839410970889 (-941490048848790537/250000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3269536972628649762352013083807972632070728978133608253359269339095923122028008316091887984629686969634377646782672050845461929625660317663967384967498550464172604255511926345696315354945753312540611000149617742156962935067953177385915727100715137 (-14709943151242293/3906250000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268866915318939347267467800334295989315075336205829086830612515793086426961871686859644362387729742120818641278102959935090963830546994403131885362540764678620574710658993514819751081365790184171739880507937292988858431977197867957917442857926915 (-1882486787158728299/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269872847808774321376151103734479676869075408718263852810334808030371828441479660359456768738315284341127634759336147401573867335554078556575208240548000309128190618041655997265664367529831353087223489115312639584846775941438465875925744794632451 (-941533065564614043/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269097639037089248368689392574734530302843030570372417607688559685678436264504432585418192564336214943354421875022334369014799931768079700642364660909626765117953158317124986371478943715981755943992021485781191757117375613471137035851701585608963 (-1882619653618521417/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269648870245851568620998842169257285781374546676798448907924004412775049355928077612212481354278454277231601033452298726397113086346396680422034250793949578904703474644139341991463115735707258142295008906308406844950068176325023917820058665312384 (-1882937136749560407/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269375950498868115664049295983384265354274379450372886571353477786859322861842874376545733559726709806478548269272970922738210600292458308693538239309469218720915232598771870419958271844635898816472832880157840631017321547579156430389639806615811 (-1882779962239330397/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268727303766750813821858660875517491550015823520026096227920371340818006111191208997269978942362592896859683392798782925953507967692050994310905483487604208265904023711423199665760665128901372522364531094434895684520620719102513445480072414552193 (-1882406438021830491/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3263258724476916409739599678716647725131511480054935119949073757117328175543013876229371354967332809016753574919627005362857113275633528014923678774785151627566389136146969004718600861287695594516034176691844908545297724507603307089916775553826946 (-1879257179413476477/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269796947050737624954595175709063496455778658223893418629749676453857423151701456839171220948946860854793175652346514519540044789654940303685248508029474783465305994740789816480405499630982060158427012573701275630802895904768120008476345549140247 (-94151120622763091569/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268338735644447704391956283142162182163596645929597885853689250279519350601892749505297225932876478131569859444770652314268175933066494372166373115767372966285441985084493544557287652992050117730329538510104379624265156390545612003563532348981527 (-18821826558038713/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261534573901252584576024544277163836522391646690877162447792659469035530738038170078168389603031268217557661493629845396029437115627817943494605992074621073525332934222188818982035052815017935073175718246561508228171137743415207764239851284848770 (-939132125031697909/250000000000000000:ℚ) true))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤163) (j : Fin n) :
    Fin 163 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough163 : ∀ j : Fin 35,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h163 : j.val<163
  · let offset : Fin 35 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough163 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269195992249974245476299686091447010342636046281774936841114794554390271143144218487113079685212021012326304566671367988517781399999942710702172361052912964455837021146294190156528152684030164506145941815777557685965425051630805730169854510428290 (-1882676325386813421/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263554904133620935892795429484450549779998173001195803503120507271392865346899666082813073315470841478625922533663874691441956958758051473288512795331192788324347198137505442771472567539853381308881709512407256215996775840339106672103117529800834 (-469856925110688249/125000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 163 25 4 :=
  .leaf (decodeClippedLeaf 16 3269847504144543134567279123632127924807371201900314856054474872908545851641510357798108129381993739501042843457570383265922621333099288130483246839743533404478648186743588498367101071205606270993231438424039460020805043566845527678656191727042819 (-1883051561458189731/500000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3269822863747459173176879971316532941935381071109937326393452738088892437629424331718051834663269829271579581322450927372259914239686899360977874319494602441452555368537918987159150555696551357849036033593400589747829640647173493887837315333521670 (-941518667630276151/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269765873061603154295974757842012616022327921811653340637062369994145061762463404024831452548109630354741113135201895651255188970801691838246810710310648052044832952427159746073218657347346234036630964268101787781863931877746789034068653069774976 (-1883004531070446733/500000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3269772150372065567573258126832570734896238131694068095096264772611399542577909089953649049181111803107807521171567375748798285474220705687525502808360731724401725458428904547663958410483630806081508231527213732827510583899663624321538132952002689 (-941504057183368773/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269873655263647328044660695753749932600986240723168737082664958507004594353393874850151799929162904953182034115480594310071971971682139420805563490892945383581956576231326724645707761552854069679914938385126022372073208425163330407552848259612934 (-188306660538906051/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269727349650094387650369588381483699735418283276184019132202509769525496698503715700882230126709178365888571920303007053083700106129459127977989789609975809528371241046933484118702572602736610660420323138529986511610972936139147606514229829337350 (-1882982318974079369/500000000000000000:ℚ) true)))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3269844534794366312832569666561405826111614119129911400012086018550887666773752577896646450377808078959426848179589780728655548017930318119509547089126625295005596755608226435234974877340618556396263198411444806546213395752923238327081562415038592 (-117690614027170877/31250000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269873759451373099658622007073683373754276264827719485420020779733794503950752427398274460626583388653648449793628647057939658811225642543905691459845902715483761555189491059493618572222954732957668099234131611088417447575027626888529046396633353 (-1883066657519671401/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269723416563456605988023948234017861865085666379581454427848118487858658156061076841508087776221076192862677329421072912750371722219889165961925526820554580575588420921427853954790069756255368645291856154052816727315277866260153446505839410970889 (-941490048848790537/250000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 163 25 4 :=
  .split 1 true packedTree2_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 163 25 4 :=
  .leaf (decodeClippedLeaf 16 3269536972628649762352013083807972632070728978133608253359269339095923122028008316091887984629686969634377646782672050845461929625660317663967384967498550464172604255511926345696315354945753312540611000149617742156962935067953177385915727100715137 (-14709943151242293/3906250000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 false packedTree1_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3268866915318939347267467800334295989315075336205829086830612515793086426961871686859644362387729742120818641278102959935090963830546994403131885362540764678620574710658993514819751081365790184171739880507937292988858431977197867957917442857926915 (-1882486787158728299/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269872847808774321376151103734479676869075408718263852810334808030371828441479660359456768738315284341127634759336147401573867335554078556575208240548000309128190618041655997265664367529831353087223489115312639584846775941438465875925744794632451 (-941533065564614043/250000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 163 25 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 163 25 4 :=
  .leaf (decodeClippedLeaf 16 3269097639037089248368689392574734530302843030570372417607688559685678436264504432585418192564336214943354421875022334369014799931768079700642364660909626765117953158317124986371478943715981755943992021485781191757117375613471137035851701585608963 (-1882619653618521417/500000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 163 25 4 :=
  .leaf (decodeClippedLeaf 16 3269648870245851568620998842169257285781374546676798448907924004412775049355928077612212481354278454277231601033452298726397113086346396680422034250793949578904703474644139341991463115735707258142295008906308406844950068176325023917820058665312384 (-1882937136749560407/500000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 false packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3269375950498868115664049295983384265354274379450372886571353477786859322861842874376545733559726709806478548269272970922738210600292458308693538239309469218720915232598771870419958271844635898816472832880157840631017321547579156430389639806615811 (-1882779962239330397/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268727303766750813821858660875517491550015823520026096227920371340818006111191208997269978942362592896859683392798782925953507967692050994310905483487604208265904023711423199665760665128901372522364531094434895684520620719102513445480072414552193 (-1882406438021830491/500000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 163 25 4 :=
  .split 1 true packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 163 25 4 :=
  .leaf (decodeClippedLeaf 16 3263258724476916409739599678716647725131511480054935119949073757117328175543013876229371354967332809016753574919627005362857113275633528014923678774785151627566389136146969004718600861287695594516034176691844908545297724507603307089916775553826946 (-1879257179413476477/500000000000000000:ℚ) true)

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 true packedTree17_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 163 25 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269796947050737624954595175709063496455778658223893418629749676453857423151701456839171220948946860854793175652346514519540044789654940303685248508029474783465305994740789816480405499630982060158427012573701275630802895904768120008476345549140247 (-94151120622763091569/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268338735644447704391956283142162182163596645929597885853689250279519350601892749505297225932876478131569859444770652314268175933066494372166373115767372966285441985084493544557287652992050117730329538510104379624265156390545612003563532348981527 (-18821826558038713/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261534573901252584576024544277163836522391646690877162447792659469035530738038170078168389603031268217557661493629845396029437115627817943494605992074621073525332934222188818982035052815017935073175718246561508228171137743415207764239851284848770 (-939132125031697909/250000000000000000:ℚ) true))

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 163 25 4 :=
  .split 2 false packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 163 25 4 :=
  .split 1 false packedTree0_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree21OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Positive1BoxG5S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Positive1BoxG5S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1BoxG5S0Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[891954985016057019464925174863295996904039293090997058576752523547473971562762526379479761517173793908531565976177191895088051603566428246352393682754515589619913583638803985725461335559944001344978793006500264033189851338767411490838649452526505559021949884342612877190295323941936004350733971553076254808095811925283926773564345257379115331784926436603183998224579305080846100369871422055344453111930907264622388,
  373659836122182385626179610859606444514104756940456159132610630016630636363552643633385667114847064874164164454336182181585532439083174777456077415313120356270800011207602629694344023284478350644796116137644215014283922298491186272670335153432663805576677850120520254246591303797321471252767270689679367081409022806276318451007221796597487750176111212432574120741177722120879326435182460357408221521416792614195029,
  934981093565614639174444564118758551647722595574448643506968871787997056894930494973092540846868231023908428041555854449064513014380528833201499978658765925629222844996110379338967483724392582305362310750812403352270893635231609754103131824248803260751162506089900092402462824242771958840011873357065810870620335473405625080042952096910469787449442584665726976609157766748087442863647925444872395508147886664845919,
  891109450317879475131573495052914682477645129996481975391611386100396089176426074487963349220652140648733284872552956670789834299106334965972478683533005077832382325206435414256973997266207172860770760917484240867755658615088573477636658972148680885267471896394860054305720203277700917678090426748539154230276987023785644156433416771590484152171090547500207568585163435335277417090996421975837175972016022323431966,
  1004237388451115481974655463766636625555707129484567837976277998713530059645011333965426054515969102030378965801491272412672819557392189534964192373102632305878996002143821020075651673992383316001412713260841597866100333891601278565628897892127011706122772294963597249705489548240256458042123970361509978791515836568230111125447899734985085816744719121477637802280799583535999891327472935572330846822566838277744163,
  891466802102958309176077475572349761415708582565292269385033400591685325511148273163965823701634954090433578254051662348906227308184154031992718179148681715752285995035160299027091557567118342803547878773174419397925502981445721260290857775907740549074520202251932136181888324151339040231864826495092104800524382786289785741465037476025591676067211416347053536784487268576939032223908302630860625955895075499431822,
  1022904093547865826997489228531579291726648905328477267251758832380998190658981475411745134991379318585329559815204640779564706099518749849567890517211180255340608235806383083199677585077977000474093219938522764165732722611362484840543326679428721912627481777468445463967809716203178142907530994684549818680456985765676580868240600796656655422358608132961654241953836126696724086554360091938882722143697636321661765,
  893834483862665510624223298655691168997895455089963967741826281973014096912170050804264302544751406135176748887501824038689397135315912192331477164924838764828195441849203738926970435033020224479059742042388453638573629919085442227177545552673988558776854413058407330623894079296266545215033035476178011574646400768121584384863341987462209188308233109248295622357591961096009476574580025393655074788419499368319068,
  3682790255662441239152340570444768008272828559814538]

private def model_packet1 : ClippedChartReplay 128 130 22 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495082020547/2500000000000:ℚ),(12250680643/625000000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990147442187/5000000000000:ℚ),(12261746581/625000000000:ℚ),(55039533/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(7971908337/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996287846431/10000000000000:ℚ),(4264548321/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976585089641/10000000000000:ℚ),(12261746581/625000000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(2132024097/312500000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2132024097/312500000000:ℚ),(-3159323523/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(10009628962929/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 130 22 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313185899294006825759377300329871063784317756843007761534009287686134201297328902719694742863205688412031604203397853090798650869144123223504574424017806224777639861426256233698353996349128067890014428849850879121763763478247581249304711705530498 (-11829658219550039564509/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307734797495127289902491652611485192491162802685735501887489618434529342255407206425227306471344924209677103688771804331179779160188282371123317929495377047027060883641447086255133796717327790125011248361590268852563791669281507155949944268021890 (-29525488364255958216883/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313914952903289070945096419304777511674498178202976500675836210719042778014304917563550719283415204890384144792680173357819383466377572363905104467948134566005571782098723833839840402889320429904282308795385574535619377579427549719785702938923267 (-59161306487548112578221/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314081705357974074315196097487447864068094177579622900230232944957141166244096312616726700038281986735900383928700008786869360252383357506263415287166132613757852286563752424540554272346505676823298420230675785103682164233638933474503699682840838 (-29582142220734342050151/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314043572650435691554704604013257612245017122107307457210698988553660120371603738610558629567220122201808603694347103275630296567044251032904947084129173168495767665809003696884506221005223837623630232861243596697875041160665441463854308312764681 (-29581801478504544415591/7750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314191597361459165398439621426877491696526786360975185669218048640676120050772436559570995926485701897610312909600618345113009257980040063048500676155596646925711140500320818028227572841590800522231354592614911253594168179487371349364510879666438 (-11833249072266799671077/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314206756675521615021319877552019591347114405826472903632030091056380906755209406218940423125032818749211882438016769001928925381839946457641925088740553232170643097602169287952524373143338824466768696022929006122661971729877318655235503696662793 (-59166515832991760668617/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313338508264952956221386451619569740755063579226404794852297786899053409008508283332772546771858851926359346539033612550829659852736679431956923416507926794800809426560824237407372754900018073335664116792277843475641682547374277977291286782824577 (-1183020304519561819929/310000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312664049023839396346173479480997120486793614852052531314198247737702937192553016719738238768631997209902898397122758008835349992164606842724728200435927409602332418091223188477203191501260113008185749530494338859776138031745556888560479525949699 (-1848092954401887011757/484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314016067090900098143946080338425747269312244774322034739110630469095488269768628715282920396545196786709352328407442069086306333191031822784118760405176767093760997418393081192465557343239902908577589037566697796841954907834342505192286491005197 (-59163111262724064823433/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313312747849819303884709512618317330586888117124610033785225786404518989025154242619611860561911866812245033255828361678668163790369602642054763037463054069804735520196412951322091802903586996310337803939687934574850386510447398926110821681946754 (-11830111020935748596923/3100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3313646982073267630986282402530041619501405199197882187828120266078863774530196733034848104472328890002218583553330285962892669509743061009200630472119398664945442066564298265825967606928064516230822461235848630255017704417232574025480992042012931 (-29578261295686890611001/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313489919077055448681659619527075129148089338527596174624404061114713393157006115090215353744259813699870319237463165618579195276937379890537742429490548184491118201081281124460713416060115636436006853199205553868025484875179925140825790614372480 (-59153719752471048743309/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313784197307768966321781418514145440436418273658080503163646521420780186543022496710001413042392594081176796874777911382434074186329975673151286434577209885412283177123023715116781720470037286582920531701302709591664837034826000924864436872171779 (-5915897257263863314271/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312544988500508764306496462165509975323661866759847813546213862054106329562407772524150306998750057953386279030196596518935414876669530785764184252820712984444162346016604910124317484161262041881110671182112037225145799646335153315243380493451392 (-59136848451156224522753/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314031070123373829171552948760028340507654888961944346084604271507897637411704770131969761134256404792047043435567163515323602686615029631873751001026709850730869077904728729797818647407610254754901208408874912520856095172899422449659098643845394 (-7395422447847789110451/1937500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3314221342957093842646472551677208336540286760629087718412165942372298638665870657981390006195119783656478519192762437443084827150735865347236656884364310584307999233359622106916434360056651985799277494143191498746292297297595390913250289233449236 (-2958338825725469614331/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312900685395413010427183444258516595105624724667357462687960074800550291396896658293860670263028603665344200135349805939895015029214958452062704767934834438762898333608397567150743389288392434596961413326017448387257181531595104734963869493584148 (-11828639863139610082461/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310495954549761477822824067539803217551877526819407858436901216552752330685727694936235649171007558556201703738964395035195171846436385883554792526169654313630567897954408208793482485939445395317940371791234749756995722549095447136793218436857986 (-59100269844864756891049/15500000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤130) (j : Fin n) :
    Fin 130 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough130 : ∀ j : Fin 2,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h130 : j.val<130
  · let offset : Fin 2 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough130 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 130 22 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3313185899294006825759377300329871063784317756843007761534009287686134201297328902719694742863205688412031604203397853090798650869144123223504574424017806224777639861426256233698353996349128067890014428849850879121763763478247581249304711705530498 (-11829658219550039564509/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307734797495127289902491652611485192491162802685735501887489618434529342255407206425227306471344924209677103688771804331179779160188282371123317929495377047027060883641447086255133796717327790125011248361590268852563791669281507155949944268021890 (-29525488364255958216883/7750000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 130 22 4 :=
  .leaf (decodeClippedLeaf 16 3313914952903289070945096419304777511674498178202976500675836210719042778014304917563550719283415204890384144792680173357819383466377572363905104467948134566005571782098723833839840402889320429904282308795385574535619377579427549719785702938923267 (-59161306487548112578221/15500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 130 22 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314081705357974074315196097487447864068094177579622900230232944957141166244096312616726700038281986735900383928700008786869360252383357506263415287166132613757852286563752424540554272346505676823298420230675785103682164233638933474503699682840838 (-29582142220734342050151/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314043572650435691554704604013257612245017122107307457210698988553660120371603738610558629567220122201808603694347103275630296567044251032904947084129173168495767665809003696884506221005223837623630232861243596697875041160665441463854308312764681 (-29581801478504544415591/7750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314191597361459165398439621426877491696526786360975185669218048640676120050772436559570995926485701897610312909600618345113009257980040063048500676155596646925711140500320818028227572841590800522231354592614911253594168179487371349364510879666438 (-11833249072266799671077/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314206756675521615021319877552019591347114405826472903632030091056380906755209406218940423125032818749211882438016769001928925381839946457641925088740553232170643097602169287952524373143338824466768696022929006122661971729877318655235503696662793 (-59166515832991760668617/15500000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 130 22 4 :=
  .leaf (decodeClippedLeaf 16 3313338508264952956221386451619569740755063579226404794852297786899053409008508283332772546771858851926359346539033612550829659852736679431956923416507926794800809426560824237407372754900018073335664116792277843475641682547374277977291286782824577 (-1183020304519561819929/310000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 130 22 4 :=
  .split 0 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 130 22 4 :=
  .split 2 false packedTree1_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 130 22 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3312664049023839396346173479480997120486793614852052531314198247737702937192553016719738238768631997209902898397122758008835349992164606842724728200435927409602332418091223188477203191501260113008185749530494338859776138031745556888560479525949699 (-1848092954401887011757/484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314016067090900098143946080338425747269312244774322034739110630469095488269768628715282920396545196786709352328407442069086306333191031822784118760405176767093760997418393081192465557343239902908577589037566697796841954907834342505192286491005197 (-59163111262724064823433/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313312747849819303884709512618317330586888117124610033785225786404518989025154242619611860561911866812245033255828361678668163790369602642054763037463054069804735520196412951322091802903586996310337803939687934574850386510447398926110821681946754 (-11830111020935748596923/3100000000000000000000:ℚ) true)))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 130 22 4 :=
  .split 1 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 130 22 4 :=
  .leaf (decodeClippedLeaf 16 3313646982073267630986282402530041619501405199197882187828120266078863774530196733034848104472328890002218583553330285962892669509743061009200630472119398664945442066564298265825967606928064516230822461235848630255017704417232574025480992042012931 (-29578261295686890611001/7750000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 130 22 4 :=
  .split 2 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 130 22 4 :=
  .leaf (decodeClippedLeaf 16 3313489919077055448681659619527075129148089338527596174624404061114713393157006115090215353744259813699870319237463165618579195276937379890537742429490548184491118201081281124460713416060115636436006853199205553868025484875179925140825790614372480 (-59153719752471048743309/15500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 130 22 4 :=
  .split 0 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 130 22 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3313784197307768966321781418514145440436418273658080503163646521420780186543022496710001413042392594081176796874777911382434074186329975673151286434577209885412283177123023715116781720470037286582920531701302709591664837034826000924864436872171779 (-5915897257263863314271/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312544988500508764306496462165509975323661866759847813546213862054106329562407772524150306998750057953386279030196596518935414876669530785764184252820712984444162346016604910124317484161262041881110671182112037225145799646335153315243380493451392 (-59136848451156224522753/15500000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 130 22 4 :=
  .split 1 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 130 22 4 :=
  .leaf (decodeClippedLeaf 16 3314031070123373829171552948760028340507654888961944346084604271507897637411704770131969761134256404792047043435567163515323602686615029631873751001026709850730869077904728729797818647407610254754901208408874912520856095172899422449659098643845394 (-7395422447847789110451/1937500000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 130 22 4 :=
  .split 0 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 130 22 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3314221342957093842646472551677208336540286760629087718412165942372298638665870657981390006195119783656478519192762437443084827150735865347236656884364310584307999233359622106916434360056651985799277494143191498746292297297595390913250289233449236 (-2958338825725469614331/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312900685395413010427183444258516595105624724667357462687960074800550291396896658293860670263028603665344200135349805939895015029214958452062704767934834438762898333608397567150743389288392434596961413326017448387257181531595104734963869493584148 (-11828639863139610082461/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310495954549761477822824067539803217551877526819407858436901216552752330685727694936235649171007558556201703738964395035195171846436385883554792526169654313630567897954408208793482485939445395317940371791234749756995722549095447136793218436857986 (-59100269844864756891049/15500000000000000000000:ℚ) true))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 130 22 4 :=
  .split 2 false packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 130 22 4 :=
  .split 1 false packedTree0_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree17OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree18_packet1 from rfl]
  exact packedTree18OK_packet1

private theorem numeric310Positive1BoxG5S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Positive1BoxG5S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1BoxG5S1Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[337243916299379322208822793662968198476423423273099568565052830124118015586743811932457839809185885519605415094519263568225429687807961601948884803232466480422299006811817356593909195129256357290971408686744040076440254944379341298080971442732778644928350862943164897093917501652846419515605471285153379019196845347118225738235007158893238428370653467462866149922050438859340677576292517649680060832028702293397620,
  372784319779052992463859214872957639641234207968061207374111099121827933059570089526640426655510923720083185810234141833664332239586832740455360644117870825262199494905800785757604050055650277776148854139176007651735266349150194093428844185334352575993359680697716764181535140459129278338183317416725580405922527234451069428398073239241546548376794161803338251124460251066266543254238194579795506696029510673848223,
  376418740138846197326341142757888130703836450473439410170658361312163529117987831804709828059394373913643659658979147828529100146712739893233781971000326735528122782864511785698565861782724119218734446786879082440474880015469814606970628307675284744862437392640757187201886959236378692698597795995839338745683138455483205563236066325706228459607621411951455522702597977623592039926555192923757795254733225917190252,
  889794808778835799216102467275305432026733604951628346332585343526501754201738515856856334073680197086565705001164617667259833012122188770729146521759998370969309475995256244712341258503324756763012847115344450281905027862695482944731636800788857503003849177311453747074823790931410493121209453757818225823244260146180110955537658292847464179627998321331201553481412942041256101785642741502749193810633235950432107,
  377210068569258207676346845105651010042802008120865694028433469556156562500638864410240458560625173722269265949558044306160529448425948888329137517786111430449111234542285853197732151326037578267630411604066507518910080906346672732877587954083245348083854703704574301109063030138505085340445531664054845218923517031457553128605312587519271352591512767275584715595415507291046408554769770390322757977076501783645077,
  943953893487583460674920662168208657336062478897794842803745129891866818957200218022114017268364129319196489746720598556478476803036325125000005311289161728768508330729057068433758291866051773016248647637456534006077980048717651684445806806263843782826645452002836087806499382579276160727123857112280926059215438421330826000106610693148499746767856049188198297146531841840167516292590369408268967949888454641124449,
  942443014193439412292745702310214952223879630965421890385708727877593347592846840424239020218675984606411068620930411651513722545930811305449277393940231563884942771275490266644091443823697678310618755595076251412617978218467365315009637472301132035297658026774958566094910230199154291432018497208161696116193213474401570747070278864426952130758046410372921405416812123520340635126912898180130037141135239077081460,
  1005059650713914577910944141015795012348843822729625469155828383342027374350359359765090086615552431406002052033149953259453222539520540702985255390082991382843717215424213012835800819180913947528727669676489327752521150756490542627294951834688887329253135370158708943819219058282996737679290669243940703880286123509617751800785412572440283442458841426193953026194982194071293432669362565976477728448616712362756784,
  932572949024757301672637817599506101587944062886220683536990622734223772345384141745205455861156847825128731704163112715585044979246593169821005915065465304355116611749527079961833040837243924771010120867702995807481311231685798269243221201739944529818084339140172301346811974906609771464302795102693921132423637145535746315391067732832476235476088996095583640267329157795687298311602781909820989947860659374872921,
  912535114763394212496666382285514059870307896911823564720089444391528673095521600571739972472253916753104414970715459493747613870828042144686346548313130229903165527306655715436544776170520123542746204875726926260095026504034780645345628741040314540655715067154869458704394114677972865342582189460659060486710462451437865319633634118666024685027693997670321003451752223303681991321382142641580096709854356216687599,
  882970524390556894778532047433524245785608577750473105171391440462611790424493715889805899262570416410917367071748510435696315450949926766589323242762994422088228511626219898733554050172525261788813030623256380497020512318364312632774916314384136945099663171920786645009396188529342207972540130850731120544295787801862889703893959221453192627954988991270027206557562528813512018399179520238588530230963411767067845,
  383202733853770586694323986321622148815996739289670918366416440864895522587924577119428724812275717000834098323248773186989899598636227715885097146965888826094836543767871461261551495932394047306274769962366461965188180369435121334165751429870810891618128080980063769172357079350653375375452304945449144271460533815772657858592773675730427642823230992260052262436833453100434166065782868649727575642339788236975912,
  117209825406941143318873626091689973050575354174100626670869171927433740854120828370079554889843025184951972247482146091299390371222416944249345715952232186]

private def model_packet2 : ClippedChartReplay 64 198 28 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2495980740561/2500000000000:ℚ),(2310315903/156250000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9971566129181/10000000000000:ℚ),(7092522609/312500000000:ℚ),(1319724187/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(997484749891/1000000000000:ℚ),(1463729513/78125000000:ℚ),(2700474113/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124720501633/125000000000:ℚ),(2925764263/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2012493561/312500000000:ℚ),(-3002415451/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4970579787757/5000000000000:ℚ),(11931621047/312500000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 198 28 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356571569623921818237697391970961788511277508364138754712916383063554372266312937655320685801014443345924167090074829386549212787342200308868823128887191483595398645964738603007303924131352334755997924787366321233989407637015640593556006792126594 (-104864952118597437085237/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351514141145896589481217270616404452681101239745176803603209735719169437614888124731463647040019475091046737435018166006556432815901543202777945569591006837365479026808245000359468391705317155691257310099995855657345189449432919697536940750868610 (-654418422022693731387/169531250000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357581252871875185988997727339727718236157295402964430919807397729083101492913155064142290375513926140378011714047945648652540131707820152044380735623760498878173621264515605484552420407566820671339740746335269056227217004803079077271225919422723 (-20979299626217092327131/5425000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357868003539420390653742560362628480084333834210939067043851565503901942645857953577218241817497168139285979506566444929471789154199267358530546032917205530496797499600232895592313790120426814798828824753723282278529334602400785903925068346769670 (-26226363249324189713647/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357828438250657071794746089811764831145817876901845655301788878333932915113405204923580417962011285837064228673379110611897118038145539000175065453610793535491969198607405287072542445623403635926658738174938479447357654758618474954286397185892480 (-26226054675243663257861/6781250000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357102015381443906806328084637150955670307793535960846268754861568500603767916001950770302285703118252618093253316704006616470706379075824528726532692362651626628139526464094846281873285697032996547520536809860643489890494109277726726246585680134 (-104881525765555102690611/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357699037095568613149777721010064304164822936674201984559682154429806704127636133737635867636390307363280195901061288531525499361367235457672170710241922508568868883055282266860571190799118258097989978029929923825718665557211488596266028419817601 (-10490017518725068062973/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357880193503305550693649577216175374256733650633884759113055457530233339279748060291353957520460382448570508414709864137864005657543795241015708922091542157001679053965492041132642423829918392153251947238439888197116203029355452699677280986022150 (-104905833619471797630013/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357854172618859004407258383559804325407639718115806526224383495823158047154961185275998093807604686759674941475243145118150012832447841319043517650317015216887783297039081599209809375627171139084394217293323508923379773076109363654448507761725569 (-104905023117016631238249/27125000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357172420236959810792643290305435473127181219021193857276128762297504177540345571728410562588845257528371015892761103835201772694639288052858514909400025975627059031802417465860297011347930533345138646201465185491878335080120189470736588162285833 (-26220931195552188281029/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357782491463705115053912785405919454200376553927921272032980060332907472807302688821726152243193715103660100020024185154329051656757631906738163472269188498008073813862066627355368460530220262620807044765183413348955377531627086367475577819316489 (-13112847820549394966407/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900015218084706096196366905154266927348454761089699513265042221932194730851898423961047735161531443680691534092626183612470703997410016982538245800918691023509287791144183684041328910491279765844883797641001642844946608247179354773398086828297 (-104906453305305380707113/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357876338557461750408651878376513293973876743855694485589042069573449216589116858778328787753438031454986476151905115013972466302501299277508186117366762113589492308917798791695237696262977215128886245958848961093670172419962851135773233056661769 (-52452857034378966698331/13562500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3357635300254485610689987183886084451263957511960629462673308422746301012303121873395727928297797441090268089462402710438202034412399559732308504575130921176783592306008108584219894109844111019762217680502297074833052444907602816228148964053987458 (-13112273033467097477647/3390625000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357465604496554994511879846251744551036869600639011905262536736073813499797455715866858411487413552199992509636120257500329264738472674639346431434265784934276989912953629061308538133864260822670919309487428062965084879919182381926145875031441667 (-20978576363124470973539/5425000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357605893268959402124618548954622727044752802529503804600752980417194954934642287589093890114963556521426263965250748874154480595853308452050853532605384342818660400837118700288676618175801549852325251356295616101495840613693371096552163605037330 (-2622431620837116907419/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357734486969174517541301643816652197760911472667148891958787265837545142766505060762526812432032230010074978515696982374224205070110620638472650626906671952897250032467006920234027637796425116633220606613153234401113908817328719850885380615520530 (-104901282729456038454687/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357410879893729191560088409173800278463906741463835980388492959202747713040203470732556267865493471241890270047650052803368837676246557220191227421976858970540912684783315569981754481761866653904485251668363203146505435627234850072021472152461442 (-52445586914820466365209/13562500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357840628214541686468601932471052052252350053997123086072534343254822183394025973997320694325414399257303470071244364769121120271623849931222410211485715543397580222034775807181664663072175005319361575713062143073088645795822058975367594751901955 (-10490459796133483011471/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357771473611732055992557135826364764478285484569006971800011065370500236616415261872690679015685798509181035545690206320986436259295245656524746958310146555936339330587099960854031167954565242253395568343612651673480172089940337145473334606028928 (-104902443682883940297549/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357773218756134271475976451017887802851768001084260095831776299692367318653598775866820889612434988232483676751165535704200230922361703940226995996782733287819557964118920297038245917863333735497351467917590102504146015405484755143746112016695555 (-104902493006808397399767/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356671615887346751975030863209865216169240140000576082634291204702798839538645008167959064488629620257519551040026373935915665073316816121994165481268984788457216206599305253337137826727706397125740685669665639487852896007068535450614223978471552 (-104868075235627628559021/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357349617511127089168374271959887507789021255235513593932732432340561082708572629765807098155748014129177628551223604126230812151375595925360004624173200837564910901540499006938358310628268938154225138239506028106497615048034198244334829845266562 (-26222314758631254464261/6781250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357474616734812410527287215983687146515228593635351269751360722764728317023038234322112104787806730229724812625655568727969324006144206461035732086242179221362760246404355929135244033733137864178765208524323077641481834658658046770502422552199427 (-104893165044706754390579/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354794543777559035200580408810723663634538923841889949949535326337490826676263556779035534665917604303605422673178489120990903352282738792633700219025419144430566306085557959237610743407994830226879218780182845416956099172219740883571249725157504 (-104809435737894775119241/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357061851013257780357533187690914915876669963873036653914613982838314182313758055043748169899522751124425114295224031755824588866247248824062467825081088331452265861525999452324268782232157723310283869162824939580631213650268730078848423525957915 (-10488026700127532908047/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351729992066229035415702444898326862873771876505781312755494936834715284604412308707760201949246281504441562791394354820500945412889140242664180687922680944040591139175721258880601106369549878356542173532872095395488821175569061957655677459366018 (-4188547747304414603141/1085000000000000000000:ℚ) true))))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤198) (j : Fin n) :
    Fin 198 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough198 : ∀ j : Fin 6,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet2 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h198 : j.val<198
  · let offset : Fin 6 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough198 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3356571569623921818237697391970961788511277508364138754712916383063554372266312937655320685801014443345924167090074829386549212787342200308868823128887191483595398645964738603007303924131352334755997924787366321233989407637015640593556006792126594 (-104864952118597437085237/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351514141145896589481217270616404452681101239745176803603209735719169437614888124731463647040019475091046737435018166006556432815901543202777945569591006837365479026808245000359468391705317155691257310099995855657345189449432919697536940750868610 (-654418422022693731387/169531250000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 198 28 4 :=
  .leaf (decodeClippedLeaf 16 3357581252871875185988997727339727718236157295402964430919807397729083101492913155064142290375513926140378011714047945648652540131707820152044380735623760498878173621264515605484552420407566820671339740746335269056227217004803079077271225919422723 (-20979299626217092327131/5425000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 198 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357868003539420390653742560362628480084333834210939067043851565503901942645857953577218241817497168139285979506566444929471789154199267358530546032917205530496797499600232895592313790120426814798828824753723282278529334602400785903925068346769670 (-26226363249324189713647/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357828438250657071794746089811764831145817876901845655301788878333932915113405204923580417962011285837064228673379110611897118038145539000175065453610793535491969198607405287072542445623403635926658738174938479447357654758618474954286397185892480 (-26226054675243663257861/6781250000000000000000:ℚ) true))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357102015381443906806328084637150955670307793535960846268754861568500603767916001950770302285703118252618093253316704006616470706379075824528726532692362651626628139526464094846281873285697032996547520536809860643489890494109277726726246585680134 (-104881525765555102690611/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357699037095568613149777721010064304164822936674201984559682154429806704127636133737635867636390307363280195901061288531525499361367235457672170710241922508568868883055282266860571190799118258097989978029929923825718665557211488596266028419817601 (-10490017518725068062973/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357880193503305550693649577216175374256733650633884759113055457530233339279748060291353957520460382448570508414709864137864005657543795241015708922091542157001679053965492041132642423829918392153251947238439888197116203029355452699677280986022150 (-104905833619471797630013/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357854172618859004407258383559804325407639718115806526224383495823158047154961185275998093807604686759674941475243145118150012832447841319043517650317015216887783297039081599209809375627171139084394217293323508923379773076109363654448507761725569 (-104905023117016631238249/27125000000000000000000:ℚ) true)))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357172420236959810792643290305435473127181219021193857276128762297504177540345571728410562588845257528371015892761103835201772694639288052858514909400025975627059031802417465860297011347930533345138646201465185491878335080120189470736588162285833 (-26220931195552188281029/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357782491463705115053912785405919454200376553927921272032980060332907472807302688821726152243193715103660100020024185154329051656757631906738163472269188498008073813862066627355368460530220262620807044765183413348955377531627086367475577819316489 (-13112847820549394966407/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900015218084706096196366905154266927348454761089699513265042221932194730851898423961047735161531443680691534092626183612470703997410016982538245800918691023509287791144183684041328910491279765844883797641001642844946608247179354773398086828297 (-104906453305305380707113/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357876338557461750408651878376513293973876743855694485589042069573449216589116858778328787753438031454986476151905115013972466302501299277508186117366762113589492308917798791695237696262977215128886245958848961093670172419962851135773233056661769 (-52452857034378966698331/13562500000000000000000:ℚ) true)))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 198 28 4 :=
  .split 0 false packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 198 28 4 :=
  .split 1 true packedTree2_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 198 28 4 :=
  .leaf (decodeClippedLeaf 16 3357635300254485610689987183886084451263957511960629462673308422746301012303121873395727928297797441090268089462402710438202034412399559732308504575130921176783592306008108584219894109844111019762217680502297074833052444907602816228148964053987458 (-13112273033467097477647/3390625000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 198 28 4 :=
  .split 0 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 false packedTree1_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357465604496554994511879846251744551036869600639011905262536736073813499797455715866858411487413552199992509636120257500329264738472674639346431434265784934276989912953629061308538133864260822670919309487428062965084879919182381926145875031441667 (-20978576363124470973539/5425000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357605893268959402124618548954622727044752802529503804600752980417194954934642287589093890114963556521426263965250748874154480595853308452050853532605384342818660400837118700288676618175801549852325251356295616101495840613693371096552163605037330 (-2622431620837116907419/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357734486969174517541301643816652197760911472667148891958787265837545142766505060762526812432032230010074978515696982374224205070110620638472650626906671952897250032467006920234027637796425116633220606613153234401113908817328719850885380615520530 (-104901282729456038454687/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357410879893729191560088409173800278463906741463835980388492959202747713040203470732556267865493471241890270047650052803368837676246557220191227421976858970540912684783315569981754481761866653904485251668363203146505435627234850072021472152461442 (-52445586914820466365209/13562500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 198 28 4 :=
  .split 1 false packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 198 28 4 :=
  .leaf (decodeClippedLeaf 16 3357840628214541686468601932471052052252350053997123086072534343254822183394025973997320694325414399257303470071244364769121120271623849931222410211485715543397580222034775807181664663072175005319361575713062143073088645795822058975367594751901955 (-10490459796133483011471/2712500000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 198 28 4 :=
  .split 2 false packedTree11_packet2 packedTree12_packet2

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree12OK_packet2⟩

private def packedTree14_packet2 : ClippedChartTree 198 28 4 :=
  .leaf (decodeClippedLeaf 16 3357771473611732055992557135826364764478285484569006971800011065370500236616415261872690679015685798509181035545690206320986436259295245656524746958310146555936339330587099960854031167954565242253395568343612651673480172089940337145473334606028928 (-104902443682883940297549/27125000000000000000000:ℚ) true)

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 198 28 4 :=
  .split 0 false packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 198 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357773218756134271475976451017887802851768001084260095831776299692367318653598775866820889612434988232483676751165535704200230922361703940226995996782733287819557964118920297038245917863333735497351467917590102504146015405484755143746112016695555 (-104902493006808397399767/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356671615887346751975030863209865216169240140000576082634291204702798839538645008167959064488629620257519551040026373935915665073316816121994165481268984788457216206599305253337137826727706397125740685669665639487852896007068535450614223978471552 (-104868075235627628559021/27125000000000000000000:ℚ) true))

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 198 28 4 :=
  .split 1 true packedTree15_packet2 packedTree16_packet2

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet2 : ClippedChartTree 198 28 4 :=
  .leaf (decodeClippedLeaf 16 3357349617511127089168374271959887507789021255235513593932732432340561082708572629765807098155748014129177628551223604126230812151375595925360004624173200837564910901540499006938358310628268938154225138239506028106497615048034198244334829845266562 (-26222314758631254464261/6781250000000000000000:ℚ) true)

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 198 28 4 :=
  .split 0 true packedTree17_packet2 packedTree18_packet2

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet2,packedTree18OK_packet2⟩

private def packedTree20_packet1 : ClippedChartTree 198 28 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357474616734812410527287215983687146515228593635351269751360722764728317023038234322112104787806730229724812625655568727969324006144206461035732086242179221362760246404355929135244033733137864178765208524323077641481834658658046770502422552199427 (-104893165044706754390579/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354794543777559035200580408810723663634538923841889949949535326337490826676263556779035534665917604303605422673178489120990903352282738792633700219025419144430566306085557959237610743407994830226879218780182845416956099172219740883571249725157504 (-104809435737894775119241/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357061851013257780357533187690914915876669963873036653914613982838314182313758055043748169899522751124425114295224031755824588866247248824062467825081088331452265861525999452324268782232157723310283869162824939580631213650268730078848423525957915 (-10488026700127532908047/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351729992066229035415702444898326862873771876505781312755494936834715284604412308707760201949246281504441562791394354820500945412889140242664180687922680944040591139175721258880601106369549878356542173532872095395488821175569061957655677459366018 (-4188547747304414603141/1085000000000000000000:ℚ) true))

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 198 28 4 :=
  .split 2 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 198 28 4 :=
  .split 1 false packedTree0_packet2 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree21OK_packet1⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree22_packet1 from rfl]
  exact packedTree22OK_packet1

private theorem numeric310Positive1BoxG5S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Positive1BoxG5S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1BoxG5S2Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def model_packet3 : ClippedChartReplay 64 23 4 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) 14855374610008276703244864651433271191881016993423570709328379682539124352081035500405496582446706300321032109311428426846691162785895331879527317439738738397213826055288451266646558973193175098635020622661414021828376907181857878478975512455402468613283129829086899782851236882296920936714636547848473993531648836363064097440455242830299256327524226512685124598732598598486829262142477630347092917146250086974334686652372252643174022610039052861165331189579941408280522437131565846662559677612680473940522730153153117377451517460051448018195637821634402166891864605413135162768329059935827542101 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 23 4 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3399649860116639881166451584639523062645965119084725956577538761687578431203488428866239083308400014529919562423989522491510523590106715493011065525473205950749291969140718678912418961376942748692731315235695223663871368851551256943757724227858562 (-770786867534162426532899/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400489769465868969866103838637657376997042384538749390122119546272787600422726390445345786489540446385954139069739969738018417782691771234876678197344700028866335610521827139132312532704273103716046988152548746877952007206782844740065686477951232 (-308390916952330151721331/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398819093240324496926326371978887954794702203677817116928305895851871528459001045415657491273529280405943527172972183741053079623656889164168233749610830759997301150184114690501659670917307764852862976136336782092380279290470671615801842035413248 (-192649629659907100959153/49212500000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (127/40:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive1BoxG5S3 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Positive1BoxG5S3 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1BoxG5S3 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def model_packet4 : ClippedChartReplay 128 24 5 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 504353616051838977288718051811668142461190508199911137513845504143347903727417366122807838463426595933449612812446806359889190499729781763887869408223644220289530100068749868470820240353440461469137934857276534324503516401607818034609770381520743689825617304824821470866367878454659567003331134415239245339728741692246139665554043888039268341398970640561191278921999236695384655697110048120815470843187004222708479137580282114211965463965350486189403166223139484269141876294029184238205283236877149662839625446840951136140722969323617526663524269246781393555656585812146975319616935603462692856696395703064904555461051048 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 24 5 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3421263473539809947525656264511108993961147023637273458040738054582822002109245742556665095001187265912937763113061572258143462855987337400111533955974425432179010598304528067734139035386762316028730868670833250915697612896303047169670995750125698 (-8111886704925203040141/2058593750000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3422021465289853647336198288509143218823743381482306375547687017878335392155116618595212084029333585681886222084279833674520571686861555704265548648859901447863867702681957748367415048435118338896990662801506104334806801017628523258404569042653440 (-1038551521521471088324629/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420613810977368964639834064148529336361007367534896424807585830481450956362964821102999893304203485766884140309638217080842728325446858125915439848723216021590181302585179559681667088956537995793547315829205216856983955582403951644242555211354368 (-1038124314022441567498441/263500000000000000000000:ℚ) true)))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (51/16:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive1BoxG5S4 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (51/16:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Positive1BoxG5S4 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1BoxG5S4 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem positive310Goal1Off02Max (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X (positive310Order true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases hHere : p≤(25/8 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Positive1BoxG5S0Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order true) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(25/8 : ℝ) := hHere
  have hAbove : (25/8 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive1BoxG5S1Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order true) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(63/20 : ℝ) := hHere
  have hAbove : (63/20 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive1BoxG5S2Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order true) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(127/40 : ℝ) := hHere
  have hAbove : (127/40 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(51/16 : ℝ)
  · have below : (127/40 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive1BoxG5S3 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order true) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(51/16 : ℝ) := hHere
  have hAbove : (51/16 : ℝ)<p := lt_of_not_ge hBeyond
  have hHere : p≤(16/5 : ℝ) := hb
  have below : (51/16 : ℝ)≤p := le_of_lt hAbove
  apply physical310Positive1BoxG5S4 p K below hHere X ?_ failure cut ?_ hEscape
  · change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X (positive310Order true) (fun _ _ => true)
    apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
  · convert tails using 1 <;> norm_num


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,2,0],![2,0,1]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 0 2+(2419/2500 : ℝ)*averageOffDiagonal X :=
  HlawkaSchatten.MiddlePrimal.positive310Goal1Off02Max p K ha hb X chart failure cut tails

#print axioms solution
