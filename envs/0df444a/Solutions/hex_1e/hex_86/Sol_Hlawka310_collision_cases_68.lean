-- Prove2me | solution 1 for Hlawka310.collision_cases_68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:48:59.344432+00:00
-- url     : https://prove2.me/submissions/cdf5e99c-a415-4f6b-9576-77970f72656e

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[614802526210752605582047106609711469162258991937720690283757367583342289111780933265181368933295321227027752521206889582463100128695462143870109498747234008426979098673032351125231307636878746019097675189569529315296697643200722939300842553448376858076518602518777573585633403497039341992426261151353835952757049393295571399304253805261466863815540364830953205145366548671610179312753511413207239548778868748234256,
  571537284351286299645822127800667225057944666870978475841388517157321915981604171754639614622376331171489693554644546069057537582647649207323682636595344164785690590146992464976627756385715874755655579295874973134337120663144288999465703477179013350109454374231043176221481855473301847788604964427479089048124186539982737014621484643121888194812199603611924296739273135206022880898729641447725158995894354692802579,
  938694208304823639993568060156719810115202039373464206725832653093069871744124245423155411138104946267839064902908662374303863222587729247845794313529024245543756036562275484242980344697543322808090446305776755326200251226648220387945251029779577256327251820834566368613035588264019524238367372140010679633076118772232450453181936482342946412413742824005312063907998093800359886220957830948362397750444661868224822,
  523905410648398681470092893028885091571339099261907187973135551823396675594162350694251843605770073025446401728738281792024223682351936802760620542066897033768372768810644268218515896666442080985755276328664226454813320173320703544457371848080741214485408197539794603865280544577012819599583970879439513573588400066871460647940867793984281667407414376388373310353094408182489966454802225824302305992837489571612718,
  535418771829058205668754822040562808856891375028981433305785804799539478056497601754538221378425445043571968002593586890470963368288568680324086188285639232006178767590351949448704797471202470172609513065396157129808723300023909852048697811698888230857954637143453712102737014585409143188185081490421725869179978287548284542176990582645436053584170088776710720938437772289335623653979270842309228637189950651435753,
  651777006808855732853919542257428738642671967869053390711607980267584761009215989334609596456966931250495088725065405821177312696182852777048589490578959097473574064635727077838084053957958085088537487537106303612764442808453695866562337506506155971960095655894062637000134325494792563618953694566545553228932495163229734022611263073174817563308760192977778638815759636054100757879905625666433227811394434226830445,
  1181541540608837751378541309130160545128768840930007809313079747206781589711278005710340980738398911059404758769542745047927755466088109565235049488048105098162232923707780668680389995595454134860234052837746528495764006251418907513778207531898717054922187592528682114372583143588175578371501045175906844755678205559165086403843890436217386468003118076678372752276044992914107487302721080361297849969555277032052817,
  855766847355195667797905431351723164990612897767402161553551956849778154329918337507452125660666969622803223084838070866934211538127823191579871546808730188422104232503196619133646487321274187178817803075572771181877221802239037741421292604045669851393771236743656877059712299672635768323965753720734978272704987124608226060079771094184452837856129667660185246838112745923972041538104500011020505703902670093525724,
  488266136156729963139663742622745853596079169701433977207027572352129817371117387192253227945489722128586783171497593987135978122186398093103979686350909301650938517430502720791936733644898265420260377178260298359903059064903592226135010821355351847012799399381705335345694734532941890354645487515002484863892601636244266510285911778299557091484298998357537863613641681942894266948023984273146928708844792052098480,
  699724497614998937206683407436700001352338019901743207622134371940662933834347809608112235188913378832628776162075354805030752421127205205109808259450308668379620283162157607412733208776295894943051422851218706578107275399312227875991413299925332472372590484276041845744967985930211258675158765284375176212914722152917102001212035693386223843672021875951970251827160278066269269390072362031916781571194643936428906,
  622392273390379893524793702281510527660913842002161280093355712853917831722220370404123196273039512817496820178128223723498990629383798273342283010297804195652180205027018649833218755890425808749471713141273672263164460662210881467634660963260776295262800836120261958787189576306769998629831235578632971228071251451702860644222235316049154855096819528105562816510679401234756226536433484794058487943154445259706277,
  710198101234970808343326300749760893260260806390973670275920038896511679182778875517225521001253422435885658980029490381179530023376786913144307233328548147143483991446155583299044697703206347905445812153864582805542333590856913867872792472943491495795322653405279072083693461250889615908110289442091691341530237283501285846164376435171247952885076539042925019137775467545099052344249106702611572856985487998155462,
  614943505290742297786293485868709478410753671424236716087043941090131815136650747250625410211185096193451547324422278938784438294914091699966970514281512919441707733194860285174294341263866110043860504051065773112825031415173186181727469056952969577441783998265633252310570914236905620987500266574710597974491051513998264370336741061935128294177060998449237079125375122368822058174768133321078430784403118684318310,
  824915598917955956105054987636810054543746620466063783542978526390400217898879441520911053318490062692439675545559086243850306073024630471544585077968037172758013515540485519554688520134284287669784250749204149895173540755793193186832658647857355680562768754296170322554017115955731632733220501071042633309137616620119486715456727914799288064761920628029383799362587664576354715533769860831746901681851961396104214,
  612996984324513455007759101128505870570381785715027690422101130689611663172550727311663139488294100180329474838170917343904376409961623153557740424238154607511677350965773001124701537106463197150538257173799805281494718840390166274886290284670722870146356911720259486371883841575908392980596035579969961351697160617157295681450514924288268504605969912611514674376120352226173096424113306085910376187408271316565602,
  616279411055102247715331690774547454845585178387336694433133620576321696161906459080746823670322404963818317961503301405583135161134328998120375785267078712008067854686395147857971225297102030967846528412140430998194378564358739253914889049303269125749972975656083333636819346833966163201694271864976883961646328092977907694722810769071483074094441687418848238292348177824718432554631648987584543610550344695712281,
  551415044893354394610496471537398719350761363753079989311876418430012839269768676702401461949176993464145119596817274731992698958683819000580884269028950741552627871546336549709902888779413747165644854295938545671504172329263352338130345189773761663986556242392966634244702929001640689512947309455914030385805086831444150666458315123564504722755704914598650634005556169623078974782178585973855518167143102338619719,
  615669660610561513162502760700072003999734353594606376233008697173330982729197125944727087052831388585891038664032553092582785204329203549980994689086747869893599944894801801347141743923004237874937438466654676479938339212240694937842429595582377320725916095796669936129155990739554810390096890828645458197812427740311259434719868755176385347141991117354841197222468831916966891678078887565886475473037210312967554,
  616794991325374375186435213599481281972598759007815867563853085197169041874361094210276619787324662334555652664454408428984190307923483963250098340416809489721400577842897139701196919526964762083742463346385]

private def model : ClippedChartReplay 64 296 30 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 296 30 4 :=
  .split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 388090734863798315007375665110269866379623330862899360112063408723298381273106675741114604657044529654114241710375184887157234112147094241095902957238126312469526273343004087527336706052361028267693749912339306713250440139180420300741276600836352 (-117648502484927205843/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1074136692931428382655341763711002143089019825376240382445903242730891716864288786690992727794741617913610735408816679623419186652813236964130038917514290697591013527820988524820018058204665696911271779104340137406978557027654323303463365678117120 (-940891848696497640633/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1670215456046818843848666247505087746407078129005997685118425490276581604778922150758655181760612865935207041281521106527969750321710815238682813666088850222617966349399812074633912527903029266615399175018569118046543563160177467204766972919734403 (-115107908806256505819/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1569578135655403127078584875289958819165879731425120480643411019165576153207204742934587840463529029933506319341975655951757966074754873398680059858166239701180289335385822414809982101816732776915850136611583918477126930957648342127180442693460098 (-931847344044856638297/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 221493832453237379160553609032052288663671225148687088604328166607913201565609824321056450916397534012554324430838249425554169761964174281158229485277676879982477166381693760073795438437316074134985680931680418458643520347991008296741283708465409 (-467642083916917047597/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 630827141484139232450378849554805309632972273680282530969508306571628994667291667645829555310704369067046019996610334653029515187594230986457098464770760254255560138810916760005513787480264610801576283239902776647285435259201704783422122471129346 (-235330520926145401071/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 295074069373497238197997350536499516608580117220612759712031234372392779201136439318463167023652965751610530395881213010591142127556098290841162652220993943197037384216681219819971679342735508257032032926342065956229773518227720270983433836777729 (-934245929481329468409/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 633167380127698133983782911027198440385001569375373749181561522846050643171773753994246539456590062494689085404373514239321770211846645190279873189626082414989720446161946398695780110067952654987676684699734141864109455033193155591888046037766402 (-940463427842877320511/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 523910869673843769562609971527678116637458009372952952027474032279609310138009771365937008032312011618782262146015543334187321183834890968000527593313568000588945000427794980151548755294705976425640363682612683425710311012693922054820115134624000 (-375351271396750016403/100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 892604375880746003546954624779339266402271165800399206030605082655580416090042069988299592503229616523340251941888346240425278018503491919737852400951834349505781984789052730749177141164691283041686754576583668473585295285179373175978253151305858 (-115991134614878289807/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1252074246935640949064899722733603235862609054677169569300917412718029589549083413111662696571168608739119862763264582814161083753430318224334889429133583252325815340860038073824106533623944507413402359365932053516582450709992817999488913832755330 (-1881641738275519581837/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1171102385781876344028943498616363304951095217998289848874945592504606488511725439542900631213329768199341081110742355651948239563323482316964955200986323536729411618032682069593469300747742749552647567345172236471245978961587648835504206054609026 (-469502455175271232851/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1026130270928047186684851021955128618042840540274283258580553090550051877663557576152802322377802142825557909927608640647996102284841826492593290415783801010391217614154267050494741697735580191444565990230976721463861837992326510736387112516743296 (-232962445768351156881/62500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1228956345084572472848365715499456382719570355536016647946831427358037840808851904896074892441539768077716567329553777316316400893691942052810932398921059745306226388617308395234792115543096416454763085258153366939870775626554535928111145594814721 (-931593586938248427147/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 679793861753580854036846933506570667792615929010195628043999200087755676791801897224489564629139531732749401522935122824167793008203670010499892343708165255013293730083695542515342068660859670266083264529782164702314162621079390200704147158352130 (-37389751385883228519/10000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 671458947900207082594583479373121115018233607565649191838091640332769783247422909304220241698139722175962223497985090614958024101396065270491249846065738622451803637725996169016003027993215285929332607988183682712301463412782010575748290257518849 (-1864032767393047561989/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 460443249673535786370248176893020560738211245337584674268266567446419573780816536726245438905888924164351377376882753141803232278077378931209109698711884957976465888032682129956674377927852759108614436517857266847150070325368154567918319447539841 (-376311211089473569173/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2344167511312263747153679900164947408865715305546438587627143515186677440131941655921299468230129526041705899118172754156604427266354575702258276030170639340167323362371385341266918800060427494879769789254646877085545687665438578076405830285951232 (-452822255944393854861/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2909139544300436589112312920004166758277357782563189521133314355406881983739440522370358133250109404879982695564705414225068263024496392794344211140078280512952915242428088553963731134648767608754373440533801844729336124696320319531307422479737088 (-167532575023206352617/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1353861747722866203769392661134441661395589032442335019182086504234779165519294842551448079535977011632060154966067786770166446192936544800933932970562721625298507902583284712777073443512004395021003035137277121360344824318965794990674249620615298 (-937482486739461823749/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2230520842668437109656227567781141819050782815879931778093460633055910273906780273905250527398040723193841837675916714044264249796286625819289353162507916389569669784740876286177966464798816634240096471800499280955208151531212310433968595934306432 (-937366614860145875211/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348627345043674074627539769418440899293188931517822835753508496322105983964186381609092939062497700414800749515591806041378142783522051994423915956591317992080328868108004600002894203649069735446299946628720114978180557076850115416677113736888588 (-1879918303766479795221/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1215942021868267853944935287389654412565076447618014482215432824034779710008268754421885166618346620502513636323069541952676860031295354023182241804302960418507994207197641749598163852015081100945667132109627081881933080286282791800482780020769034 (-939370883122825513023/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1269272671067783982932153276430682436750722080831364583979069236174821862214770644569050543387719977426918233754516133620364909942359652866493252814435019513440190690488451002598012243303297087101599098155321517504425402243022808253135494419058816 (-941145694375452614037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775033230783679776307460516717154335485727191005735231923179507821882397525490506467582834665343435474470752865755226684805601308128404665814283133630112789170081245776895235359131522101152019325707060066567399019736053112270117434731487921676419 (-1872726410056194326259/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1336257798916092102756171904663813232425249555027660526105285695020773768003658990493238211368198118545070979706603375241383243598940739931589077343005291524339459257159900415637346451114073044505233442590407525384637419971145812691553492225450250 (-936706692826835189013/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2181577877200412474513752600780655339689282942387945049682461876200061759014871139673927319482237491257163426865853655921907940143279438020767240350545867681159962418327516733523279206002306787765118127397958729225967233634661503989606642382602368 (-89993250835924331361/25000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2093792138798048635733997837039550803992708958472170862433356342302672409794370816722555814093647518529004242440103173077991979228504891951118029579180873188474085364255831921555624597386319367553362920642321123941491998778809136595728420604641548 (-5877145620162906969/1562500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1628808076202027239710094086937711614181107050726900291521329619035895981405883267841207238332519354159865086590582489099483124942025466892100295144658049246322019026802017378675464175444108685606084415707939106833546343796157728220959395145011476 (-938648058372307228011/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2100257768574117938328142422365779447508298550270328448949298851343629083063617900622063567982135059056548146303462842083767484587902160804069372979006241978643501958633670065743494603256024665454761349931630855845539922126174118801111589142147201 (-470155499326675442019/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1660183636708001849382239657715171686183620788725201937158899431262869857632274237697624441409832683445097406291658987057345308044368260347954033581499044144918559107925410269921047332658434978387577821294255794364975149680525158043586319631733004 (-1879071567490734361749/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1360315239628913174513580599936184513908228258065241950863407304746822991830867055011146844085318613856718628647344618517558771521220834951401375762297090411606338285738573015532690768671729527160319079498278315627616481146517634138133511593918595 (-467512500932033727543/125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1450056112794404447292191861394426396073125555760812549220959939977895163748520249187813488312582064704811093654350773446769058606015052752434618847058498358802690155932482767301813383999794609516961828314222055643394337878026283495552560592158986 (-376233021557528614761/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803776227935235959852919863906804218559785058512263823287459799372191852924495101368450092048824269037046278890436412019811529436794647784367062844513503178642678400823962880651532635110702381732253235251062900347283596846898866925104566696517900 (-75250782518214340719/20000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 928147784017378357083236487771896209433892412482035001281617968350452019304419686849835139645720908857277685338400224608865097439935386044678101495653822726235220242000155094151700656389333191768117537394204140501710064457969280264324152238190848 (-188207275320838531959/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478893582166070549536473100015852850499136454545194969688976078359975917494637231215640420301227303881517029174987434701781600954374035298958807514713626326781186164596571830757091926467061555852358930349178905395358823183886541872294932033429760 (-373879463375070346311/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2410020144631169618154682639989423302787288280764062682093344327810711455408919561322724278875320436800177759449544313552696328499424602658616251332447642383847819746223135151143256792681132843949457540410699895092878267100047769183479282360234114 (-930719700422498060607/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2020184213989733143359515175698817964991581986584239738655070895329895801064672792621365667429156431560230970592608308036443290835164267479005311131466263478561808842774783832290496203200758168677375625909668843632774864784908587908474377238077719 (-941073511276720960491/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3089323307525931996395850401869581841446488393098772654561874390169270972455779800637020823109332124893234114779874646566888622445261120874366715086191369280776503446547363774360020345619942677967732370508464660916210695064458052712457123584180485 (-364203673964816775153/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1998222379140964960564140592501012980234658302185328953123553956034446080068175849650356267101155926078070280722797260910895676745522914112387084611518997513085977246954855979115544818849179493766237221441362485025839152331483555098168888685318423 (-463339883064481940163/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 701253980610137737462723684627177497768404481845681257555199762712218268686249642804412215602066209476329467255471816416824004668364873059860989784275113651247404634485242137477671571201591503014864114314283715390186127697159331677493012881432832 (-376611288929428399863/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 574838168515071934582232806507345701556741358304807730026437466696243824549022628128001201116606841795171616916035217463763183514618133527060617731437811986010861245270910783974999325751882098914187398866617833509321865398752889905156209616675072 (-937656018906825024159/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 713851474783593558660320293225771238238114574686553477545850313819556780609996912825599433866956666347884655496400270419736965327592170931192227796147820881333884173374933084867023527275450381868118058836811960765214376374261256638142367965163776 (-1881462123934633273839/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2400991210291216710990542492909802166183558095842703604658650896741966880679696264297824698385868589809626299058651594084809562632828667089088873969695808392076766214873925783259602967626806719588110481781617921967875383366194833621771098499199242 (-932641332457943774091/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1421346768278189699667077061267144444755799719861311497134196857387830159176548961978814121306504216839574809611069463144780376762234417035250210715942780197241567102648223709696925028276656272287621199785938532156199710415458247701305136029782282 (-1874504846619645968241/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2229432784203965107163414269141082398809400070403548968770129447412528561820772815622279904306940124604219194645603571987113172519151037441512609795341614779445809992444374233362244840482169511846895778428511967180960599525723874149752330857865486 (-37488386599864185789/10000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 757326407947342242998236053833015322670609578041852107076261921167157499967650396182342757794170273338117410019455128522346402262656175342229705391770741452671456421242682402473085607890890526655271962708328510714866513189777210246057091360911616 (-15030661865568675039/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1295603513998245536192829979603020857343701177457581459062831902958681076597520882644480977466355696337249749823359230030464336684762751248483346881126038524507308406436258348424724293784471249746494773297424577831246613143451129040165111315648768 (-930896766287647758543/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252871624994098331427434773624275450755236830935663355369641138006397852231421366807836339534281916485001451037651788663297125766764227160099618596821170335464985290927532983453654759755999535457837177884310685110508268222527878924130893099335936 (-1873275386714725258323/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1873967915364749332014757874409119870987736783969341804876441354166258028825836164402443141794582028746679334657593047428784609624652159946740024336891616481400912969409140075306484434230903428175048792638230869927799366140906936863706499195523338 (-1871136808393310954043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126283561193656805490550760109207224870152011283606555415443773589145685685879565281368535611011346957501691666411532909965194450345816288206689755708434793249825113141209293714818007405171844194521580624044497001950282195899814962728436034318467 (-373422272969824386201/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3090457443012011995222448246127521649321685963689800484172158902223197208816224242465260478275177299011659629221833269254361978054137841239264981416781772798931243864026275153546931669469533652102115861321937359246021322175673157906927656319680643 (-932865004581782116977/250000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1003712666874018738469679480981432647428190605160464767469168475294860901731902129355979171169879465559733308710349885302920723926920967433189626548746413686447061650819597409513274235456559489907927204914033523137577323799543840138182106223607938 (-3766108236923479731/1000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2761096860894128649840822015766694304594101782781194903612365983259158066655978653056153201104989061874810483289508568284904193971670938600524389689127368819074051667477354178732193417386506605715411887753224518853872486334353559082280604039856258 (-1865491284618467976837/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2351543142729901821443390842733908519884449052631596704409073115442026005934399280482772675198133548904249683355199271812394727052955842103431379337426837831120877284360350619591319529251351625270984973332534235283800600829685613738584224664608898 (-1855278126807893155989/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3022976616012640079735063752497326977351633046731046015254017763211744101519626107858169274012807707015046382422667748315491762093902344322000437157652447063489316474004844371400951546304449744992485383375187669747950219950513435114388446273089666 (-46686076485864337707/12500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2227207099964609435505997352140251888477492337607349130259544153576165223272475181340399977689632311030709067855299811308123880728001962129623830191732392481018841051322216594231359501328684065142708121968180268166814705410423576135336486357176588 (-37181747156215981881/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1815007169853921562086310148173505847428642092367268460282112197053546739215454629723808086484013650127347739952460833802054230789472089976484713057792876964274618672351630869341950668265133884210519328425912509668290636863687875978624291895595276 (-1872026284380294104643/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1664546159103782186011209210614245874232212766630970858616540511642520001116086168880306765238033968980648033449098279693989169670092399297819003068274687120207926705232827878376987504745704612333132258147764111609709072995840644067514234526347532 (-116601571638397193763/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115276935448002402192973665809830800381617819135011896958566379804168365509922627517681656775484446325311786727681935452889967590346832407927663192044413851062096365310836873737897884589937422267373743040144631039952832901977191966342763401924876 (-933409894932945696657/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1492174782241278500143552072333962170778789380332472432603833046261667051070504437814945678667886374430566704662401832935688314901889957333485050662768267281324312360969362474062576808184894824095542697961208683316599572558004297043595167317553420 (-1878116708270074441791/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262964550433928778263892421139703239246712982076116970884132833563796036866572238351001243542128877929686873605009068602899829096088530980281146049899923599090284603265144285159245970776066066793116490719704022318618382958291714135976609193033996 (-1879087763749276456473/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1563353544182309681370798053747071401392484534339807031282155550252616160139416546174128307298802833417857922892462291620286239862393646053194610709208241299773327942796219602485003353942247765732687208208595082353692351941048823175660185646805260 (-936522591587675663643/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761314769522040346469387466869501318570619065044480480029333356373364528781490543549294703494928034292599932344890304673365588744646734019900152362715741986732188694632328588525839627803577103003626415294947012362847771469324646704764275314942220 (-234262561474304652693/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2748438260619659072422771392707381794425302278812591758192511296350163186222380132588083861406533997367083654545208534872926167634467536656143845249702884485220507941057790381005524769233245965643742452522981436217584075069270118555072345731899660 (-7146974259649475769/1953125000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1231698201363054936417492768175544032121118217850387801382191958795948629434752504672287530800569890535624857745189703742492788224910492532854300065342497554728213687484486259181797325759187126408461769283591683082662507108250252340836664461087005 (-375373706351582439117/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1873488521592729400687478042408875459709987067292543121021553973440653861074103755816876886592691298485488386163992576010217059241167811949329742390796182853850463092133156783980757417651603724385955457073522947750903029941976049932349929398763805 (-29328561543412033731/7812500000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤296) (j : Fin n) :
    Fin 296 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough296 : ∀ j : Fin 40,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h296 : j.val<296
  · let offset : Fin 40 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough296 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 296 30 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 388090734863798315007375665110269866379623330862899360112063408723298381273106675741114604657044529654114241710375184887157234112147094241095902957238126312469526273343004087527336706052361028267693749912339306713250440139180420300741276600836352 (-117648502484927205843/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1074136692931428382655341763711002143089019825376240382445903242730891716864288786690992727794741617913610735408816679623419186652813236964130038917514290697591013527820988524820018058204665696911271779104340137406978557027654323303463365678117120 (-940891848696497640633/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1670215456046818843848666247505087746407078129005997685118425490276581604778922150758655181760612865935207041281521106527969750321710815238682813666088850222617966349399812074633912527903029266615399175018569118046543563160177467204766972919734403 (-115107908806256505819/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1569578135655403127078584875289958819165879731425120480643411019165576153207204742934587840463529029933506319341975655951757966074754873398680059858166239701180289335385822414809982101816732776915850136611583918477126930957648342127180442693460098 (-931847344044856638297/250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 221493832453237379160553609032052288663671225148687088604328166607913201565609824321056450916397534012554324430838249425554169761964174281158229485277676879982477166381693760073795438437316074134985680931680418458643520347991008296741283708465409 (-467642083916917047597/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 630827141484139232450378849554805309632972273680282530969508306571628994667291667645829555310704369067046019996610334653029515187594230986457098464770760254255560138810916760005513787480264610801576283239902776647285435259201704783422122471129346 (-235330520926145401071/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 295074069373497238197997350536499516608580117220612759712031234372392779201136439318463167023652965751610530395881213010591142127556098290841162652220993943197037384216681219819971679342735508257032032926342065956229773518227720270983433836777729 (-934245929481329468409/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 633167380127698133983782911027198440385001569375373749181561522846050643171773753994246539456590062494689085404373514239321770211846645190279873189626082414989720446161946398695780110067952654987676684699734141864109455033193155591888046037766402 (-940463427842877320511/250000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 523910869673843769562609971527678116637458009372952952027474032279609310138009771365937008032312011618782262146015543334187321183834890968000527593313568000588945000427794980151548755294705976425640363682612683425710311012693922054820115134624000 (-375351271396750016403/100000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 892604375880746003546954624779339266402271165800399206030605082655580416090042069988299592503229616523340251941888346240425278018503491919737852400951834349505781984789052730749177141164691283041686754576583668473585295285179373175978253151305858 (-115991134614878289807/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1252074246935640949064899722733603235862609054677169569300917412718029589549083413111662696571168608739119862763264582814161083753430318224334889429133583252325815340860038073824106533623944507413402359365932053516582450709992817999488913832755330 (-1881641738275519581837/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1171102385781876344028943498616363304951095217998289848874945592504606488511725439542900631213329768199341081110742355651948239563323482316964955200986323536729411618032682069593469300747742749552647567345172236471245978961587648835504206054609026 (-469502455175271232851/125000000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 296 30 4 :=
  .split 0 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 1026130270928047186684851021955128618042840540274283258580553090550051877663557576152802322377802142825557909927608640647996102284841826492593290415783801010391217614154267050494741697735580191444565990230976721463861837992326510736387112516743296 (-232962445768351156881/62500000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 296 30 4 :=
  .split 2 false packedTree0 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 296 30 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1228956345084572472848365715499456382719570355536016647946831427358037840808851904896074892441539768077716567329553777316316400893691942052810932398921059745306226388617308395234792115543096416454763085258153366939870775626554535928111145594814721 (-931593586938248427147/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 679793861753580854036846933506570667792615929010195628043999200087755676791801897224489564629139531732749401522935122824167793008203670010499892343708165255013293730083695542515342068660859670266083264529782164702314162621079390200704147158352130 (-37389751385883228519/10000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 671458947900207082594583479373121115018233607565649191838091640332769783247422909304220241698139722175962223497985090614958024101396065270491249846065738622451803637725996169016003027993215285929332607988183682712301463412782010575748290257518849 (-1864032767393047561989/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 460443249673535786370248176893020560738211245337584674268266567446419573780816536726245438905888924164351377376882753141803232278077378931209109698711884957976465888032682129956674377927852759108614436517857266847150070325368154567918319447539841 (-376311211089473569173/100000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 2344167511312263747153679900164947408865715305546438587627143515186677440131941655921299468230129526041705899118172754156604427266354575702258276030170639340167323362371385341266918800060427494879769789254646877085545687665438578076405830285951232 (-452822255944393854861/125000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 2909139544300436589112312920004166758277357782563189521133314355406881983739440522370358133250109404879982695564705414225068263024496392794344211140078280512952915242428088553963731134648767608754373440533801844729336124696320319531307422479737088 (-167532575023206352617/50000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 1353861747722866203769392661134441661395589032442335019182086504234779165519294842551448079535977011632060154966067786770166446192936544800933932970562721625298507902583284712777073443512004395021003035137277121360344824318965794990674249620615298 (-937482486739461823749/250000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 296 30 4 :=
  .split 0 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 296 30 4 :=
  .split 2 true packedTree8 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 296 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2230520842668437109656227567781141819050782815879931778093460633055910273906780273905250527398040723193841837675916714044264249796286625819289353162507916389569669784740876286177966464798816634240096471800499280955208151531212310433968595934306432 (-937366614860145875211/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348627345043674074627539769418440899293188931517822835753508496322105983964186381609092939062497700414800749515591806041378142783522051994423915956591317992080328868108004600002894203649069735446299946628720114978180557076850115416677113736888588 (-1879918303766479795221/500000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 296 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1215942021868267853944935287389654412565076447618014482215432824034779710008268754421885166618346620502513636323069541952676860031295354023182241804302960418507994207197641749598163852015081100945667132109627081881933080286282791800482780020769034 (-939370883122825513023/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1269272671067783982932153276430682436750722080831364583979069236174821862214770644569050543387719977426918233754516133620364909942359652866493252814435019513440190690488451002598012243303297087101599098155321517504425402243022808253135494419058816 (-941145694375452614037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775033230783679776307460516717154335485727191005735231923179507821882397525490506467582834665343435474470752865755226684805601308128404665814283133630112789170081245776895235359131522101152019325707060066567399019736053112270117434731487921676419 (-1872726410056194326259/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1336257798916092102756171904663813232425249555027660526105285695020773768003658990493238211368198118545070979706603375241383243598940739931589077343005291524339459257159900415637346451114073044505233442590407525384637419971145812691553492225450250 (-936706692826835189013/250000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 2181577877200412474513752600780655339689282942387945049682461876200061759014871139673927319482237491257163426865853655921907940143279438020767240350545867681159962418327516733523279206002306787765118127397958729225967233634661503989606642382602368 (-89993250835924331361/25000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 296 30 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2093792138798048635733997837039550803992708958472170862433356342302672409794370816722555814093647518529004242440103173077991979228504891951118029579180873188474085364255831921555624597386319367553362920642321123941491998778809136595728420604641548 (-5877145620162906969/1562500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1628808076202027239710094086937711614181107050726900291521329619035895981405883267841207238332519354159865086590582489099483124942025466892100295144658049246322019026802017378675464175444108685606084415707939106833546343796157728220959395145011476 (-938648058372307228011/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2100257768574117938328142422365779447508298550270328448949298851343629083063617900622063567982135059056548146303462842083767484587902160804069372979006241978643501958633670065743494603256024665454761349931630855845539922126174118801111589142147201 (-470155499326675442019/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1660183636708001849382239657715171686183620788725201937158899431262869857632274237697624441409832683445097406291658987057345308044368260347954033581499044144918559107925410269921047332658434978387577821294255794364975149680525158043586319631733004 (-1879071567490734361749/500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 1360315239628913174513580599936184513908228258065241950863407304746822991830867055011146844085318613856718628647344618517558771521220834951401375762297090411606338285738573015532690768671729527160319079498278315627616481146517634138133511593918595 (-467512500932033727543/125000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 296 30 4 :=
  .split 0 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 296 30 4 :=
  .split 2 false packedTree17 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 296 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1450056112794404447292191861394426396073125555760812549220959939977895163748520249187813488312582064704811093654350773446769058606015052752434618847058498358802690155932482767301813383999794609516961828314222055643394337878026283495552560592158986 (-376233021557528614761/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803776227935235959852919863906804218559785058512263823287459799372191852924495101368450092048824269037046278890436412019811529436794647784367062844513503178642678400823962880651532635110702381732253235251062900347283596846898866925104566696517900 (-75250782518214340719/20000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 296 30 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 296 30 4 :=
  .split 0 false packedTree16 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 296 30 4 :=
  .split 0 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 928147784017378357083236487771896209433892412482035001281617968350452019304419686849835139645720908857277685338400224608865097439935386044678101495653822726235220242000155094151700656389333191768117537394204140501710064457969280264324152238190848 (-188207275320838531959/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478893582166070549536473100015852850499136454545194969688976078359975917494637231215640420301227303881517029174987434701781600954374035298958807514713626326781186164596571830757091926467061555852358930349178905395358823183886541872294932033429760 (-373879463375070346311/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2410020144631169618154682639989423302787288280764062682093344327810711455408919561322724278875320436800177759449544313552696328499424602658616251332447642383847819746223135151143256792681132843949457540410699895092878267100047769183479282360234114 (-930719700422498060607/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2020184213989733143359515175698817964991581986584239738655070895329895801064672792621365667429156431560230970592608308036443290835164267479005311131466263478561808842774783832290496203200758168677375625909668843632774864784908587908474377238077719 (-941073511276720960491/250000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 296 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3089323307525931996395850401869581841446488393098772654561874390169270972455779800637020823109332124893234114779874646566888622445261120874366715086191369280776503446547363774360020345619942677967732370508464660916210695064458052712457123584180485 (-364203673964816775153/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1998222379140964960564140592501012980234658302185328953123553956034446080068175849650356267101155926078070280722797260910895676745522914112387084611518997513085977246954855979115544818849179493766237221441362485025839152331483555098168888685318423 (-463339883064481940163/125000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 701253980610137737462723684627177497768404481845681257555199762712218268686249642804412215602066209476329467255471816416824004668364873059860989784275113651247404634485242137477671571201591503014864114314283715390186127697159331677493012881432832 (-376611288929428399863/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 574838168515071934582232806507345701556741358304807730026437466696243824549022628128001201116606841795171616916035217463763183514618133527060617731437811986010861245270910783974999325751882098914187398866617833509321865398752889905156209616675072 (-937656018906825024159/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 713851474783593558660320293225771238238114574686553477545850313819556780609996912825599433866956666347884655496400270419736965327592170931192227796147820881333884173374933084867023527275450381868118058836811960765214376374261256638142367965163776 (-1881462123934633273839/500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2400991210291216710990542492909802166183558095842703604658650896741966880679696264297824698385868589809626299058651594084809562632828667089088873969695808392076766214873925783259602967626806719588110481781617921967875383366194833621771098499199242 (-932641332457943774091/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1421346768278189699667077061267144444755799719861311497134196857387830159176548961978814121306504216839574809611069463144780376762234417035250210715942780197241567102648223709696925028276656272287621199785938532156199710415458247701305136029782282 (-1874504846619645968241/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2229432784203965107163414269141082398809400070403548968770129447412528561820772815622279904306940124604219194645603571987113172519151037441512609795341614779445809992444374233362244840482169511846895778428511967180960599525723874149752330857865486 (-37488386599864185789/10000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 296 30 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 757326407947342242998236053833015322670609578041852107076261921167157499967650396182342757794170273338117410019455128522346402262656175342229705391770741452671456421242682402473085607890890526655271962708328510714866513189777210246057091360911616 (-15030661865568675039/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1295603513998245536192829979603020857343701177457581459062831902958681076597520882644480977466355696337249749823359230030464336684762751248483346881126038524507308406436258348424724293784471249746494773297424577831246613143451129040165111315648768 (-930896766287647758543/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252871624994098331427434773624275450755236830935663355369641138006397852231421366807836339534281916485001451037651788663297125766764227160099618596821170335464985290927532983453654759755999535457837177884310685110508268222527878924130893099335936 (-1873275386714725258323/500000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1873967915364749332014757874409119870987736783969341804876441354166258028825836164402443141794582028746679334657593047428784609624652159946740024336891616481400912969409140075306484434230903428175048792638230869927799366140906936863706499195523338 (-1871136808393310954043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126283561193656805490550760109207224870152011283606555415443773589145685685879565281368535611011346957501691666411532909965194450345816288206689755708434793249825113141209293714818007405171844194521580624044497001950282195899814962728436034318467 (-373422272969824386201/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3090457443012011995222448246127521649321685963689800484172158902223197208816224242465260478275177299011659629221833269254361978054137841239264981416781772798931243864026275153546931669469533652102115861321937359246021322175673157906927656319680643 (-932865004581782116977/250000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 296 30 4 :=
  .split 0 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 296 30 4 :=
  .split 1 false packedTree34 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 296 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1003712666874018738469679480981432647428190605160464767469168475294860901731902129355979171169879465559733308710349885302920723926920967433189626548746413686447061650819597409513274235456559489907927204914033523137577323799543840138182106223607938 (-3766108236923479731/1000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2761096860894128649840822015766694304594101782781194903612365983259158066655978653056153201104989061874810483289508568284904193971670938600524389689127368819074051667477354178732193417386506605715411887753224518853872486334353559082280604039856258 (-1865491284618467976837/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2351543142729901821443390842733908519884449052631596704409073115442026005934399280482772675198133548904249683355199271812394727052955842103431379337426837831120877284360350619591319529251351625270984973332534235283800600829685613738584224664608898 (-1855278126807893155989/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3022976616012640079735063752497326977351633046731046015254017763211744101519626107858169274012807707015046382422667748315491762093902344322000437157652447063489316474004844371400951546304449744992485383375187669747950219950513435114388446273089666 (-46686076485864337707/12500000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 296 30 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2227207099964609435505997352140251888477492337607349130259544153576165223272475181340399977689632311030709067855299811308123880728001962129623830191732392481018841051322216594231359501328684065142708121968180268166814705410423576135336486357176588 (-37181747156215981881/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1815007169853921562086310148173505847428642092367268460282112197053546739215454629723808086484013650127347739952460833802054230789472089976484713057792876964274618672351630869341950668265133884210519328425912509668290636863687875978624291895595276 (-1872026284380294104643/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1664546159103782186011209210614245874232212766630970858616540511642520001116086168880306765238033968980648033449098279693989169670092399297819003068274687120207926705232827878376987504745704612333132258147764111609709072995840644067514234526347532 (-116601571638397193763/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115276935448002402192973665809830800381617819135011896958566379804168365509922627517681656775484446325311786727681935452889967590346832407927663192044413851062096365310836873737897884589937422267373743040144631039952832901977191966342763401924876 (-933409894932945696657/250000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 296 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1492174782241278500143552072333962170778789380332472432603833046261667051070504437814945678667886374430566704662401832935688314901889957333485050662768267281324312360969362474062576808184894824095542697961208683316599572558004297043595167317553420 (-1878116708270074441791/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262964550433928778263892421139703239246712982076116970884132833563796036866572238351001243542128877929686873605009068602899829096088530980281146049899923599090284603265144285159245970776066066793116490719704022318618382958291714135976609193033996 (-1879087763749276456473/500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 296 30 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 296 30 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1563353544182309681370798053747071401392484534339807031282155550252616160139416546174128307298802833417857922892462291620286239862393646053194610709208241299773327942796219602485003353942247765732687208208595082353692351941048823175660185646805260 (-936522591587675663643/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761314769522040346469387466869501318570619065044480480029333356373364528781490543549294703494928034292599932344890304673365588744646734019900152362715741986732188694632328588525839627803577103003626415294947012362847771469324646704764275314942220 (-234262561474304652693/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2748438260619659072422771392707381794425302278812591758192511296350163186222380132588083861406533997367083654545208534872926167634467536656143845249702884485220507941057790381005524769233245965643742452522981436217584075069270118555072345731899660 (-7146974259649475769/1953125000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 296 30 4 :=
  .split 0 false packedTree39 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 296 30 4 :=
  .split 0 true packedTree38 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 1231698201363054936417492768175544032121118217850387801382191958795948629434752504672287530800569890535624857745189703742492788224910492532854300065342497554728213687484486259181797325759187126408461769283591683082662507108250252340836664461087005 (-375373706351582439117/100000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 296 30 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 296 30 4 :=
  .split 2 false packedTree31 packedTree48

private theorem packedTree49OK : packedTree49.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 296 30 4 :=
  .leaf (decodeClippedLeaf 16 1873488521592729400687478042408875459709987067292543121021553973440653861074103755816876886592691298485488386163992576010217059241167811949329742390796182853850463092133156783980757417651603724385955457073522947750903029941976049932349929398763805 (-29328561543412033731/7812500000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 296 30 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 296 30 4 :=
  .split 1 false packedTree28 packedTree51

private theorem packedTree52OK : packedTree52.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree51OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree52 from rfl]
  exact packedTree52OK

private theorem numeric310Collision68S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision68S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision68S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_68 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 68).1 (representativePattern 68).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 68 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision68S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 68).1 (representativePattern 68).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_68

#print axioms solution
