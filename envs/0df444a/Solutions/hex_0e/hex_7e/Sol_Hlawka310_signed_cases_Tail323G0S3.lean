-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G0S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:47:03.429427+00:00
-- url     : https://prove2.me/submissions/3521f5f5-423e-45a1-acde-2f6747a0fa78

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

private def supportWords : Array ℕ := #[976297760828562034490605950979688152918651498687105985654023408628762147418845060317987338646350134974138960696057405512012172553609472205591194957215276445519990854047431021749591064179340182520974245471738371372682458549864062519640791645417974561585823373243045067834958188466202648125997213939747355673677755816575246897328339316578407405779548494342590627526615495836648770464072993922890584891904964534728100,
  840781893717275006733448660799829852536173651235148191709703562572140555610109831148337753814856780790547791732598292653336186521416988750143380884550012479433304244791491727807825496872770900926822423683619703480839294337854255136555155614801812431971011623894955250977129187164466879275395135224085987729445685046669404809048902219444545727411412570257491164943009500780829986750656227722906543268863541500580391,
  1088778715820934927346782620738957643204017499455224626412399864216841945831352936808222524860356706945989033333053145392513176072759472265178703022301203112613110954200184811872771730938168385978888714901538463455885104700028799386924746145899134110243579687546807696040122853738857717861328985162813081786745183673379316512782380881655141602838371569497489597869578437921006272966497095582762797634275206062612117,
  964456790163017599475561033667033247646365899837676456485668647067374180070350151873206752861888457496767514253554852145682113190670867373525211076769625968987382153371194663939317858586639832107681060545534346756671133698693818995097270988597239582502328563706061498978168138067857992823983766223392716695745697088356949818598583772439965611920408965845311260223391699834427315560848251736055556107199985373338276,
  1004478954883970910328133946671274341071887779904354501131671022856157294644022319856366444874793504147893902156072146324049603843574199030723998409468594802589716155084834154824120143702448665310066885600435892181708716100909093080282659824700137366539024357863145148846958060816149263118717555579517677388209055142053405534864373455546007127329382763553238415717403161759923919347867382453336945190510800080354662,
  1058220506219566305161427576971960430347868475196289484070310312483452178986951791422874886747558293501969460508070052351403719789300437513010041256092011781469375383951900553061897304159213367445646085647406846120407763689763634352623986958153762544544007045056146175114441181844675882592051568217870973787678359456097983085721334043726042100358564966635264306578638138755122871153533145470856598713196263076099175,
  1045076900687419855479772518214214076433234999309678355763591235940026398547072416743536332676179421458991070566584442345299602560987919044221082011731278723391725379022406112754443489512666910336223209841896145108124578680429510984492835292896608567093813021592462667261172938154509516715844734695399015790552609410128549866047664505891323722706245265524750219768585261111010324734910949726719438883355152058849978,
  893402811239250577261074252452563859255470976047850160704106670970107242917372586627315799832708974835251440446253549879705200088619996338336845746001025107904715484756865713666277193747466083823666796058444995693468356677539564684021942198813959867689464509786787369312965636028145598573105477922069621259924734878702007141477795001888907590709798623476763642997128373011437907233072209501981751879521303484812888,
  1172544670277935437843669174446483847987617471226770663056468428582311219020612917199601968272625549558876138056146374011476894999692429044720612656338283538006684387735788691034503856366981697189073413010993509023821836739294178528228969003976321864272310544961675922795417382738534459507708129400770734864331361863187410406208846134822260540885406672994778384825111853879073354816546950622628467053641371154542636,
  704037914094400182241632193526909893720878609961312597217855965078361061116589097122514754860925060709461566810770146253661235093125472508285774272404132409756614072257112765966259121415758578599239417920397142800660294488704031310621229748819326775384125775465975279988632343646119038695475714641186213577769384812552091676740517384138792255831215640520014550494323296060576274626186922511218424229233616979528376,
  845185309965006601733185649152388939805059629785030392630482753778513841989069160359305038756916798747675631219668095995944608210810695010229317892415986132707385118845235954168414656996026163805948753292792657020643684674423242747114945619286012136019792230560414760655496860701663878134195642267020989026883567950160269683233270885127457460162709372766196977809560417451603438217730845029006125852659433026179420,
  1014529921520218540658988344627966421330911806664175265869876821399222944067629683783282021665851340942960883358363044974158048144131376823368028408306793562357241691622893569762692115270637288594928550949168600596185287948825264563632460719438236366579086972813037040208204657049554445941589655587485298692329022101887812103958709587081779589541501314772237073721846059010482951739193066428732662372982917160551632,
  1170738441247216991402627268211871932818363373591093351251659251549952592629516904887221816501386863795782864520915347175906179566254048119232560596584616364451637358022126457362628518357596941865927333051736162531192041150541758456522084223533646266415168261440178680623075074239106561588152643520899158128675159852958108941398115895921967369593040924256220561529831168139838876080369687696762141590672199581722612,
  614376218754168960356198958219381349504367789522755122578949384637676689900932116459743903117724925062677466529948547515355653981182241072681155493639160276947748829068403339467940419336383962252826595728966014663975865216892120996064591275812958125106660792034557568101261504107714935960355620896770247947013135692464243632720749956386947634363536891312141999665024757880599649514061013521033293496414726033014003,
  1179043181762911189076485183789746632968111767086771065456936792377751520672991630742544528842175483812158459462481881982129016131860109749864758266316984027041955199394544431931308593417711971550238358738363099897549185938477185574308839389895452307164355298057571018583437028699376888543689034646704945005391604008194549143409300963358642952796446724030531375124874423477825328021098837958977205433803087991048158,
  614550511192612634008346283531225726353423769341824897329344729943941421164995028311261764451768998898557407753289094163963554252957632723031280219771848313490280859867601298928106246133452298306679453798946217968001326388847791432991309417603302025453272251505050280594006855961150127571484209654936371651654441765931364256759445056027261782845496011362676882369763008543082329786272574492710307728176950682212383,
  1075929823757465504037158607953451429447212796060798321891761081557010087877507510331021777773916463327757846172995599689787473534750559607806242249607363043356927926650653755465899858258706224759250261294018016824624198607590427099049659234692857983564957106885833508746032270216457891804143824772889455197820650158238373850986123280685727222283870370575202404684632364380110290827090467721543831500157070326826380,
  624182782044634550968607578247889539747189422007200242209608159876353448931222701034625714327810816832687902132477972871443221427702812874431095447330387973883181202013315237374694016576747762892811665181726005940045104838045143386072547857618888157619821350342983240158531668925196118260355159361960942780765827655991514946299341502229950184324440181476990792744842991168762665472127298060193071053419219937257251,
  617414424171390587222173532024773867588594561899294368224012357561491085302003289318003963454253587721948136309940900345996160829280383835439003646314786485923048783156021491732376064557548297615408515038792887224723530853669906498073447881920085350268823876202094278384453386831860344570745779274517103334849044020667544342165457948857688503933633674432424361036229891925280329783621155821401129814412664915832464,
  1220136412428255761611547850292267506997437416898633922044799958422100281736072986340555643378763548022131803859857390699374622464675517573658672274822039636895194082509803748738766282813990698565608534456026608645133252793574739587291984087541279113867082159622993623637270921226338953480473644730959977024288391793056628015340374898413504841189561764104398214011219910724147793154792203165945100497934458167915776,
  628825559305860860672432439905991909660381488199399430970972167506142343748244226187206596351861815877355686923322282241582201865663810246944428179333235578823674528526135510161362595397705438035938218600616937818013284572117562413862433675141009809432170873938289038849998790733255888560617416120794714422196973072491126980034830981002011849715103449872233772645475352313937387953418769058803744800848673861687817,
  1118770678531599592822387812393798188887769377922337581036596105173408827447516209237702398285338874564515269121915377613332380255799214227475795454186090915834834720272896892826176118393592766740998821798782237202386572255147045941753519125486488032796163561138912390575060662673677618379286162673148071092852973297355104678757913627880194033815391133395100555630323509299759601953165646711308295205598807070056419,
  662866467726733549011495420376764786351018591270181234086083321965086665112760071618437754694972922231027016824911994111664232660186671036404115466134708834158539816307889165682693022000689946199957438301553797803029279797936917112431551895627123217510452183725941297275947770160117994865602466394499305355195292129382081116422768633793767675287717526310689306287185376214131068589667349807337497750744683006027689,
  1103582900209306911237898486414243277436701188522777330838438988785921745684480739203162069588613157135886029499887514591760092144693736210279964787396397512361747941525518199822957240714454244402397129637606063705391427150833024121100013387519525059680688724863287651543061398027681659390786592424886265479958220191523525822792463090914982298469838293490028943022000362548809252451351816317287631150899916118510525,
  766411503386962485864435330598515774283543814548420527844535160210639155245196372455341767759012556514500085253284446236683695371214540339239134986246031146957536774551398617016762475406251373383159631759634242125545416925750586351954964685450275981368351427506118398323543636926052931222155822095812298571247481246939439090541508363930916000582785262321620373810858374686643713916493562056521731554393015144016446,
  1225501640177147254067077995281867466321187477541156161621639878959078798522751938608168473790133912143525687220453918115563143717337784591294586219144364370461409617470784313460582937707844252031803886286939497415641068052051641500186127852872066008785546149050143277282080476891090647636013041022997721824924574151337024497717668891758137093156975297470368785351344105825663089783553113985774366111940567453775655,
  1057477977701843028682268554399530377245260747453377420212472281247282661166727449458648976154529883869281582955519807160134221528192901838121490105805536945577983504533324735636195144187242670125977403460136600748575148082612254879014798672804785714516012045028916484194848302877938722090638005413570860358125016497762783401899277652747331995666983069232805533890661605352905521498331009160225481288700045380924980,
  686596944758746772825663304707790429981777207037336172060589476506439391554212408566741178714580826257356661893530788923625747889494073920268400787186281685486462979419514268741361510176125178827596063657183209659315117871278185164705140284731199519548570712795452500885992365851218318300952801144476862684069569506651206235785264684440556668933479212959593064716209795267264655656094933621501677107207132624621909,
  697316261870435560775035607145099731424900395841038479651639554296198884147912497089475022494177975292759842572328262549213697215322181610520486849936322107490006901986468200998816308394059876281463162200516356254825945296626688451030497280040589052900966906627209051771952025032466519151438161947151345201741995066529035239706581405836560679055570398322637546413584430348702428695244019090474254634190870108418500,
  2064199314197945676280232172595216837611850248406334289473608366597553852816257342322566709263057315641234094186060836018706644924]

private def model : ClippedChartReplay 128 469 38 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 469 38 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400607788111944877859694506758688958932330806615732222565399251203913123400033047513894750297738399588701776539595330895259767096246496871941014846012999811317121179781885699065627730558538273226269428603712716131078762148919977563979718142284032 (-1542008109518800276751469/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383705517589574895673518765255866516877196934271843340026948404666633767489959431879008249740085662112414972816010003392255433150497513449691845759479775834892503533782281271228714192835674007411549492020864053967238455693001541216538492798587136 (-1534343783938523539337871/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395742247377384072546114330442959387716014993275131932450382452492744361583915244562745321858375095575441614890160076294200180697800635025317914092157509448279453648828634207417955808604986040451013438766501415580724840659273361555777773739004160 (-38495045281865275652511/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379661913821592536830725156576235303234780925318422406384170305677908030504955577022350730234434816100189841489708400235951697974512310328566434498067752799007958410252422657161970817786190463059906766375948407819749943366693133680615918142050560 (-766255083631697210099763/196850000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400607788111944877859694506758688958932330806615732222565399251203913123400033047513894750297738399588701776539595330895259767096246496871941014846012999811317121179781885863973769767901390516659870480198321042350562873054233888237532862758936704 (-385502027855831903181153/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383705517589574895673518765255866516877196934271843340026948404666633767489959431879008249740085662112414972816010003392255433150497513449691845759479775835635211972278460383126669385044337966048458078882019499530525573156503921438316998652211328 (-1534343786140795302029631/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395742247377384072546114330442959387716014993275131932450382452492744361583915244562745321858375095575441614890160076294200180697800635025317914092157509448279453648828634379169986462194030489478843653488365023594119416431521289037291502264152192 (-153980181066390283960587/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379671290716888800889311466140041618352702110551482331508240302960986365677351832716059005846527024452984607150568503490289716710012245488913836573489346859593434299082429112665088122790444121480622763607050651095797293924489171775813622113587457 (-306502895168471858611023/78740000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3355742391610420288213047668237032851933667536311711220026721360450601309478814107862935766033757386979614315897625410454147523342571830049078765481950850024775089661530208360851407415502492315821886234217058300021428016409765331109584986335412482 (-951039918601450086707469/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3380378699326195769396527381945823344995768672522065405125036733785379659363005323658882659330677527104516726574810769144315176263674122265431861989958579163484854414712472988965914439829886038740592252293448348715061951081462559116308549769273602 (-383208809289070088416293/98425000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3397244660426223861250591843195397080260164175242280448589502585599518277370504437884126888098169707449880535565160281028660495175014894330766121403826669204514047404305089878580085674287419042398880627725509171918961442804452618677997460330061954 (-1540483127902248655210701/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3392036576497105087000060863556209518526043888668813480307344752105063793373947440001546970451946990069223345080627199961751140444582743022325798269174730460102898507315442032395466966855983445088926351123763240102700652880289413372209777585569922 (-38453037615193119114441/9842500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334173266346045306793894490812071796209078505899504002616328530341036949329263622384123055147705990760387458653427918339392948275946552973874541927789261316274717749539740071292670124568607971308803898975850930965627888661508447221987775636656388 (-1511883347408292459300639/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356036695888065396703196029561341088260640230364759823733242715212846817665836383040939298355710844119928396523491086972664785104158133012198944168783397850481301337106362357968086145866574253455826006398663592037499289542714034990638301098627332 (-1521797347658325129942387/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3328345291497050710536487956049697570869228999179847941563332314238818219020455805256638390998781273184168107924061312726654052404697092645415574074155379683544420097382882497976746033645787437026331961899211785276322522906541884737012086725648514 (-1509240662699823950344089/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393178265593284970840023596781007744576981584048756723188790855511868318939739232464838141684115755651727175161287141725404112113938341119455188603917076511167120634522087211700649671118974137497990850317021098202094216250802667981923785053393159 (-192329902712960679069429/49212500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400787147281416480292494247556304176664553821720555455060093778317824890759967537497048571528311243959030400841627779385552979529305863764904789591669849748724731327983353036871993794367130465421295107388836337900916525423397313840732745306296583 (-1542089484167585109257361/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3336491234863274703345294966255444866404476910993650747267859909033893992830846101583191181440739295621588278081057480436852593826204268255590771418741527958641822400759687122558579130413521067759414549409610187804141199388007531143088632350023809 (-756467208047529554582643/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393319856712257856010631368733044561985537839168926318542419480746697182183654374908189662562257944805007731215993371999393777695309170401577681501183147328974674963030019632588810952552117311063986608231063049261358141167222632085273715462680842 (-3848747548152230075681721/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2801067257581703166601819684620474587513654493994900746182306341511799881859192225052999856375816759488442020464684584980514374128122820856792665419991455257119133880524145263667455777903969912681533824872794820906123998914138657262600063263293570 (-153593377342025252351889/39370000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3294109022564713948839581775715935483532743275498634087834351338076167804818387002532965144664431049460892986510866147641773820777653978193080483430276341897670789635610658545746632220995331655162811030243103970032323793099622588649200627195924743 (-149371616505927843322311/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394200789978408199613822327151628310028715669228965025133001603190880715376661754203075711152808470244316146268521887743956534438687875547402190050189959913399487994306049446374659363436894896880228197905809987732825162553286834982640735910945031 (-7695514422117562493152827/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3388673188342070446672226359708323139868273776295698441797085548927974926661335809243777049766533509655894538718276087641283633863215153048385176220341957530029357613111525061030531888915177233175642208659159100864134616793292255864089716219007239 (-1536596359544315651897769/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395568358063501663496070105353255920154105110570541386375994863365147217927567842848966613929021101164267447595716436689662551820242543684280126077024554709864979880000872450730201508532968684991160324216672519067600051136139736296425075254055176 (-1539723031509060273750771/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355684984173662418229018799033394631493524930049504599494689922342332562029699131212859732673810189521862005217167723278857407871187871868256842566252073159460691645398900703997197853389104052998577733891894498939038865958192850541964559760576780 (-951023651344543809959259/246062500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352534138978675656675388869122237950003314878093278762288374360743403602698982620678737401043012896443316668101698452961063668868184619187150210940526920124462469955803465413817208168944315428338289851289046986714485870567733660142601266537255183 (-38005227048957304784673/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400847940819254305068562025145235834299524723345837299470323688311628964606015746894301076764337140531693637031710993727261542614264161614760590719053024312874549999220767046597586255377809544625604013439396660654270086926412649570638467108696335 (-7710585108816130371425301/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3330527711783387384059536449027168483051744665713399846299268755970904965857914495084164854260501799020028428052672030128089572947742291627391839453952410748872820448406498071212473268439433962509728282254225225315412799301583847435546297368137996 (-3775575674743496284992093/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229364764316754788702717888607995998161214700361079314905252509276614893218611711114580420529013826031138337760583017545399936961301647590317507518344463805844261555751588809136222612241886786133587910303443847690451528497814612625229312523182351 (-1907805304700157191666211/492125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3381762833259645527839067890937305149548954100491850547976775545127974426918384728090893604684735811040805487578785965092841773542133638749032525715641020099315235901534826289544143059254276367054943946750896028706509445697490997764630171716505872 (-306692566746880075193373/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214082352456810197402892664491041191367661721986319330023837019922298238189620701837922555705909591936244457007163630206352783351612472366055816061610927683108650017212065426531495441038255736610694461357091684873577080076469077542475926751236370 (-48133949096912029977549/12303125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264183338446988679309122306536197275976460352344452848027187809862117985808055889913821748861747446678490940821006676152602862437849630261261514275272428344003655608067511307841609074391391183144475521472397015267211892694616580791237699734646915 (-38551841653593210023079/9842500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3380893204361713835087131672788378555906831474162008496009535777208098412934862243314322126777248794395065395846887272856730203471176639122878677946740715988548535452365621046949991041039504901137104106542853012932813949957502170912486976214114580 (-1533068556746850910326507/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217724625106113558397317746188043264368949837967779725768461540122638425450313939919605828188249152680835447312985206379438404371024039623553690110248684655328052821683500117708707214233869927112947551251620442791843660779018672308552542607462679 (-152501781958757612741127/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443326616254090188171947652387025172756712071487260497048464194405728218735374805867936538725512544802135171835318121850389450752756679874553018530463355041629756205771263074722202097989325187710182615288334952731044925429550714454645475530854681 (-3830176389090712328034039/984250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154065508066312196652219094703544885460478643225763623966572206330974335759839551688383087442805156354106986063391227500283334502257407809495439440701605783233660218097294734205958956891513127577537603736020996011618765706015700384111826800304259 (-383662757774299347049953/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2104269386710367865900675763850650727615214046637206672055463978833706817259245080686851671375789102246684536905732651642665854421288465419392000160855230161107331047663325653634049436977018149182933291467543459374601586151473904235969153629954179 (-481326963280850856921789/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846416371645856118761622340171386138594951004966986204071915554924023683113758112491346234370516922299305653650361210251513740425804190193552863012613433842999552692672487128870609089188494248750295840198357899028040374070146232673078161359597699 (-1527618115441586810661051/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3168887227850966377692061953131619852642618230123513657045113864652511323423271971003067851870693756263973420788264998332960697695101341322621281795948611392520509081758183499527953657148932267798179278088117723196143836465532105176329583883944215 (-7622922178944013258822863/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162102925218862749584913163441308980559258597356506403604811120763287248720226558205808714031862384308939760130137855227043603278510968640912891612574071402408548985775287059288234086641703647108884170351211221124873466449016852985819189144781084 (-3830538357287399888015193/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2215289795357170269940482990404249973268534764669518967965853628710537261153936030484909695968695001519081884539088847268288116170384401987926402005782356753660080282504278987685137756661518423031290778661237158278403506270409867769667879966798105 (-7639343066642831082911613/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1389484442718614230394331138415454950160582059160012958037779770427916330142541902589605512095943783130582238204798747952431362532024471284795266755712203814249718055965104737497061472449395948002341457430241632315281946582803745581972838620840222 (-3807636671996454413052933/984250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2891209644194393284565588552577859051621841867797445040774669594754382541878411764793645258861614691869727911078896969640979528307586542333338826981417801214930416205380163097286107516846116380430491258880227395782229308982013607583651463434207363 (-7634980381390526427553917/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427343255423820820010427995156625901079081722892091773944244613324837934098521927229300078877077591754266086359166205940085707262484547615308993183847581505984489767169910798716538346854014917646238525357675171675316455990272667963995473350877315 (-1531586588934316657122231/393700000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317815402736416234091655977141737721978615425296958047248165540554800558704355047762701727163770868377319843333864584851748353539917108052152571258452921088308184290316741704218092894463211589573797724287753718945193817509384279013911116345307419 (-378897638027528370814617/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098738101107324605420204578106146541256767151820880816568293827295330865760959525486477165791999274257529805759845993918462929331152593256350453232134578908332647266461533652061988713925718405413113898531100549106649177876918775567716823305642258 (-1526931829800133553566989/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2756416539888600081948069468313060670946018463815436952961858522536736418396790972411777830163558757809535783739691105073454963845346669673554367346281847674947003510482428110221352170190047561766169318871582185532504031937058605541159846758867075 (-752343732825949271754129/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3306735741395176210428205564997702625010721309141246474483402129655347679491746559280494127151795940376984618999563508418527251290345976652630380207042213200974900574130693036591717968063562201218049326152213348160891322638697218981784812050280725 (-952133391454166212144617/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3008793931642424599668235248076025893320214044850846438609957312106783273614573983693364306402151134932753670065839837523320589574665467340292824949779388235956828440069677410573847043244897763154602800376766564905583306265427685885542752428998932 (-1539274134186263914315809/393700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287854607355192152778141904601158146475164655064130578718711890393481862125803488628713829319025131953655878556577661697142716915302889481397703324469274053618067822361114834054094589616759648783893005793797923856968224929509819850308684134551827 (-1525956178858835649839379/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2512542142836334629985884344492256864103000443082163359762310975597805646069047646449470885724934085794799613307983805080750638714176950569626167799912285667080900435937218924074023671097567533460339398335673935125492805049889204131541289846083859 (-1536704176490570088622041/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2675479269059705938102597643509492216396837536425869681133749669194979228334564159054883449914692271588686678226390726173560554394005535699752006440070406026783889709293473017737470771375945076631734347855363310614432201906714591153727659913396355 (-1509228536069733050783097/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2508333974555902860011123750410720247143958086721385003954976194988462660859356477197050936990857885546571024522328506739084277042952628397350924210547046803176373732136007238641090538208512630831738117164184036252024092361478974180621151396040832 (-1926249672085361841844539/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2494134802478125028194757845592345101814799019314939260466554045607046779845941185121709365294774824124652066066149869303249389912313206090769867792917665496874309674545526953635818178022618235613261641801224046383326668992798816991574654410359070 (-1925478361630556746407753/492125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130584173381719940558999837794963308428729195753333501467986466240188291360813423709988293571267718578544366132564973607825513134193238833780966086114176712904028064448358079664225871491967736734142400992778370838485604369689090515692771313738005 (-7622136656477272170065517/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343052624508472695392192504375793324375296610693903111686600898439690382144128944542130326984120447898239275923153631575958712703181953938681190694833669025563244751961022888082657274740999262069525550668608903268296105690952324270221476269347093 (-3832783400346594230143287/984250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330388699310621017547661394736055649427368089212479240849611059042458192170228987982014166003545312650115205936033745625966640936989620254926984821193046642593944591533990509402788097050294862995721580259852245813932894685061597161226773169127711 (-1533739992119174545439211/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267678784544111684744780675472393997771940440379647927109327291015780195327752510394496806328348769220283997030994406892516670040333723333969666231470056021759667185113773519220872377546298503628022360791214005416041277744865334917101396995715360 (-7639811942918484036755697/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1560917218408896304435229775795710167331669998886226659327477273998794884428385483073757675268028528487899153907477758384917055965768877305408390873984112445382020335676947294843064375158541039806071777408779736974468651549024336706924158743781665 (-1919382023574886300479393/492125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2810214731506359278057137005741612284667320353576342820898645461080489792868105744153337988248698827883330755200847154450890920450319787711618318062614307710653670189228626760043666072122153440075275622536044009044574358747744945066303507485687938 (-3821676144682850389540233/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793050309969046666394846553189318898523059676864942373889847650234313501553420671959105735847792377971360416332793124522169249544572239049603944337745611061302976708176469688872210835783809021742733342976136027061570037088503407616983136535265571 (-7705438731407066742324987/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2550117628371387649439609469501269244340690449456712342479998879771898137113177903881507689246838762460877402669810296836495823116058524977037882308218862252341772631865641239603595001248173430438068200558326583989517985036154660643918339699773728 (-3828039936656330611986363/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387445098226339441865671882507326163563366802502254321352241182252596115872044598689440352110591051556629439871055712859815673393041005261401752266919423164498666584514814042899824098831225191355604216514361837833290006819365118425264856920314144 (-153192509118944298183543/39370000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1835082086852841947013224685266064782572157082332285402828788951016190270523381619342148546782735995396026337491198626630635323611346271660841938464296585730994365627524504839701647333001945961160104842593014226648698577183478995977905854513680673 (-3829476422450234421455841/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 970247100594237906046829717503720089140596950759983402348903149411664305987964856230763307394483444237483186290158479794026787277082286489062448617913167781174206909003889921344418296625617000146141332910584492368436492517254272968579788660019489 (-7620405829950688414464987/1968500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2425915128223272183778513746045046703441353831443603458969336410069379143095767560902306081125107264163770015910549187608724866617986496061948417369045193196234818830516860616425186073643965306497153004424559913362988809362229943606662576749609248 (-3822162619377834676084233/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923658115200158869508515336765683740732559939936220761090964712933459839136024846798283641689765585980037743339302598489044819316910927451928027024008783106627264655859277755355495815534709087330110944459167432239822276033519752805518987135009056 (-7643545837070655742965129/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2053518373500709899303331123673331101871887890829110952792185153809098327240921527596497799449837381343411648000218750513124761058071937851387985807721890528316194662999784100467846295210487032610156542522672732671753703373050350333426138451718433 (-3829476678415238421449073/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1196173547017014929981478237100733752394081099727262623742876064016301816020342308007355492411921284949186372236758337426889965300346794260666537386385178047196074204428915607496932126924589351233332243188116081063112622836686805052272183152328993 (-475642401062209550154159/123031250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 976466560821849615570611933469034977037457454992465100148184187225943258671397299763767405402045966568141635589197515874397338046412946283050550526233678650563982170635351449066676465058459123574472612608148100114506215048936972639479727288312099 (-3852248778428505576504621/984250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3321439077876715087869728306282536452346174321572598524125171590269133941165107470077714289234342678629142501358105747805549198276598712714769645602673169749809361398320447781809243792073694773253339786809729048320683810190669074745560530625200399 (-481589309953401558945207/123031250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251885019327345632424823979283180493579298873895922704800998468601726755423831939481463261207581930171834340481165766422275729552863424583330058554431036560600541351118010377028758732618345098727407208126551981090915011431978576170358335777075487 (-3792035314843018958789277/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2868437463263510681788822756093335078409648429794496454348161924068451885708506928400846839176839179060885507948376602875736196830619384812832730220771108897952095930359776260084813765409058824984305571945924024715281427254452165360891987756904735 (-477381002290569146362869/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2565028871459189685466523276850739300865836894936374813590625831883412451686725873440996711998437277940741279944251458286332071236937877261641800836010033791691672157365217491249399353680025618213222971927813650971784368480528473297648602439971107 (-1909589908767585007675653/492125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2583896851798827186247603516612605296318159227741019960508507386567331646057638377884640066238552603039025338168231439596429747284134067888186047457939945176888600437441752578315711265351954501167305543944045448941678311865069103817685068338823455 (-1913794321891566233302803/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1967512317731709032098959373568482487942786143932712872854089487265958324734058451308393325303125640964107973721261696878212047350228377399271145363720602966579662367387433586901580665184352157106698215357805333861518117689363275669164000172015746 (-3831755930005895874845877/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2715055445440868036767598401208963482798071974045176328007729526760270561710644803988035337809094030982634743369612938870440768757606446156678100294636278901145593634945932001804188681064213213869926913158065637956559763369365251375467770527670559 (-61764592340144802790923/15875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1832291939563583729342163741913177325170623929528561107539551798935563796559371174662435929950457417983413137010027910158525413217904812217578331754458706919123421088343365228707574497503461769097358004424092301357930279254162623629613465762648351 (-7676413149312318116900403/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1366651832906933337310297926488559145119276694689486477921386910146381872983058048010839517762029861647188140644149849384656393327396406176272723602778829380158824381474026582219381575666352070331450441352701416760908371367721919455003465659539747 (-1534069073884209937355781/393700000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3122833440105301285149380080955979326651483356912133216548811186887764368873824790181332294285501229787765819092510068041524369870231295171634954873740655327788825506706200331820998809288650046121792469706146419201976216755982607281905008139391244 (-1541614935764299039346181/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2495990307728730557253749267148911312168246930081495875654979528249064014649947112972216945462880497712248864186064361670518699360156102839541877946003981536327184084764181417208722106789771895040592548576144515909234744109380902574630853109436684 (-60360440644129245242361/15748000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2524519433526738447458676959898369704453358973327689337611701918675084678440559463274441409722505044329118942979567667227679386834534534538755503704731807277990802305021266711059908631096660371079472420913652605559468087651575397769008443815735427 (-1509591510720828836057871/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2918338356726839332972784996463719891646140962445490145649530135428515734405536090860919959756562284199452298765573495045449215033601503938221099024166892158429631962389151474660605498425149547664817068890041173792494325840513930851061523957764388 (-760166742923328498555543/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2219191313114483518807843451372920274456646888265316765401677529734425036180083567873343298638311904664299600644428166727589607762004787738176759555449682632621919351009936493510335301589607297195601854210623462162850686281791664875866053482729765 (-7694563928426712119843919/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2485799680249299452697539666236701828355419676119866779002654304367071478350843633557702920360054868247084273472579337470840610060357723650701012514359421659676581296242693665464544667207777434145747854692356083931740558213863695506496084530254095 (-3812903831744525452906419/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2080592647946574979157867195539122362628443488238443592709225750015576554088462725571270075397381977388220711658976291195217388873664868033766409718953176750017271177007392593375011527518089908393296476946908588117303388082322580329637450330231055 (-307514206399355982316179/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2152273751006170756567218865320803175477730662057639682797088513996705779706640577894856227403574647822920711396491009266129950634668304842885297821676040068990240919756816070477528270617061735205670688859513122566741399412112649776589208329736463 (-47998968963099802638327/12303125000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2363039554973196612173292411783503755173292817573425353052944715258972888105666296567980184397266582604623412582884141280897832790006457285909778977942981962481394444715494240543668917805406275032706367412455103691936365716389047122932998695305508 (-7590630066218493513612207/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1615753119772772207187012837564903636422037578409415968868878233309854997896460763828384927452200782955722686646044035061459541379758722213747985153855301144789228726836138127620105362963528957525735377279440367383212942216335831396799254289142053 (-3837566798858518651994697/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1451943160878909717868876412477173633708964566789220532066029102186282224215113510023695097664683105147355446943599384797844700971243862938491193494853361297084987426285918338375230355467081266925142066026959712679922875319120927790979496815448335 (-3732454063466301576719679/984250000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤469) (j : Fin n) :
    Fin 469 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough469 : ∀ j : Fin 21,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h469 : j.val<469
  · let offset : Fin 21 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough469 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400607788111944877859694506758688958932330806615732222565399251203913123400033047513894750297738399588701776539595330895259767096246496871941014846012999811317121179781885699065627730558538273226269428603712716131078762148919977563979718142284032 (-1542008109518800276751469/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383705517589574895673518765255866516877196934271843340026948404666633767489959431879008249740085662112414972816010003392255433150497513449691845759479775834892503533782281271228714192835674007411549492020864053967238455693001541216538492798587136 (-1534343783938523539337871/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395742247377384072546114330442959387716014993275131932450382452492744361583915244562745321858375095575441614890160076294200180697800635025317914092157509448279453648828634207417955808604986040451013438766501415580724840659273361555777773739004160 (-38495045281865275652511/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379661913821592536830725156576235303234780925318422406384170305677908030504955577022350730234434816100189841489708400235951697974512310328566434498067752799007958410252422657161970817786190463059906766375948407819749943366693133680615918142050560 (-766255083631697210099763/196850000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400607788111944877859694506758688958932330806615732222565399251203913123400033047513894750297738399588701776539595330895259767096246496871941014846012999811317121179781885863973769767901390516659870480198321042350562873054233888237532862758936704 (-385502027855831903181153/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383705517589574895673518765255866516877196934271843340026948404666633767489959431879008249740085662112414972816010003392255433150497513449691845759479775835635211972278460383126669385044337966048458078882019499530525573156503921438316998652211328 (-1534343786140795302029631/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395742247377384072546114330442959387716014993275131932450382452492744361583915244562745321858375095575441614890160076294200180697800635025317914092157509448279453648828634379169986462194030489478843653488365023594119416431521289037291502264152192 (-153980181066390283960587/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379671290716888800889311466140041618352702110551482331508240302960986365677351832716059005846527024452984607150568503490289716710012245488913836573489346859593434299082429112665088122790444121480622763607050651095797293924489171775813622113587457 (-306502895168471858611023/78740000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 469 38 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 3355742391610420288213047668237032851933667536311711220026721360450601309478814107862935766033757386979614315897625410454147523342571830049078765481950850024775089661530208360851407415502492315821886234217058300021428016409765331109584986335412482 (-951039918601450086707469/246062500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 3380378699326195769396527381945823344995768672522065405125036733785379659363005323658882659330677527104516726574810769144315176263674122265431861989958579163484854414712472988965914439829886038740592252293448348715061951081462559116308549769273602 (-383208809289070088416293/98425000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 469 38 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3397244660426223861250591843195397080260164175242280448589502585599518277370504437884126888098169707449880535565160281028660495175014894330766121403826669204514047404305089878580085674287419042398880627725509171918961442804452618677997460330061954 (-1540483127902248655210701/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3392036576497105087000060863556209518526043888668813480307344752105063793373947440001546970451946990069223345080627199961751140444582743022325798269174730460102898507315442032395466966855983445088926351123763240102700652880289413372209777585569922 (-38453037615193119114441/9842500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334173266346045306793894490812071796209078505899504002616328530341036949329263622384123055147705990760387458653427918339392948275946552973874541927789261316274717749539740071292670124568607971308803898975850930965627888661508447221987775636656388 (-1511883347408292459300639/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356036695888065396703196029561341088260640230364759823733242715212846817665836383040939298355710844119928396523491086972664785104158133012198944168783397850481301337106362357968086145866574253455826006398663592037499289542714034990638301098627332 (-1521797347658325129942387/393700000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 3328345291497050710536487956049697570869228999179847941563332314238818219020455805256638390998781273184168107924061312726654052404697092645415574074155379683544420097382882497976746033645787437026331961899211785276322522906541884737012086725648514 (-1509240662699823950344089/393700000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 3393178265593284970840023596781007744576981584048756723188790855511868318939739232464838141684115755651727175161287141725404112113938341119455188603917076511167120634522087211700649671118974137497990850317021098202094216250802667981923785053393159 (-192329902712960679069429/49212500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 469 38 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 469 38 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400787147281416480292494247556304176664553821720555455060093778317824890759967537497048571528311243959030400841627779385552979529305863764904789591669849748724731327983353036871993794367130465421295107388836337900916525423397313840732745306296583 (-1542089484167585109257361/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3336491234863274703345294966255444866404476910993650747267859909033893992830846101583191181440739295621588278081057480436852593826204268255590771418741527958641822400759687122558579130413521067759414549409610187804141199388007531143088632350023809 (-756467208047529554582643/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393319856712257856010631368733044561985537839168926318542419480746697182183654374908189662562257944805007731215993371999393777695309170401577681501183147328974674963030019632588810952552117311063986608231063049261358141167222632085273715462680842 (-3848747548152230075681721/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2801067257581703166601819684620474587513654493994900746182306341511799881859192225052999856375816759488442020464684584980514374128122820856792665419991455257119133880524145263667455777903969912681533824872794820906123998914138657262600063263293570 (-153593377342025252351889/39370000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 469 38 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3294109022564713948839581775715935483532743275498634087834351338076167804818387002532965144664431049460892986510866147641773820777653978193080483430276341897670789635610658545746632220995331655162811030243103970032323793099622588649200627195924743 (-149371616505927843322311/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394200789978408199613822327151628310028715669228965025133001603190880715376661754203075711152808470244316146268521887743956534438687875547402190050189959913399487994306049446374659363436894896880228197905809987732825162553286834982640735910945031 (-7695514422117562493152827/1968500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 3388673188342070446672226359708323139868273776295698441797085548927974926661335809243777049766533509655894538718276087641283633863215153048385176220341957530029357613111525061030531888915177233175642208659159100864134616793292255864089716219007239 (-1536596359544315651897769/393700000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 469 38 4 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 469 38 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395568358063501663496070105353255920154105110570541386375994863365147217927567842848966613929021101164267447595716436689662551820242543684280126077024554709864979880000872450730201508532968684991160324216672519067600051136139736296425075254055176 (-1539723031509060273750771/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355684984173662418229018799033394631493524930049504599494689922342332562029699131212859732673810189521862005217167723278857407871187871868256842566252073159460691645398900703997197853389104052998577733891894498939038865958192850541964559760576780 (-951023651344543809959259/246062500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352534138978675656675388869122237950003314878093278762288374360743403602698982620678737401043012896443316668101698452961063668868184619187150210940526920124462469955803465413817208168944315428338289851289046986714485870567733660142601266537255183 (-38005227048957304784673/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400847940819254305068562025145235834299524723345837299470323688311628964606015746894301076764337140531693637031710993727261542614264161614760590719053024312874549999220767046597586255377809544625604013439396660654270086926412649570638467108696335 (-7710585108816130371425301/1968500000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 469 38 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3330527711783387384059536449027168483051744665713399846299268755970904965857914495084164854260501799020028428052672030128089572947742291627391839453952410748872820448406498071212473268439433962509728282254225225315412799301583847435546297368137996 (-3775575674743496284992093/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229364764316754788702717888607995998161214700361079314905252509276614893218611711114580420529013826031138337760583017545399936961301647590317507518344463805844261555751588809136222612241886786133587910303443847690451528497814612625229312523182351 (-1907805304700157191666211/492125000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3381762833259645527839067890937305149548954100491850547976775545127974426918384728090893604684735811040805487578785965092841773542133638749032525715641020099315235901534826289544143059254276367054943946750896028706509445697490997764630171716505872 (-306692566746880075193373/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214082352456810197402892664491041191367661721986319330023837019922298238189620701837922555705909591936244457007163630206352783351612472366055816061610927683108650017212065426531495441038255736610694461357091684873577080076469077542475926751236370 (-48133949096912029977549/12303125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264183338446988679309122306536197275976460352344452848027187809862117985808055889913821748861747446678490940821006676152602862437849630261261514275272428344003655608067511307841609074391391183144475521472397015267211892694616580791237699734646915 (-38551841653593210023079/9842500000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3380893204361713835087131672788378555906831474162008496009535777208098412934862243314322126777248794395065395846887272856730203471176639122878677946740715988548535452365621046949991041039504901137104106542853012932813949957502170912486976214114580 (-1533068556746850910326507/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217724625106113558397317746188043264368949837967779725768461540122638425450313939919605828188249152680835447312985206379438404371024039623553690110248684655328052821683500117708707214233869927112947551251620442791843660779018672308552542607462679 (-152501781958757612741127/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443326616254090188171947652387025172756712071487260497048464194405728218735374805867936538725512544802135171835318121850389450752756679874553018530463355041629756205771263074722202097989325187710182615288334952731044925429550714454645475530854681 (-3830176389090712328034039/984250000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154065508066312196652219094703544885460478643225763623966572206330974335759839551688383087442805156354106986063391227500283334502257407809495439440701605783233660218097294734205958956891513127577537603736020996011618765706015700384111826800304259 (-383662757774299347049953/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2104269386710367865900675763850650727615214046637206672055463978833706817259245080686851671375789102246684536905732651642665854421288465419392000160855230161107331047663325653634049436977018149182933291467543459374601586151473904235969153629954179 (-481326963280850856921789/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846416371645856118761622340171386138594951004966986204071915554924023683113758112491346234370516922299305653650361210251513740425804190193552863012613433842999552692672487128870609089188494248750295840198357899028040374070146232673078161359597699 (-1527618115441586810661051/393700000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 469 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3168887227850966377692061953131619852642618230123513657045113864652511323423271971003067851870693756263973420788264998332960697695101341322621281795948611392520509081758183499527953657148932267798179278088117723196143836465532105176329583883944215 (-7622922178944013258822863/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162102925218862749584913163441308980559258597356506403604811120763287248720226558205808714031862384308939760130137855227043603278510968640912891612574071402408548985775287059288234086641703647108884170351211221124873466449016852985819189144781084 (-3830538357287399888015193/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2215289795357170269940482990404249973268534764669518967965853628710537261153936030484909695968695001519081884539088847268288116170384401987926402005782356753660080282504278987685137756661518423031290778661237158278403506270409867769667879966798105 (-7639343066642831082911613/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1389484442718614230394331138415454950160582059160012958037779770427916330142541902589605512095943783130582238204798747952431362532024471284795266755712203814249718055965104737497061472449395948002341457430241632315281946582803745581972838620840222 (-3807636671996454413052933/984250000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2891209644194393284565588552577859051621841867797445040774669594754382541878411764793645258861614691869727911078896969640979528307586542333338826981417801214930416205380163097286107516846116380430491258880227395782229308982013607583651463434207363 (-7634980381390526427553917/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427343255423820820010427995156625901079081722892091773944244613324837934098521927229300078877077591754266086359166205940085707262484547615308993183847581505984489767169910798716538346854014917646238525357675171675316455990272667963995473350877315 (-1531586588934316657122231/393700000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 469 38 4 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree25 packedTree28

private theorem packedTree29OK : packedTree29.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 469 38 4 :=
  .split 2 false packedTree24 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317815402736416234091655977141737721978615425296958047248165540554800558704355047762701727163770868377319843333864584851748353539917108052152571258452921088308184290316741704218092894463211589573797724287753718945193817509384279013911116345307419 (-378897638027528370814617/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098738101107324605420204578106146541256767151820880816568293827295330865760959525486477165791999274257529805759845993918462929331152593256350453232134578908332647266461533652061988713925718405413113898531100549106649177876918775567716823305642258 (-1526931829800133553566989/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2756416539888600081948069468313060670946018463815436952961858522536736418396790972411777830163558757809535783739691105073454963845346669673554367346281847674947003510482428110221352170190047561766169318871582185532504031937058605541159846758867075 (-752343732825949271754129/196850000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3306735741395176210428205564997702625010721309141246474483402129655347679491746559280494127151795940376984618999563508418527251290345976652630380207042213200974900574130693036591717968063562201218049326152213348160891322638697218981784812050280725 (-952133391454166212144617/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3008793931642424599668235248076025893320214044850846438609957312106783273614573983693364306402151134932753670065839837523320589574665467340292824949779388235956828440069677410573847043244897763154602800376766564905583306265427685885542752428998932 (-1539274134186263914315809/393700000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287854607355192152778141904601158146475164655064130578718711890393481862125803488628713829319025131953655878556577661697142716915302889481397703324469274053618067822361114834054094589616759648783893005793797923856968224929509819850308684134551827 (-1525956178858835649839379/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2512542142836334629985884344492256864103000443082163359762310975597805646069047646449470885724934085794799613307983805080750638714176950569626167799912285667080900435937218924074023671097567533460339398335673935125492805049889204131541289846083859 (-1536704176490570088622041/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2675479269059705938102597643509492216396837536425869681133749669194979228334564159054883449914692271588686678226390726173560554394005535699752006440070406026783889709293473017737470771375945076631734347855363310614432201906714591153727659913396355 (-1509228536069733050783097/393700000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2508333974555902860011123750410720247143958086721385003954976194988462660859356477197050936990857885546571024522328506739084277042952628397350924210547046803176373732136007238641090538208512630831738117164184036252024092361478974180621151396040832 (-1926249672085361841844539/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2494134802478125028194757845592345101814799019314939260466554045607046779845941185121709365294774824124652066066149869303249389912313206090769867792917665496874309674545526953635818178022618235613261641801224046383326668992798816991574654410359070 (-1925478361630556746407753/492125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130584173381719940558999837794963308428729195753333501467986466240188291360813423709988293571267718578544366132564973607825513134193238833780966086114176712904028064448358079664225871491967736734142400992778370838485604369689090515692771313738005 (-7622136656477272170065517/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343052624508472695392192504375793324375296610693903111686600898439690382144128944542130326984120447898239275923153631575958712703181953938681190694833669025563244751961022888082657274740999262069525550668608903268296105690952324270221476269347093 (-3832783400346594230143287/984250000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 469 38 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree30 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 469 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3330388699310621017547661394736055649427368089212479240849611059042458192170228987982014166003545312650115205936033745625966640936989620254926984821193046642593944591533990509402788097050294862995721580259852245813932894685061597161226773169127711 (-1533739992119174545439211/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267678784544111684744780675472393997771940440379647927109327291015780195327752510394496806328348769220283997030994406892516670040333723333969666231470056021759667185113773519220872377546298503628022360791214005416041277744865334917101396995715360 (-7639811942918484036755697/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1560917218408896304435229775795710167331669998886226659327477273998794884428385483073757675268028528487899153907477758384917055965768877305408390873984112445382020335676947294843064375158541039806071777408779736974468651549024336706924158743781665 (-1919382023574886300479393/492125000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2810214731506359278057137005741612284667320353576342820898645461080489792868105744153337988248698827883330755200847154450890920450319787711618318062614307710653670189228626760043666072122153440075275622536044009044574358747744945066303507485687938 (-3821676144682850389540233/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793050309969046666394846553189318898523059676864942373889847650234313501553420671959105735847792377971360416332793124522169249544572239049603944337745611061302976708176469688872210835783809021742733342976136027061570037088503407616983136535265571 (-7705438731407066742324987/1968500000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 469 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2550117628371387649439609469501269244340690449456712342479998879771898137113177903881507689246838762460877402669810296836495823116058524977037882308218862252341772631865641239603595001248173430438068200558326583989517985036154660643918339699773728 (-3828039936656330611986363/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387445098226339441865671882507326163563366802502254321352241182252596115872044598689440352110591051556629439871055712859815673393041005261401752266919423164498666584514814042899824098831225191355604216514361837833290006819365118425264856920314144 (-153192509118944298183543/39370000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1835082086852841947013224685266064782572157082332285402828788951016190270523381619342148546782735995396026337491198626630635323611346271660841938464296585730994365627524504839701647333001945961160104842593014226648698577183478995977905854513680673 (-3829476422450234421455841/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 970247100594237906046829717503720089140596950759983402348903149411664305987964856230763307394483444237483186290158479794026787277082286489062448617913167781174206909003889921344418296625617000146141332910584492368436492517254272968579788660019489 (-7620405829950688414464987/1968500000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 469 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2425915128223272183778513746045046703441353831443603458969336410069379143095767560902306081125107264163770015910549187608724866617986496061948417369045193196234818830516860616425186073643965306497153004424559913362988809362229943606662576749609248 (-3822162619377834676084233/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923658115200158869508515336765683740732559939936220761090964712933459839136024846798283641689765585980037743339302598489044819316910927451928027024008783106627264655859277755355495815534709087330110944459167432239822276033519752805518987135009056 (-7643545837070655742965129/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2053518373500709899303331123673331101871887890829110952792185153809098327240921527596497799449837381343411648000218750513124761058071937851387985807721890528316194662999784100467846295210487032610156542522672732671753703373050350333426138451718433 (-3829476678415238421449073/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1196173547017014929981478237100733752394081099727262623742876064016301816020342308007355492411921284949186372236758337426889965300346794260666537386385178047196074204428915607496932126924589351233332243188116081063112622836686805052272183152328993 (-475642401062209550154159/123031250000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 469 38 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 976466560821849615570611933469034977037457454992465100148184187225943258671397299763767405402045966568141635589197515874397338046412946283050550526233678650563982170635351449066676465058459123574472612608148100114506215048936972639479727288312099 (-3852248778428505576504621/984250000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 469 38 4 :=
  .split 2 false packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3321439077876715087869728306282536452346174321572598524125171590269133941165107470077714289234342678629142501358105747805549198276598712714769645602673169749809361398320447781809243792073694773253339786809729048320683810190669074745560530625200399 (-481589309953401558945207/123031250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251885019327345632424823979283180493579298873895922704800998468601726755423831939481463261207581930171834340481165766422275729552863424583330058554431036560600541351118010377028758732618345098727407208126551981090915011431978576170358335777075487 (-3792035314843018958789277/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2868437463263510681788822756093335078409648429794496454348161924068451885708506928400846839176839179060885507948376602875736196830619384812832730220771108897952095930359776260084813765409058824984305571945924024715281427254452165360891987756904735 (-477381002290569146362869/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2565028871459189685466523276850739300865836894936374813590625831883412451686725873440996711998437277940741279944251458286332071236937877261641800836010033791691672157365217491249399353680025618213222971927813650971784368480528473297648602439971107 (-1909589908767585007675653/492125000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 469 38 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2583896851798827186247603516612605296318159227741019960508507386567331646057638377884640066238552603039025338168231439596429747284134067888186047457939945176888600437441752578315711265351954501167305543944045448941678311865069103817685068338823455 (-1913794321891566233302803/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1967512317731709032098959373568482487942786143932712872854089487265958324734058451308393325303125640964107973721261696878212047350228377399271145363720602966579662367387433586901580665184352157106698215357805333861518117689363275669164000172015746 (-3831755930005895874845877/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2715055445440868036767598401208963482798071974045176328007729526760270561710644803988035337809094030982634743369612938870440768757606446156678100294636278901145593634945932001804188681064213213869926913158065637956559763369365251375467770527670559 (-61764592340144802790923/15875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1832291939563583729342163741913177325170623929528561107539551798935563796559371174662435929950457417983413137010027910158525413217904812217578331754458706919123421088343365228707574497503461769097358004424092301357930279254162623629613465762648351 (-7676413149312318116900403/1968500000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 469 38 4 :=
  .leaf (decodeClippedLeaf 16 1366651832906933337310297926488559145119276694689486477921386910146381872983058048010839517762029861647188140644149849384656393327396406176272723602778829380158824381474026582219381575666352070331450441352701416760908371367721919455003465659539747 (-1534069073884209937355781/393700000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 469 38 4 :=
  .split 2 false packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree47 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree38 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 469 38 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3122833440105301285149380080955979326651483356912133216548811186887764368873824790181332294285501229787765819092510068041524369870231295171634954873740655327788825506706200331820998809288650046121792469706146419201976216755982607281905008139391244 (-1541614935764299039346181/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2495990307728730557253749267148911312168246930081495875654979528249064014649947112972216945462880497712248864186064361670518699360156102839541877946003981536327184084764181417208722106789771895040592548576144515909234744109380902574630853109436684 (-60360440644129245242361/15748000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2524519433526738447458676959898369704453358973327689337611701918675084678440559463274441409722505044329118942979567667227679386834534534538755503704731807277990802305021266711059908631096660371079472420913652605559468087651575397769008443815735427 (-1509591510720828836057871/393700000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 469 38 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2918338356726839332972784996463719891646140962445490145649530135428515734405536090860919959756562284199452298765573495045449215033601503938221099024166892158429631962389151474660605498425149547664817068890041173792494325840513930851061523957764388 (-760166742923328498555543/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2219191313114483518807843451372920274456646888265316765401677529734425036180083567873343298638311904664299600644428166727589607762004787738176759555449682632621919351009936493510335301589607297195601854210623462162850686281791664875866053482729765 (-7694563928426712119843919/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2485799680249299452697539666236701828355419676119866779002654304367071478350843633557702920360054868247084273472579337470840610060357723650701012514359421659676581296242693665464544667207777434145747854692356083931740558213863695506496084530254095 (-3812903831744525452906419/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2080592647946574979157867195539122362628443488238443592709225750015576554088462725571270075397381977388220711658976291195217388873664868033766409718953176750017271177007392593375011527518089908393296476946908588117303388082322580329637450330231055 (-307514206399355982316179/78740000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 469 38 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2152273751006170756567218865320803175477730662057639682797088513996705779706640577894856227403574647822920711396491009266129950634668304842885297821676040068990240919756816070477528270617061735205670688859513122566741399412112649776589208329736463 (-47998968963099802638327/12303125000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2363039554973196612173292411783503755173292817573425353052944715258972888105666296567980184397266582604623412582884141280897832790006457285909778977942981962481394444715494240543668917805406275032706367412455103691936365716389047122932998695305508 (-7590630066218493513612207/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1615753119772772207187012837564903636422037578409415968868878233309854997896460763828384927452200782955722686646044035061459541379758722213747985153855301144789228726836138127620105362963528957525735377279440367383212942216335831396799254289142053 (-3837566798858518651994697/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1451943160878909717868876412477173633708964566789220532066029102186282224215113510023695097664683105147355446943599384797844700971243862938491193494853361297084987426285918338375230355467081266925142066026959712679922875319120927790979496815448335 (-3732454063466301576719679/984250000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 469 38 4 :=
  .split 2 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 469 38 4 :=
  .split 0 true packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 469 38 4 :=
  .split 1 true packedTree54 packedTree59

private theorem packedTree60OK : packedTree60.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 469 38 4 :=
  .split 1 false packedTree21 packedTree60

private theorem packedTree61OK : packedTree61.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 469 38 4 :=
  .split 0 false packedTree18 packedTree61

private theorem packedTree62OK : packedTree62.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree61OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree62 from rfl]
  exact packedTree62OK

private theorem numeric310Signed323TailsG0S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG0S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG0S3Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 0≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG0S3Grouped4Support16

#print axioms solution
