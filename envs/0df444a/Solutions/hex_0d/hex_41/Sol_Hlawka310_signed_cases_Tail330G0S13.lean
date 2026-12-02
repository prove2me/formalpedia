-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T23:03:02.843338+00:00
-- url     : https://prove2.me/submissions/4a884591-297d-4f6d-8fa7-7bfdc1723fb0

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

private def gridExponents310SharedP101803D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228694025422, 10228694025425), (10459006738314, 10459006738317), (10690924809169, 10690924809172),
  (10924435216263, 10924435216266), (11159525234109, 11159525234112), (11396182422505, 11396182422508), (11634394616144, 11634394616147),
  (11874149914734, 11874149914737), (12115436673620, 12115436673623), (12358243494848, 12358243494851), (12602559218669, 12602559218672),
  (12848372915436, 12848372915439), (13095673877890, 13095673877893), (13344451613792, 13344451613795), (13594695838900, 13594695838903),
  (13846396470253, 13846396470256), (14099543619760, 14099543619763), (14354127588064, 14354127588067), (14610138858681, 14610138858684),
  (14867568092379, 14867568092382), (15126406121799, 15126406121802), (15386643946309, 15386643946312), (15648272727052, 15648272727055),
  (15911283782217, 15911283782220), (16175668582485, 16175668582488), (16441418746665, 16441418746668), (16708526037500, 16708526037503),
  (16976982357633, 16976982357636), (17246779745740, 17246779745743), (17517910372793, 17517910372796), (17790366538481, 17790366538484),
  (18064140667757, 18064140667760), (18339225307510, 18339225307513), (18615613123364, 18615613123367), (18893296896594, 18893296896597),
  (19172269521146, 19172269521149), (19452524000768, 19452524000771), (19734053446240, 19734053446243), (20016851072703, 20016851072706),
  (20300910197075, 20300910197078), (20586224235559, 20586224235562), (20872786701236, 20872786701239), (21160591201734, 21160591201737),
  (21449631436982, 21449631436985), (21739901197027, 21739901197030), (22031394359931, 22031394359934), (22324104889737, 22324104889740),
  (22618026834488, 22618026834491), (22913154324324, 22913154324327), (23209481569627, 23209481569630), (23507002859231, 23507002859234),
  (23805712558685, 23805712558688), (24105605108565, 24105605108568), (24406675022844, 24406675022847), (24708916887310, 24708916887313),
  (25012325358022, 25012325358025), (25316895159827, 25316895159830), (25622621084907, 25622621084910), (25929497991376, 25929497991379),
  (26237520801913, 26237520801916), (26546684502438, 26546684502441), (26856984140822, 26856984140825), (27168414825638, 27168414825641),
  (27480971724941, 27480971724944)
]

private def supportGrid310SharedP101803D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101803D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP101803D32000N64 : supportGrid310SharedP101803D32000N64.Valid (101803/69803:ℚ) (101803/69803:ℚ) := by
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

private def supportWords : Array ℕ := #[969116284329946412945331934968469013691045969563833262702254887688364023767491202159760310684751689155732807656389225577242541727692036689448055610718377160417393789125553033225836718320135136843671435968953013034200368682432275652541024130949147374962310918741127103695634370452033932413557050381058699972317696137526578455562056993648166309739023840179363187142098991401680206444451741717260835993913103393541503,
  797394429940257089942235581274893941630135141854251543595479685897638060706736752811221470941813762165894967277551023725620359641554494013011804510714321550021784107959021813677569464828024060210657436365792058661129561384953449089711187850829424537886019882875390850495159225870729857123710813578425532427474812907799594459378462845807729149125309160171792128345460391064396109046213472733800106534966104231929753,
  873578273972268990165474301099878202049393823883692717339310403025809099214044825052487193480879547408041606054763956167904521482172854188099986589002033187682083429920030206098886335032318227618771813196368246587980921493362545757311185739374489960199261599572672251637386263984356946154438894514708467747149132006627378513914282783063137769063560431720181780788795781232910468437757294142696232622633789345353537,
  1047183655276961875732414105785312362587751014384598229612706849630974211106202838106629696186470865915278649468919946464467087489569318383128784285893276163191615977826841614102127732511740880097698753998607441604643607645497349496637760485740248291365683769833023498629137120576056875914236951849601274372582274376363729995537832488204779833516663357362144910252103995124314540884604051543059886965720773529700318,
  939126103622394805626396785524331431303864507611978070316774852726067710063486799461176348105416221113761906154064246465984332054939080341506548536266225380774348740835312915726178855312546965009445091228915952942004083243469512963291318584790649172735132184267395620970597413013138638481029978836098734045750545627652118037691138644180278599285391699786448742327195177704654958057088818543241441844432137675341349,
  1035843198544925293090388235389782440411870539052163367402361742987049157490584701765001998631239050227090012273450504833394993302225417873634555435095546311350331242521230783194126316915547994405050081382606031569174935664404638467612161650366333635181057442080162104960894502124675397586656025311493110635030321822126482779679945318135880188990153438601657162364513630124781923460101383760143697808025123742330372,
  766671420923101306818613964963333070624617339341008377519844503556001396924569766272067468616144185227583479952239258101859703061585867989034895758070865239975927321595985619895109344623666772745275736585576278869659161327766093695057247653669346075931320103518451182047428749141388604304329122314617112828817827972968187663321828840460156033663883860667201152763661269759007716318147279967827529827768471815105491,
  549529594318690446877872484657851363926242359794135683625083282985964332883527874275479588300231969820797051855126763404810393625926087607249087516233289041919025002885095867719423051433108797979436389096405410829015529993820800598394393608674864734243025485645316308462582809520804578446840289371099155863159238416804603631466607249155764353130178490389199974880437094403137849001932810199261845538507935342822665,
  1162153066967241839001386339271547666543396398299226112803338047333924074805615688909582741556531326175091796664429161037085678589778204405128387344990532523766101006649940293833742993783361045617836015882771132925223261989937048375383287373767310124620065530547292787606411434254535669865621394183672546478632971068035575637755908850149498475252413597862903403654717127864839479943757927382461353209718853261917959,
  829155973620744174160130641507254515842426794610741922651037299243722803139103562981242356272178568391421697713608500621637554685962862576367378380211630419366872681379221428022735620280923832702121222407612691426015263884874078889765565824219654197825486584029682175754882167172698437788091877865525250290916354098712180897122520642672591846625502647548408291377806205586705649644825752506575458373515175273876843,
  871892739969959441729996870387156732074823001116486462610103750010207385371229034539482899831505782523708959662640638397292974039035148303438508064093910846512980659879274556826030488032945088473617086090629483856326765238521212712435443194997637432944581716938483322527708654270932853447313741187211224295288337316752498469529810872285099940366230061957769086988790436615769336463418183243328156819510952180861178,
  671743657172116781655536958246676896754746055019872203241478208031976573174397464342350623437788743725582121431253430970631582506653723348615107772702891209363698206427032896154683700353042172293971086703950588609315725268273208020360616442378640595217416120699256331396770214349724577124017803131057386797839309879080245153846489606817540511778173454819650174355622972297249079892796167063469633518578429185774683,
  809420985974725415198186792827037025897889052095833507287467808216008776749427996018147222494313224463331161118466042507809114279481919684983340792978762729874144103661639082399530300026028546089846413778278052009891188982012094392866114268552348289867837063914518406636491489618893678501512433653419375257937374757998299374739479380071476034890575935577806097896859330707093737604933913436338754788253694625890545,
  778622421641859502626380260035804736844743013459774878808833355188598014454217143883344531699538967308950504706438579739557001254776077950500757785042904197587071905435340031041943105630032833852000087380130755948393467645693980235920729415929244254699939917735837778408578141467710141168183795430385473167287805165436712866393391973413301033325600954473147230854159123508466244563892153664400946054307792294751406,
  515513052169623964091081257141742605288493191519478323245395957503165194200888518891863993252114212571565118025972829736365523728360293043773632289922100626727578376735433189611185408252018479804304836330893841572658968925771226019851009888938248406199323224003133860735158981251474005606785866050891630554799151163349019857530881411059258001071145392990871756542569971576937048458036442895550270660140388845720323,
  1075548696754459776230649096889798169502793535832994372329221683893911656630276629783708232560842680135027828990909308504886131438494679779723830453660060133845160146157012347118422998598233739864964559072211609353997265984800121390912842959916520984440381847660226875192434421029247183316066194221497030504890243616108783993021391629954087129726254080917491063898091140670958235667303559711221173299270606075383951,
  1104403338918634864040724115561056026487112963758355398129059840796741154624372603946115576144740153191866096117289143050321217933678710275092289215165756908979125411709574559281073978348660308247288726501800515758703693459270777003489055840487219097077906853952372142990390650417558340368435305124532552050330736440003411221700695430449221187754257276152378891404847055368262908532156099649196579859477801226482740,
  1036991038352008066078272912702961667796300862845910183404831675682401289787870444704589193977965163850737294193849990939443145144893638571410518001985421400351398180165397272028138430915868123432918888249047552162135319535122851122183606211087898099049519577243873825704356401752422128674243728963037427686644295322038060055130399075863507386998322959512467566126550200085364440519220856436495159231445649379684219,
  1007412360367760165128018416913010127088521496432772066510554994665283977856548581726086441070615656130824020864053285753459783948759265290110932765251752386056960073488999304594847599969049469596694578063080465667592049037299431274887145268056957764202874393711287912277532875254003003552094923458991910692571323310677443271225886678899012092112860335699396134437677179322850784735717613853266911319316930321750835,
  1172153644249458629454896145944014354366663928777018091192181163574878173511403287440422347964733526162116883593647423962849908699640091504796322416470558365770966275810634215105534813268290618015318041022204413515455844776449954297142863828512546762241590670141058174305362474209199809692974878076412151003140572466086407496739663997166467571781428966738623709651441427705350501599508848260131392545028628403019189,
  846189262458502251112106175261027508495637697684477523643981248748574982267350983447934448547569250661190222728040002016111754982848540946915931909962198993745199242506019472566763303436871842679322932784643127884006704776223306252744869520130573984107972553501506153788441270027458902036596574719026569980606008960945524667166576524219973544509164802824166084032845339067779942139055440844040226533964309014512801,
  644438428644046746794266368547585337432192741452736352554373971380487303712665232149388186239411028155315624084961607863824845753153513189455929839538352340113289001671876974014689579476868401884571352988895671647485267596338552664972228798807580948017742004667967859208734361295490478154462423936527258000462885115044111394281922885386664297087059625116869718610736612646434542578967554548307591954390476766234493,
  893934137779762868341235157215554718555623464740089741718340393649183303916428937006086191170135922254391493154260508069298872923711612122203596135170645729546301810519811295619828843422208524478173875451055207870926532014754482836270223768021440088200382883938808588414848944029139109332611343546072821791000403626866606562114718984016750569659002722552672830137935099832242837355310135161745434580418263615963591,
  828700536467087098869591903769543683024121581915026416903323255479805306820948687170576805450644593065057378676267207571647267885530467314619092635097207815055825050575029817292380922699792506736041578909686018080090708835395928301258870639001538492249855289499118279273219265327011819555236142232740404685091811671973165329086957846217712730044229190007649954801435042596280417786126739549920409736128592844169964,
  1030302346622522452270084298747797074932949322278014939180587187368670440614718302719484745678591318141321500633335980877759881870557951718351610288610900586006307360580182122783456146696209447018294839715208609610357343053240070757866897889144178504502546053475188616540469873165145315447080120289342124528056726577039738016596641023177578054083447222345466966147807626092176234835010774768185845197586067503913229,
  668365770027923853542626371920760560919813881254797696200973700748531615323526586392581047026833214570500004369004804143860828999555840833006656543590077360089162904872251218300954393384749101390703025615129568846214943126260551787461647866289338212042554461896019887885231945564433972457050070142090919350873708968912644397618351634382442230185580381728624223518711677218430896924449319876898429621519114243928722,
  1110384675071414400387821738813441050540708442135867436995744473961287771270058294410207103666639716841767593211914140776579003221763163309574053449902188695268393591881766327738801320578545584356567872558149981616952703285124351590409679846715821855670002150596398967971994287980326906198491783236736939902284316765796708465584067251182107021524925941787967219937264970533343261055247114142493386705092805113514230,
  704616305861244423891540193167508084398147351141417498081932619184881177076690816662288672148029684744147550288827469550230691032541592339564210144756801346852852061739774257929856902959605376491003083441330868180100356705695067004248155893407972528908542827063624703580361780574007993926818899895365098994241310926633265927671670631598140881830533646483178644572739188893449815514891399794199279055772920139636020,
  681545668692254234841088861402939617595362440087097841940717661587375199144317501555063601440320650258996934728122742703855512058973163846693539874453619315876723336277229372316799233737192451734762247101676408206605984264099644460807958415159484660966638444230089506415805441163066120385275669488953380494616315737027131242200966543185186734467207157141580552454779491823879230502112399465992776787532633810194966,
  846717963570971244968512177930197021181441687938376641193040050418848772237330954711099532066905046831924735199835405873906795825240861391648895635645505650296751526616669011963193027309801103570468521026196305787516669470448914087031964673145915532047350727314278451606714802493248524702134681970595333205897041590476907946305041267877558601920589772396853673411909445640257024279671227652747606849772182813745735,
  1039458874555370396751385579202555158845071794244252051267850450957582533724487886383691446642088359325210897801613687552068305329390516965257652486443473150351135078100330889958547739941725783237634612746465554339815304652802963800943447659378622218660673612566319291445598451163339255606358925538141114613918355846367616922590210665861228076016786849506980988629530369309759209898678720321789908414879055037325833,
  750995591154811987811848041766073251748832464533136521337956651758901229289045018572731936358549311167443314595258988346208093068336625366699664162106174755889691824344331053491517622030739612837610641088247951853449236001118742718932452877379809958980685618510435000136614822206771404245426560190382561024025262747934871111978969821524822483231775312398253476840513221309181656439528367610066680382424216069154742,
  1098783986171216549027849171844497545893368846912579694698727979184369663217581994266532064813664655923427948269269788970297409961110462979351047499523921166390808161469716129472224783833294980055366277459845169979793766166304034060454807888636641885054433106834247231280669560318109275455100139268107451816050342417821051262406346335153045097902626786494815236384417126036759570202779102316401743560593306811107555,
  891504926523300667951117859755289826617053454226842274822386575581688174571403600135395722847005384523932832105928671069678715929543149306467829315161459618548817141836789145812228164777797061829309029041061853073818594741344699043727422542316703121475746773583476463675698451525109426813102411616717475476538759378132840821104642250572909278530837835488090903175859529731030095437478478011266106022179202065478057,
  1104059220354230170458853903786836510882359158240308088716541401059128145778365644839605980795320641896733517504024825399797801115180412584184410107269351751025767774798768929678412365223721948352702679107937718958922999726701406102626228277670978988508479156829196033629824587825391557677977796091264094026596132545546969498540587696310602178283469119850187964243909598866412181341380447623556291855744340966207031,
  1029419585994784058122020066818263689012793181772574513817166605500033513278963989699334116017876475464014829073901359433269623829459032130021016443739035920098396983685026182285252555866142570755487244169417629030234841667395888537189022377123181636563089579286121304496792988160205241615767137770840529798361142677003034883909944117165902925177013090105502211105857660684204185224509917262771229672401977151658871,
  991650707015562061528112131391430674191448412817854736083505560641684551452560547981635636858617565633416080515288616999556668792607543012926906594052606874631226872962375856365107451471062795747543304443103324908466125392718028670885322247280202115320206208326129819402020476431306700783242257080414193609212844115511118255905883167191657471123287302456009323998132850489522855756598287364471462645197133524734148,
  801068993654855039836495153774959165178945256808307946644331918134484001636115328632600655969365706769788536979576026422154826564727507939329804954759611305035447891922550828114484405034920814759170227243725896397426862539391396562444727727790702591469810637779704322243828613321810373321834836628759277107768671465085508110957620929586366760172206390418787723337194375915950581287045309709565020692130990672116645,
  1120046152801780609262491810440882953580642516863287306808781976812037530782471070287174827584688394728700260655617700252026663066872515212619870202877478194163128003903975479907529169458567050225524088953544048515265079878692892140663298672963720802446064962096404208039914903200297981219096587221249316067334927880107564340748853883347259894687557227544640032276309954720714358480792138830352311736116818028754332,
  785676082103975359475505834685587284223495781991751625624783662282176189817542554895583109526022797852769835431757547281495628221547997483301547972538834110950086985113513366904906184104842809193624657617022467978253475568681464707850744058883176005989263596426992501965648605781265583602704649231727561031419765011255640327251034824848071867032217372716299548732555374517675595755745901420433902960910907620965478,
  589399805767793829355964846754513714369916897348326691626741141275562870611108845697192518621374849432129376010238868800012686383885415032162134040332885900214952139106180385423522999796440799338499685076489770234193587287881530570511003960902547081442892439671984098984562733407984247948337338373681568421359760404480939974548129756056665104050176020458197386273590950762179398334526996965080241407069214426591702,
  466481814755103039424121443493082234147267025910505028201600745360587594502579759643853428843480467876099807075467082720025392163840925146297745249629385959739595416898173483756806583211993513973869683374577317488788621746131913620949800052840806984919746110706818683727032286601807393355053666341898132438792726310245081554055275937492365762491113849309531787607476334988519765067167108666816119353241839018037391,
  743133840817372954876048709069846239341672263768965686320276573423476306043560352993762397470024280718158073438071010769182546319007813807855187897989270679988241757356084737504013460564542834984122711325129345575230380904882912040286543729917843159764379237592931322021441593381492243694899078134379686651460083274671764641091161033032650803628117408187944339894106223732716405111158651843044059296411070586625868,
  393032576177077243985107706096640351179310029384215109121449191807418058299646942758159262182262866539977198691239144668922876384814763505083319944847747824923573057581433162666136417985778407061680679668811025169327592988741986867667069946456389120827852459968517925686142295702681409492245990392650784272673256383965678589975042460997822988246093055456611548972290007787890706703336825966847793880367439576347650,
  1002261358227304066785318356423621569040077837089738789570508037019183416823111702253794442956607445401711835319110619672299905413195829135480247296896672312558592128031099743281970794431049916396603978794040152683669923394099710050918243104989262130822465428191093302758734323411394081389681918425837813165274726025415015023883402610394709736962390946124461150325270133439047605708178149300669874571173201582349346,
  523434649210424236532663865381696989182648396989534032372168509295632426707227168359128720151682942502180380778903488224860943705360809966250665086479913263418335249544296488626893509683977954845526102113128971161646541140882251880157804934784557888577962213715767267187350998844676962494920988924747732316822851247047770272577299864098488733970144820918479475643109142677291507945985897667022835095500619235355367,
  466099015580535445930692978837305299520328177122002017709786835613931293121130636372438222503044669964357210106354595347436056065821824621954794319960811459705939805641328103241836235901557632775360975791746592743129423685631215935494979344066723340834122117448238697835646546150316396160733232741314598504390888681559150121697973373859213107062518705350940914517548216790971739134215240019892683211558423241466678,
  593522975016040336213996312372208303761169487235270590872392253405838952498737477055779772990206679179229782608578956388968409574576774861509096468416073571830102312318569237402461098612861548184215369805395328300928720765476295499371935520970092584910290586817379507880042092814380362278279454097197121035385593210589504339453353829862685406884097296287778578451874256337221335021603319498367568457211998064798087,
  855603032915063783870994190281343389140215631463420930732601576496083607985614051368300671161095606681306261295248768824474108049181803868238489950318857232117158367400320524173289983628464667684582019235850]

private def model : ClippedChartReplay 64 776 29 4 where
  core := ⟨⟨(30260368813/26247700000:ℚ),(307156657413/131238500000:ℚ),(877/1250:ℚ),(1219835070157/5000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101803D32000N64 (by decide) (101803/69803:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(153769/10000000:ℚ),(153769/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1217582244713/1250000000000:ℚ),(2977843/25000000:ℚ),(1524987/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(6724531/100000000:ℚ),(153769/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9740657969501/10000000000000:ℚ),(3335733/50000000:ℚ),(2977843/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(6724531/100000000:ℚ),(6724531/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646556593841/2000000000000:ℚ),(5258609/12500000:ℚ),(3139863/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(153769/10000000:ℚ),(6724531/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740657969501/10000000000000:ℚ),(2977843/25000000:ℚ),(3335733/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646556593841/2000000000000:ℚ),(3139863/50000000:ℚ),(5258609/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029097869713/1250000000000:ℚ),(23163301/100000000:ℚ),(5258609/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3583806238439/5000000000000:ℚ),(7401283/25000000:ℚ),(10011719/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(145429173033/250000000000:ℚ),(50488619/100000000:ℚ),(35730557/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1329105053841/2000000000000:ℚ),(10011719/25000000:ℚ),(10011719/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000020157/5000000000000:ℚ),(6724531/100000000:ℚ),(24396701/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000020157/5000000000000:ℚ),(24396701/100000000:ℚ),(24396701/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1095892752431/1250000000000:ℚ),(31381691/100000000:ℚ),(3139863/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(111938514757/156250000000:ℚ),(13189013/25000000:ℚ),(5391447/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6307404653143/10000000000000:ℚ),(50488619/100000000:ℚ),(12962901/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2604094635833/5000000000000:ℚ),(45535313/100000000:ℚ),(45535313/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232782969501/10000000000000:ℚ),(5258609/12500000:ℚ),(35789/2500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(250068855377/312500000000:ℚ),(20916149/50000000:ℚ),(2781973/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767142019501/10000000000000:ℚ),(31381691/100000000:ℚ),(35789/2500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7164064953271/10000000000000:ℚ),(13189013/25000000:ℚ),(244381/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8535216478271/10000000000000:ℚ),(7793009/25000000:ℚ),(2781973/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975349778271/10000000000000:ℚ),(656157/1250000:ℚ),(2390247/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3583806238439/5000000000000:ℚ),(10011719/25000000:ℚ),(7401283/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3844849838439/5000000000000:ℚ),(7401283/25000000:ℚ),(7401283/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(145429173033/250000000000:ℚ),(35730557/100000000:ℚ),(50488619/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6307404653143/10000000000000:ℚ),(12962901/50000000:ℚ),(50488619/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 776 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3393927922325288024174008392424472381507717053660158015808264089974471093465002092605375341736427506216283725196792252284375113914775007101906457111233021640894540833828822262254437515954498762646062963092869793540715215723557152293095233563463936 (-513013234202674417643509221/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387744511050703625348681078302042219709461680285047967201855374478848277401114014566896681415603614896423339548868950465461326819251053478711704793492331572101418823668821864156551468280996342442585235124346249229345216578584510273794918494834944 (-102415714947150188432393187/26247700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393642916802145235399609023159179160094192896653787419242040182296668473550261384287333646122147125871843587125662549481169815837760851450749075489948933630024256792250038110025517851825136494109046162059636858014495791804304943968554380159422720 (-102594032490688626700073187/26247700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3393913153715196449655682917197309341347826175478000578531941223280877720571951545162558690241672721199779954943204082862047371314860775186849028785566368305072493216380094635607611773465674484497124762491606839706958224269940837841619500011982976 (-256505506355988786514748829/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387978178072099393978036877919689032646699514451941980992754117494977284723717052159237056347261866659920388605457172205146441910694724036350852156136606416912570441522698968890913484180239688974892594671142381239223467001898999007298593432867073 (-64014237430517233040453691/16404812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393613535863550356314208280625967152336112777675106628615374527874300564249832901092590001778987575278718808462301231481859243649932814882700108606843298780465060383261544189483569703325827009313827418748411762782974362228933187900526352210620544 (-8015089556509147311611079/2050601562500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3375373937743417536177897982840250902797599937945097731701831529760149632093540269948799721306739014636466889102595460289039842031250845808315317274868304807030963394518950365448797727356810437566190795106473301500977236158985330622693966816547074 (-31888043857500280738258809/8202406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397984862122136054787100508906672990269473492811365019022984681405547773776349869075927145705611856175085603188045128920498539500229625346309586163931485628512995766567196357189622495906336569819805488474377650321475218369575539840603079664275714 (-10272529344690054953649/2624770000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3393863951061821999752158307020076691940774399353174742235661801268641402884265045477385528390213804105294361772223423921441902257362492590844888046995883085389951135872647203345553669062535672932670735464196158870796088949366420783028555577950338 (-513003573823574986829072907/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387508135148444418340797893065904050846001081370228794697903453879384208393975149543911516188598675720723198655904210147705010100649268161623261114928452750217656016856347445700326851327663270789223793709583595694841113326470656360025785957359746 (-64005356722522758968922441/16404812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389064309063649047740695103087582577410058700695597549260422119235281676361315850866961311349053970371138408260926217935186096537135317744744475589366749338840089064112941218152114760658555291485548507295712901371091106517179293298900960189919362 (-102455616206498213268140487/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384094450368917718542693639911182227574561964228527782770322722174079582161812124165532929282282494735927575083204981746845829942677443951735980634727234163279571285454972207699137368624883037545021762093305122782807624143676779387056146192097410 (-511526849057821524793336149/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3365524577158906282204754830231201133737011229534220706351079836071204089663543823367097765385590965050227935629559074174259263880642658939017006119801723801000083218655197444587230417851525793916273273321172147376909327665497050857471156280692995 (-101743977955777956240369513/26247700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3383386625008709217502093967448231042633047978496835513972462950749838343450340853288334826540401614607118570080185905951824851245347123825294670845638342342649895536880989659420209398762678987807672568205067242591213809379663608102088552816283778 (-511419862109773565825543379/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395953305662343341372649806679735591972422282645399910469425913868936559426839819513762886359490069494189346883751552004239604007946785698634155822102203166334070753664685900378055752512467636976778713368876981803161315407679102310076895195631876 (-64164925320215358319690059/16404812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3396611068820443470375498721764079307438237534772482614576710704512995993785649598823927123611149959326582484988773280578639213282906033394492705195950330565186407957616509457260685535057831456410383814456487981458997751467455128694500760251601156 (-64177352727320427417934941/16404812500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355808368487602402744916858634872971571907477270917793706902082033269906085413500550116878899829311478895617419261359852704988705552432102453729886513913531656551139833311873819425567512973044994166721631220184861304727385135423032403949571399809 (-507251225973152003047725963/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3131782879210686658730976156386011549198425514254303792415940485312751803661247862316178370622774918625727713696589434654837761939155927459695140609616177200054951124003245894516057653287614911270563331267168016888380163172435247302242583525789959 (-10279317590614171289607/2624770000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3319645121524957053110231639758968725036555617692888950563811763558105623435331913498565352526961407158483487689845280547111699861092897239805936424059648067282427752394252950178147591525285620688234781271214660763370003367704367479588677129998466 (-62723117883680748012072441/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309746506193209454831946890958818966446409075683494131163427826527557374550360513684676989734206118729971347871836967712546959144870620284488068194971834599739309834596974739824413933537872964880847081541375824817125068878819383969108184516948097 (-62536087869161998860597441/16404812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336013377860205931204867430252231315053393488067378174763795999880350758168102286287996070480797684880793840678140709881361677480541443171974286427434540106949493678405108051751537075216675101268835955140110236556503405657799941651531197074567297 (-63032386546799554018122441/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552937625444005607840229820390440834810828586073393682423166715941799187943569173305598979387974762290851581640833896074099907951190205191640760060002617107551822993274794689901301378945078782482658807283876821004097785029500661546712172755247233 (-3297931706825333147893503/846700000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3374306221932352564256892965770154963986752264089784423341879944792332049945064774187695420828650633697304028030965925557139063126326039265662562498755881420146062963859565986524520521603175844686094407893651079631442911836396317552103938813661444 (-63755912464508030409428691/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3222368688783163540541210877795154120522018500741417958977855521582201826662660540883438977321515574559508276769656767719883576801175294077882087292707232870384938801433585721717813379388754298728368121308378611154613346695727158952039312113270913 (-502889638874131325589317091/131238500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3329392456279258406723444342154745478836207164886405594568070670647545631658658489267891645767776947138293095595057986489355148633841527395140622764971158220229660805642226883873324095644685676970466897662470068012505797416980381045527484113162500 (-503258304961097078689425963/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379248601114479606855145691326927497179746621462398556205124186026560175196990929514617145510966060399525981139941013260698614819401305436955533469457962800063151716595587261419151312209751763093340554827005745785989028078796803192655203622760708 (-510794385054089679430474779/131238500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3321100624050383833958433135840029562804222055962393830449560375710527672009385981670250619574486524340534470364101699831876734376126421097223950953589481446775030928494258522959512581190450569843348890099545793237534597875798866025593757056602241 (-50200493931598002108746847/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734392843577807503348442031713921632146193361151892490811834408106270798996973890729486655048625573136319733058267818637915550207814773247002673616144005691453656845474853158670923314359193950153619365577555465669092474634044571220335039065649415 (-64122219269492086236741843/16404812500000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3308583901411133215621271490147497787519336445488932238707104604058933837529089254717073482658257686688671296032124907438313325551311605381375370068664288445582212816263062826289495681472460352309038888923558548738673493875257994230462583091712129 (-100022593124378009255929287/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2460314633274558132773657439195077355381192473339239772748948289127209524894640631293062573166874881544322154930425360347850292521771768306638982493140274927031978072830256581864713574793974445315106687239997494810517394802016911574498232576934017 (-10218055212875858055297/2624770000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3362935824743066682966737288839205819799595591864064891200147226377846357224270962870511615957252261345115692044956012588404120605264504760855285130061159512430363624807971364425510280768342241015121420841564685186780637241035304138634092056482052 (-508328591733054285428908191/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278240789171136725067765347664500871354490197370569430939890994749701054020589296601519354030163544058279744364061500812961678508698700232258475657085704575538487900413930790156785699393328133353533985470449177006191630727033184724849886523641985 (-247763208721596658227149979/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302156977375091790139642933774204605208364586247179826079178984861583846931944625048695663340191415839839226717936073532593346377049490116471246238245356387164044160595331819889638123656035928103722394741390656909159839841292067163218157894541441 (-99828298376339901340270713/26247700000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3274752089229240106502587052460307549294573735041974562138547163261602778665005724187820363195261116763310981083109410961597626417623943229781178035288960798407553211859639361444192557966033324234944865887036864313406499910403317294015268403089668 (-102751481411045223093083373/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3157257767882190188521488075557290970355358096708433419990474905992807726205797558948441905924606427667333581225360531173130699643934986156819592787521950200713384863682697192637350706836825113988974562571671486471574576514209350809778529281081473 (-2042036892010079125173/524954000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3399049296019847215503333325927643181894879999788622812260111199828947868601896080658443072478319143816567462640447213192750848130765334310463269020083043364788056516234940060761344918945203661828832014744386216104165207439033426112343346892050693 (-513787366004130832191055491/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308407146934798867009721858556351389037123981571257574862869186952234956807891824187986954088991404862817840346651217309803313027544981284551251316236279097887084311049447348809863927107802844724739613115410779386515936014236613494622053525426437 (-500086247082379054116075963/131238500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3390823388574291798817621056001418421143302907277933468477197581911514588329779066651836846944038831846936506868481595793728583776048863326385868326876524708312909465864376876724058040341333071381489827232976019774709682667120326535665927301173519 (-512543966732594460264619299/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3362726381367852404331121944898572197732665189529879000339462666862017549293586316384937698201767737267906863900891463065053243383898204498978055153929945613791625653665427914984311652789218912685790869527089155958151786701030027808002941873197185 (-63537116604720531092461101/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281553017804775333680819768275958212508986231758358984803925767757457808966615245736659712331970634310166057291415362778998448253263057767597793000676728342950463838269047809749596742535574853073097558783979726671701859045745920909246966685831440 (-998968831424760527532831/256325195312500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2849532808844492162952352294255385499276598380657619502698727559205006050510770307691235733831827991607787789172146650904981056830548498905647990071921140086142871703481193743936382916142611615660329245138889458468701746162743039462335916901208325 (-81706105608633110139/20998160000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3394003849130256265015700392844233202206739699914575771127195643799271423753631546594244999952320745808750998030327037914754618819412837674480865952141548646548075494317325603604666588366787386681238298022387595819241815050360625872789046480519436 (-256512354581061866332805049/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260558230725462787934294250702002685877937597879744829447284023584417307841603191069973894005341810957209385550872196919948472975524282071258446623849280284464160700602105768169293574196533763101342687232498630296737753744215931417691713881833601 (-20550224885881928236057113/5249540000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1920341272911497067323846014333417411869233391281193403901386009245137431336994507061523928188535143569731657351644915056601462815213314666392322295219360654189682134125214595153321237818421032431571567918366112450093327339317956093923985697267985 (-511646990757510287291310051/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383044703592335465403481679724816396033086765876626426725115266996440262523644613307370014302682965228997746820650370993674463295512968397109812440337666948339641823906579767546344615682405272175495440711204002377751588932667888254019789236814098 (-7981502342729837689013703/2050601562500000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353805125042217891628173192907470659325373505714197378468234848028964110593614920916798748891220283385051897793133108495964566540178522100345416124775769005893665484438609069980579390038216162350115446626350945402792410416751503144434865988550924 (-253474214626318509492488367/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2980973438659498493612751485730361843793001371387713795929155415715079396276967502757073678950139436070810654155538430641073652604583394745881369216560175767873221649429658579735673684983506335709660712657790510254452488661479615718888361092538497 (-500615821156930404124750911/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2743707069957148670947227271600807185001012810750876736944299993271053226782374536985152976082024007998851443898984297017843038204443151223514577997450021571437485806133964549180435259283861657141019868210196594436209547894505904779197426990596225 (-102479169024113944260964767/26247700000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2734758776916743034419392631779798148912490467204749652114199341209289638576242525342049708817679590285421471748051240611584968737470200910053015966722204441832631057899571055141132063930725028340934868178240350025254025883551248678097026506363141 (-101959198680460018243939287/26247700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367077417066895064997315367205801071679543173523860404375600283760820948655866081687850744537842132300036475120245008568372313797946708338569316778423763417071076579116869433406341741475960940138488177870015055768224934068470132330016460867961093 (-254477317411730575996169157/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2843111641180285630813778207345682242309961457581123893583424517826466700150622811741836694709914446330613818227464363396641578975484660455222141215787059463479126408509920601484616728676731099818150589212579888073839017517846069047317021688025349 (-513890005059315725094639759/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273785930403620220930923346677523055061756230942310297486241722371258864462793281379545039268620879477784256875649330686100395158167698071841306607254170752642629421791251795349992330213744895666316330838765476511937399915942951612536441655165058 (-102322266372919252912579287/26247700000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3365448337790762105238250990334819093504131258889447589748920073132303616822692479643996573453329676829919901572976441367929177013998728363938172573237828613340813922757190178378686816908292294368289730834386875620851012446500975741752746904269068 (-508708382987518161826310487/131238500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2926592681374528806386869163404426672943587147231156110997627760944582147994479672542020707012790589185565709311762818735188615114848537532980202547026637917430917811122189529872412222059679036694829016466473305481472249992057047648481051042001162 (-510084269975372292324918471/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2105779848261003543595531889985781903133053430509468211279793174355807508599677076485504540931103828663988457177647141079029070556097279154327745834320477024872398191247319972842841369666666264443103283060281622268494638851762946287289173491720459 (-102295622999928200326040781/26247700000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303874043185421648177073922537183804361157140726039726010737753183575543378484164214908204869078864241981399344333685040424621385213447279537336071603460190474129045608252371051280053671338360534975690820559583735337241936407480837363471526342924 (-49940104410182491408591317/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391812182183280483986858960377186819078721841986891499342225778845192605117513183291470748522549581428470635511700032804265869040538711291264197206825474515254898773112070860740217046968093278265172963755252424826547339165698735820711730711105804 (-512693434299275519220159621/131238500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3365183700967956513700903889468608660848821694650908516317477176799797462629024894434909262337227525795673741860158043410617332254867944430015538804514727684883539775201113154576844891117940570378645756471656656311310181832420014978770309576323203 (-508668373197220006596375963/131238500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3361616130917846814075679248320865872567749094210358625295660417353007181457393142510493039884344037914058652435419246162661529742353873105219895118362054144724896760165029440879055012657387545504326598983335843294234690537402296220993206690062467 (-63516139489983120888259941/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389554929063093012899747859442666534721584532591839553885653367732434597115102743721087646110386678098860649103749538729632459505070342740416686276123490202908563834687365691663779233559754742408377076551459091403186127882176444849197173577998467 (-32110020968684593876056843/8202406250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2895793591553821974466071136797933378925560281403238546730328707266931992010227161197442890656753155516604174686000333168547446893849466849286550815891820824984764490116198758806990884380136207465667193855813494694727177868762663390937564312047893 (-256148077002078587276277093/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1840603697694962396475981311460735915436114318171761628300748470013131946452217361658564447663636155760566737141220506351444659289447038011948764492874302364899802111449451731878250571844068249024213317522831307478171712272179180686281126988812566 (-512961832379974956107246559/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2395398387138707526158743348817751495618014742567792177245728192227848260594495168461379108082600356652889826355941318150816057521229645114293830863245422524494035835844850083010070345503347232513355453605370981101735898319795759009282888910733589 (-64116662288693514903210111/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1434203194996477797139187293385812366334297306066643862224182898755416066008856959119339317329865462996802088558876977594374614578655759565821039303707773822150554945745286735009414625842265995670631984477749115952046845271717533262904926237430038 (-513963836980008390815067777/131238500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2875167443346139380366122570163500666508114881159341707071942247765104139615454714095515738431853887739353877529427459036515574161780625881356561846621243834155880975531983491823370534880576410541820417743926475159160754150057623581890402908848407 (-63784343985947599043317917/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1876132727925474208137779187450738213183968151194949946634906968099535380187448039893030585203912634305469332237408592748998093343152570710364785019063204139383222399151679079094306201185234273227134103985981003519732862620445154035208608691765527 (-127916602433964493227348813/32809625000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2531785589691792729150237047087264665492313896957171368377584171980681676716713397663435287240110160757341140077358052405006329453252623895595706205610477659193747171109901301031251118934045147397781735214383625302597332389517916435635623571296535 (-4125866501081870317366983/1058375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2400993346139589522783733001952401062637191755784259206137379082225574899782635109537804135019584984466215969141466512773990907526765956854312154945838841411041404373998581985580139947498192062757615300827659222356642635950807201052999737599672599 (-128243024834859809015684847/32809625000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1600360060548331859382704814489485248064292739447154636302703379509705822733584415087025762314749763506450974818912991664547510404573204127310727460662478299171341899512085738988549977074893098566787541084695748783004017002177006903746895739949336 (-102511149327747224018181237/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946971953418437655236390360305441155483204872689693023439701015713613783379518836889452284841411406124141793104555076108359271889107190465576545826798347264648142129043800610811956251999735389160938356319903716483248463987600650593055843283169560 (-995950055434843750146279/256325195312500000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3084035233470550527086129470503371782993566466484993738301293533811922988669893730996159553535432988047995726112500221855965658948577835787837271579099316767653826118229958898508993963298635763553140137357237428479681056346626117308699410370834563 (-101397527872542735296139513/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2793998563203428617318956765641411160478612347959654029163749750546722316243706206186022316107954433484740201496538195828968251093250638360752203079900897682232450713084516653833409995101847123456913370495678330813996463546254249460739581046456451 (-8032057803006273769290093/2050601562500000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2238146628815033106936882357353375972768744253933154132116910068698848274718271280704628460465414229667834089049018863238571343618439756092942491306119720569097121232092418825386343809873305599202272227698783042209021560366870240438149978501222675 (-510528830626378988989202973/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162629151373501332734761973643391861569659796856350382530589013099879989883689615275636664567856297116968737176603157958566911132481924729368441402120149493379734950400019710079508906730500613456541226250720071109795429873363849996152567935602964 (-256693115552588609784011541/65619250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2847066477006130117261118272993967918680103595099107344254780025111048033363569518935406147563734160255266182615719808018492689550633306972747228941464288849654425562451825024754452895697858730608502048149309532513686442815436545110517161769251077 (-102785262752504218128312129/26247700000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2605556906900644830114478099379731591189102748713876012292563145749375851998141467376496226295001277389045191374156653493889981298099812925984514496367068580791904183702875541877492452322040780827179431794824576425268411090516459793529992675422479 (-64206685956102669462365853/16404812500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2230173949636338849321056078657561364142328763444902216083468609874260774500174844735237883190223457565431442150041424135345971074091730089921660809233342428408790645697940403511811398193687371131574116424444073706955070450546430434061109245051151 (-513435367631543015791754667/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2125639591559806489031592316879372161184784316250654418469112879132029153586125288122548259058774657822021204409263376666264337170229109243055922091112311963165201134553057023525252390384797633295067221718606158174447303430666895251175342298497295 (-4015512816173647451430063/1025300781250000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1807355440963672222332385869766674209770304840140953371843361065827236353566148171358215711860992970014172704798025391000278205353185492212574599388388133233664224405569230923581753628658798127623099040439839199236041125401712603661347773100413200 (-512230079978382735444111477/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2122158940119706084545986777333352506288695504191464156671484801763920832966703508511981042224423004586198741562547760128350808710638051051230174287035577808220624524933575804418862893883328561272115658630419888935223818945080534998656139913654544 (-1595339193225440609964633/410120312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1368621658139359346359735391920929518091783036631798035152951538798278693399207563574413929980448435903250406960121261594266779730753029671383011286468020823682200516571447996621240602806307890803486072719069378343686523529572673410366667716575504 (-509618548516392223122083937/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2166879515682766123247933088405005553445434092926770609963831582208777338769116696515005732471155361210907390007751942985168263883434276589386963742944686005458060616683584408287505501561212950887193572925251500861666813138563573430157345970200848 (-510643051939254667873477839/131238500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2452579007218339153911674379198140562381327119900558168549628123925511717293900961028275578802628922527881118684178311298150184398217597677676653757762967281875495637106926201374324681391132020636277794842560502194282850259104911947661479040848133 (-51051616365432224479750713/13123850000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2697430659088991467616871368673949130469119861828919436250452239334739226100027959854654722402094927924314891511187485796655630555359565008461217165331025811439791396777133854161006416523028139073301331294703288464648572577392413701522428416934019 (-256719698591728123360388307/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2254503841251377644701046645205010914668158995697578003875889704660086337109561106100563607212268338027801787797401914821985889580337354041281869212037925132109728689660595590836744021399263928121025586428380706413823132454249646898794720785600643 (-252798197026729855592783061/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608632357578672251904581494117605442892581628825996973473300140222484306665035797705723637808950542343101268378240128943442503721101904884584277201797522826616009611091849074528195105019553210729382795047366891841936359289217703022754024911511830 (-127331019750419939899176609/32809625000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2614431330843661155042164837072835684749521680868895809988044332361761070078363124347887213100962902557942016293435880354921104901735931662297902562526613563007236236553946751605636422364110133870981340638361267191527483664845078813456553256313111 (-511569866090156567101881591/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468037690012302621222825148329113523982327707268540333266182970329898836348477252512743143270345092701807040756697106737354970344390066600380307483081169406557409540569126231332417122576482285500646192785561125596655471265889270927387292160229656 (-64256579442035357597355489/16404812500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1399731045053577996379160185962957765589441520862308908544049455474200730522707810945380841602775489198600272386203536310874757791848851707403086523478924545452089156755807308319752843989811133466775867229212098008124495159807232841598750893347077 (-15836556758750036463303117/4101203125000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3378343235826695981504710290141239091896255751495848635651362169547323466054846506417210641534448585350667210875560137030754591138231585226550271420558578522623482108168065088712240292428600466562544105757188515068336245138618700154795661775864090 (-31916095062924356876476137/8202406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050617630940818683208058203148086854025392977112007373285749860470587845942379220144641508405568148646241137149124387049364009519967363991461661537279164988165392605478545984342886784458014312274741882057964837748296946652957098241433943409832065 (-253340626232001415060158561/65619250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3381308652917199569786862772928064174779386407285790624280529805622544438784096310336865813328989662661736288534484911813914521238959810764890579839174056739550154963109623836891428556267134545142801352987688260657421840742263271024587116863348865 (-511105759546490385728159643/131238500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2242440621734356376322035339693131800683146465942317114285127002119843866868012869462283406968368680942616220917245696189361598536564000724059387613519102008197577857144994952178990683065637549927850399129763543573871036270428367397072193611981082 (-127202563459005965564007117/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1848384332848603703713178746093280691866689628037354269243871366573600425358021905767716790643188937064806559748136697442886693130262401922667766352302322428309594215234661037213271826983468208390864066079828178824067545631366520725091861061144705 (-252408875608066177270487169/65619250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1898021839741833791480693941051531048300119841017935982409773143485204704709644139261145682158597995958867998151074619854573673475893495422106482626366234627253106949294526813674892548463794199581108510477582363838048483834803666993227313585832209 (-50974275277820639810509989/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1619342725526828733122708509309140191261430043786874878160410149792746929725847440435223207606168030059121518110850370742764474392947131886402392264572121472581091340704425300086466238291058092663629329382582353408663652665846117288853087674663186 (-509699165226742864897331421/131238500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1767687839853372364331442725884301991591370503524428301714189362651306460952973365196722817051199557992024135147616481549776341344438867755553988573080984091757831307434038319392560854226165111002815836028388503275755619245738601007429972950323473 (-20546060449397971109258817/5249540000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2493665254446165951747810223212228051386577171828222995970234958482028580859578554285512499564759828646320365682187484530461539736621614855882341663648582225245393451867649772666432247916279282633491125030522098192017778477027113950055239909548306 (-509695757413486584690409431/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990524975282459327415099913807493964862361513282169685202127608685991078958839291084815589537259437072831732881476655111151821897383342666896961061675085052471068863512330725009377540418268662112521787760477727281406522056229204399347760486621458 (-248478666088614802430487/64081298828125000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2235764949503651782825171612870390566205188514881476027925770204997068089529632883366964760940165518517274908851922396007392749592524183497885218913393700212670487135628816606652666780666265344595921548613790062902436544253469589579662799540359450 (-3989994371657850469209603/1025300781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559997266839540972708659385272696136015893709662164207978921174400749274557508264201110535495416382069438468911906115122831490047633671086585688416805204976573657057330679139230685669890776636952461757938171537481195818057530112708379465105756442 (-2039586674996535324869151/524954000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2199519758894889850738964525816276079584247651983565641122861423899965422231036440627614242289644393919283174028629045740880129639419667364544102616109205839496267471120080126404172957295564379119283002514519999758365739934963055500834330961625370 (-128459700344980858960567461/32809625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1062642781193545453099881477533708783672091844269079383306561210313388480006814920136423590903122368126322657288649669193659366148323631609235841892960283462828513733925782725336860190346191262494542363228999862024199686441151796579330175303999618 (-508749974056789004006016231/131238500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2199581985013952613288462383807983505913648059885578956078164719208216158749595678499242539890685100070064767447966072484322950721472013797853250899155747747512760973843444977216837068208504141173064243593235671212631770057173769892346964750037274 (-510836235790667400105184797/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542678870541469512860625690753659427205410944854243501821597660801022548283946678164900288062977509773396527039461829069639113083625033548762842710501157490733194714551398075445536172945560873834033382730228866292961096741836351492239690619347226 (-10202551808112258197349/2624770000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1025000381091781529211690538601497471586221506799195814302399693109102742942010842716199227909253435036755702137679717499396167648032672194342229442979206864530946311285727999449125155230979586652332709953339802088546840727782061436687997040955521 (-12757909440444628992096381/3280962500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1148069214598581577277664728591475163701444775403460253669881900680417907823235880399174643399362769473845154232102393641834017065637036826603378470834001032146919283565459932582454371810341789901192990232215513742932182939206097320122649691631889 (-51325784840661178855038519/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 911928776598927858556984306857784730761165276020579652259850349311998039402118027094648518434877790008752082967198410430776945514945290474724715783314023678109586755219791907477973959396815364734978599229630744861985501195991768946899243600834834 (-509854052843492758971475833/131238500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1388955481636180943808979868913740631620095935686719583749494408966135172881312390568669106202115531232082180259932444764324988047164618407202614185027973776000386695071476140489008263814677354388485125640240257310092470501156394437351784143581457 (-256237002827512323726105333/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1059380741648504334347997200683308442876762002714176290250488145499990357996252840749767792126970395780584155630170739770261064422644326368563146567930572523606268180179368795539027675340968547752966170535785232648800345656467020573005082803380497 (-509537058673588850538379599/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 736406632682231015758587136101488391025664731943611042124161224777213596722095202200336495763353270562774139693105753752082336940622292125515149540305591409072816812987708415315224128156979797589295572429867807484955124909455154907719083051606290 (-32061143303166711146860149/8202406250000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2963049685629260642270513424450698468783440433767126527811920748953906289958271936023288111784273556547727127097708827080772555996832226461399096293652346979599506385876706171366770844988037371484391356628511660584978640633012928027331211879727385 (-102253673357970105336916467/26247700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2793734864070153550613041727273885096109049336225424020006242160907211173618121140204383870744798106147142721595568537791983678108152476308087540671288870748179536895503191072624228375405875450776548092909110568150201215658246273848771836097847578 (-127492815573269534011911123/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2307627938285062549492179067522401987084344139420069987521054952229809287242273251587880084297784278712868422095265173927029493276708962588637074882865386255596991302603330096509745245166605545182039829532330745613510097239357661512766609024540945 (-509212629740197777341392757/131238500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2621850095979661422372528111547253366156123978171956077771594054800721782449707572203491719479788308174445125602537727929528250692036935071138384415047972882107032569463008311149876659724184884916814319682587309214261402711366574757054544595202331 (-101203014565569684463778799/26247700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400106760689330769380347393136326634278835728334480441795777004312487993307159951768588155094685655976457248154252553609901200192568765830509519091080402846613097515923430226650364754433248925616377697887100417077294111025046456502886663415672961 (-101253132450856039860379287/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2213245866604973063963699058179696086019749792434406059491364934690417364247443858872260365987297801244002024923948107996686821174281849234360643183813402895801461700845043076387254529443392442766102001381697592204690113221444987905111072343236882 (-510283946132629869806014989/131238500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2084277559422545005906445449722108144757479592743234899514897782440610708863680260199280875216062990998155990538842019720478841609504238605833837711921324923514751084450694570477574599133328983131863308836053816010574702381597069128600821391470874 (-255917289984569122408147881/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390578752446616939311373419988849424261372274365976277286554156423369417554052594425790266276575374147667041739938654351278103647110120596482438815527166195182393180876954618235314434997898054938809256387827934470715485094968690195123178799485058 (-501431719152092683299761289/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1559938895666322381911903873376645856484270682124102830102005136370398909374957729716211345768268515951865708733244235809193756312299517884087944764475001127310798230983996311055514799917215942854687606886100214157414467299569082586529726983991424 (-127016394507202931062984071/32809625000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2801857938230626762099038465458270548346734822644892571535232875648175668193040526290342262346926344605156037683819902180267794380475191762947663310982376925610859119135229470723999659004662669751956344066212259889835629199872615096346356162298138 (-254423798498709166443918273/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883057408820157369033932497771170165647761215968251145579967597879740594305887043006096524138508819981222994605388796209552824199717135467631417751534349858596801814215782403250718939245288008738244793161369941238210387507073892700860116258820378 (-509866629296434110208340457/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1523340560761931388906758808004237994338073611945086498164047754757261852738374245762691970517514804273229918835128240668219819671478786068734674210203781030310210876859299412411915864169289966947147325113988837961339573551037672629298859895083137 (-254904402118063142779698453/65619250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1870212989737234078968958534263731488998280392292074431459349164908575103699613809145477121445683887128105670987968276932001395178611276080537862663760390649190092596917077768469333542849845397257707186975768627030456999662898013477285269284798737 (-508901612588499179138513883/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383731951876755047888051493354073130330264454381909351988656770934893044533951458533328625202426046926149527765023485169409045543765059859580403070023676612919739321097563685367203678406330373124970787031858880992557285230174104682066890583388434 (-508365022407107448874780293/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1021705704741722967769726843924425750103825721328942017717471710379597063639882135345062689049881722389844616849708222868022527127920709452874666550673162452240538556435083545602652076671508827240734394947353666196093719827837842049217436579602699 (-102268915719713573481763461/26247700000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2856946025984108788386261648733826770215235318538491036102685617020278684753443257578549270745422125912511416823320145798324088950499595640346630333632302479046134600387527528628774255622011815454953189742578315211257169948343391179784059928252698 (-253876268722113057517026327/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2764280968020485420750408108080987357735806152791247469768861243201395946520656985314525933767107300647882982018473715560561812325823739694528955590329596106440189069737615052675808382159537756135080524885586887734999365218464298057062298422374529 (-252289944273356825422073673/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2360563768098744890828549952248600224360311981292224544736654951131498561286085071533299038539248998926908686189066750716945111536410976465995143329621109857414638154021592868806554600922607410481294934365427680981011900207540730281536658728358154 (-50818909970091383090261259/13123850000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2054823428950494601494114519492743178152874976385385499924418606465768893032558722360433200403686787865280931440173311972122603525539928493526452520313700926023176916990973095790293028771376416296229822912174070610849445669447254605344642816188689 (-256078007050035913176725259/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209153488283899528903234554352017723546558287720952484618158407473012047726441996225665115490056897881845471776154343201696690605135429134718539209678297337202909421448983265348440553340021772810363461505001313058571578881905829452688785255502098 (-64035257345463423151827303/16404812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1903456375692356653549614301423780070804009768236898900301689870366440766671976487549132048540743735086294157295953026517085064775562133105631512225473939255062856936128925469240541252150446995924029714430690093935448806137406118808050457494753547 (-10121501494536783615243/2624770000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2215609313064389291345298107682499555962297263484106035097850123853988739969022404845036117357435604483374975655670328066188799924953912583001813865968349245692469068332407184532641140711422163538750352041878995569385638168047157728571676899864705 (-510709985141138401526843781/131238500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2126607391342103852217150178114355967807195754968029289832865089584849859342614186645696836454377714743089606978849796258891161039158683426734055446929939707652373422657859036365013546636166096421328984813642547637288635093381605686518969242894609 (-63591713130387233605899873/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724628303151246470558143947033777403804432685879085613980134123391527286612121125207379912981384653528345841812508839654340326729130011255844419263576778339180632350496352562857878699542957862807383863397158590294369237593092977074437867088892178 (-101762559671312386393975833/26247700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325126043712096089156977839637794086780107323269387644424586039903156428007154794691948558944927815930360233521931700026439925556465699534671787012012995664984646413421392291419854031231945622435221123471764685060744554722735654394616295193121035 (-98930546175541189272348183/26247700000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1993663176366345987425405929573862417585498336249512171861972316996376944068548714026898225532392349372348179364912001054785021788197627608527132808513478764881591919321493759480897224898179544749048116890086766630339748746577351428886060953751681 (-8249919955061749587146817/2116750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1392699545693311872396619279984764189165756114027212197388009659099073962904726376827132878202216018951091418176189192449790049143542425225916916438311937995873489945866760536024948819557026083211404616846725669634758516020489937112261125560799505 (-102248929952909308248672909/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1120456862644300696588925963019040090496327040872347244589649656421199923911482509181969676873359728664986500507528527045294377837073326550265198611676165436226419011842306479740185457309190317521163031729487629642584139167397725817887591192060178 (-16443912098272745575313397/4233500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325126043712096089156977839637794086780107323269387644424586039903156428007154794691948558944927815930360233521931700026439925556465699534673367937082584878306569182810668177970143601540723565203506095136029746247732456080203708705239225959256331 (-19786108958618879060325747/5249540000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2311076187342528831642315725387552322400078907273729977734677183436634996753955065781211301193208040082041801252715315217181314060210615940290065161331855640419287275927813534057878990366112547109148350086899727866156433410630734975490952695308417 (-10239650295143603118357/2624770000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1957495735847748889964455273947122388048509059716437596380036432427566751704172664462057045308371469585066491096681551846034645697593817848515428411691454545141617614349775140020845073525687431515652825661790692576787724533245518933708870630256769 (-253785547844960068822425867/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025675949001563003076750327510092910630118117411418392371857047170618224735694676404338529752214965637837525525572389032416318488490875207080014771664280921146546885490246908232305343919236302881200804347075994734535085002352556690555816767459457 (-25051959427310659412227623/6561925000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2131869496606901132815573021973337236540057057160543299750308287956698151053139225758861642912615907674780174196929557020136907018980750675651159516096976055774206849698692889886461629547293212935131173775951229064419684545362081335917781897789713 (-16452295002855426684678729/4233500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510751662075830813286456723915902469953121744241802418812443000655257340979945596135067035209887890323477699595365405198133986060870847528300470154795432288463435085283010626092289673345417847340159278423658958135127775973028207682593968710721810 (-254320300051457798260915959/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 697767077906506610070119484950010179741295768376204784239345048608760273513663821800734523499978591223662861074602115207489948914953654432542424955134060255857383875478043449906876477964448252808323137564138446552464195372417915696721243548156171 (-510980423365126266115518939/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 344994133378321052636228396281652478239247840644093436730131616598769768231447265477002646541073641028088792513948796500583545531748492045965366126718174993545323033237744824426421329793465966679732141377475350296288602455442354122375533676748929 (-100600043747185819020317967/26247700000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25401/8000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤776) (j : Fin n) :
    Fin 776 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem supportThrough776 : ∀ j : Fin 8,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP101803D32000N64 (101803/69803:ℚ) := by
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
  by_cases h776 : j.val<776
  · let offset : Fin 8 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough776 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3393927922325288024174008392424472381507717053660158015808264089974471093465002092605375341736427506216283725196792252284375113914775007101906457111233021640894540833828822262254437515954498762646062963092869793540715215723557152293095233563463936 (-513013234202674417643509221/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387744511050703625348681078302042219709461680285047967201855374478848277401114014566896681415603614896423339548868950465461326819251053478711704793492331572101418823668821864156551468280996342442585235124346249229345216578584510273794918494834944 (-102415714947150188432393187/26247700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393642916802145235399609023159179160094192896653787419242040182296668473550261384287333646122147125871843587125662549481169815837760851450749075489948933630024256792250038110025517851825136494109046162059636858014495791804304943968554380159422720 (-102594032490688626700073187/26247700000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3393913153715196449655682917197309341347826175478000578531941223280877720571951545162558690241672721199779954943204082862047371314860775186849028785566368305072493216380094635607611773465674484497124762491606839706958224269940837841619500011982976 (-256505506355988786514748829/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387978178072099393978036877919689032646699514451941980992754117494977284723717052159237056347261866659920388605457172205146441910694724036350852156136606416912570441522698968890913484180239688974892594671142381239223467001898999007298593432867073 (-64014237430517233040453691/16404812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393613535863550356314208280625967152336112777675106628615374527874300564249832901092590001778987575278718808462301231481859243649932814882700108606843298780465060383261544189483569703325827009313827418748411762782974362228933187900526352210620544 (-8015089556509147311611079/2050601562500000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 3375373937743417536177897982840250902797599937945097731701831529760149632093540269948799721306739014636466889102595460289039842031250845808315317274868304807030963394518950365448797727356810437566190795106473301500977236158985330622693966816547074 (-31888043857500280738258809/8202406250000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 3397984862122136054787100508906672990269473492811365019022984681405547773776349869075927145705611856175085603188045128920498539500229625346309586163931485628512995766567196357189622495906336569819805488474377650321475218369575539840603079664275714 (-10272529344690054953649/2624770000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3393863951061821999752158307020076691940774399353174742235661801268641402884265045477385528390213804105294361772223423921441902257362492590844888046995883085389951135872647203345553669062535672932670735464196158870796088949366420783028555577950338 (-513003573823574986829072907/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387508135148444418340797893065904050846001081370228794697903453879384208393975149543911516188598675720723198655904210147705010100649268161623261114928452750217656016856347445700326851327663270789223793709583595694841113326470656360025785957359746 (-64005356722522758968922441/16404812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389064309063649047740695103087582577410058700695597549260422119235281676361315850866961311349053970371138408260926217935186096537135317744744475589366749338840089064112941218152114760658555291485548507295712901371091106517179293298900960189919362 (-102455616206498213268140487/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384094450368917718542693639911182227574561964228527782770322722174079582161812124165532929282282494735927575083204981746845829942677443951735980634727234163279571285454972207699137368624883037545021762093305122782807624143676779387056146192097410 (-511526849057821524793336149/131238500000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 3365524577158906282204754830231201133737011229534220706351079836071204089663543823367097765385590965050227935629559074174259263880642658939017006119801723801000083218655197444587230417851525793916273273321172147376909327665497050857471156280692995 (-101743977955777956240369513/26247700000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 3383386625008709217502093967448231042633047978496835513972462950749838343450340853288334826540401614607118570080185905951824851245347123825294670845638342342649895536880989659420209398762678987807672568205067242591213809379663608102088552816283778 (-511419862109773565825543379/131238500000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 3395953305662343341372649806679735591972422282645399910469425913868936559426839819513762886359490069494189346883751552004239604007946785698634155822102203166334070753664685900378055752512467636976778713368876981803161315407679102310076895195631876 (-64164925320215358319690059/16404812500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3396611068820443470375498721764079307438237534772482614576710704512995993785649598823927123611149959326582484988773280578639213282906033394492705195950330565186407957616509457260685535057831456410383814456487981458997751467455128694500760251601156 (-64177352727320427417934941/16404812500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355808368487602402744916858634872971571907477270917793706902082033269906085413500550116878899829311478895617419261359852704988705552432102453729886513913531656551139833311873819425567512973044994166721631220184861304727385135423032403949571399809 (-507251225973152003047725963/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3131782879210686658730976156386011549198425514254303792415940485312751803661247862316178370622774918625727713696589434654837761939155927459695140609616177200054951124003245894516057653287614911270563331267168016888380163172435247302242583525789959 (-10279317590614171289607/2624770000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 776 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3319645121524957053110231639758968725036555617692888950563811763558105623435331913498565352526961407158483487689845280547111699861092897239805936424059648067282427752394252950178147591525285620688234781271214660763370003367704367479588677129998466 (-62723117883680748012072441/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309746506193209454831946890958818966446409075683494131163427826527557374550360513684676989734206118729971347871836967712546959144870620284488068194971834599739309834596974739824413933537872964880847081541375824817125068878819383969108184516948097 (-62536087869161998860597441/16404812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336013377860205931204867430252231315053393488067378174763795999880350758168102286287996070480797684880793840678140709881361677480541443171974286427434540106949493678405108051751537075216675101268835955140110236556503405657799941651531197074567297 (-63032386546799554018122441/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552937625444005607840229820390440834810828586073393682423166715941799187943569173305598979387974762290851581640833896074099907951190205191640760060002617107551822993274794689901301378945078782482658807283876821004097785029500661546712172755247233 (-3297931706825333147893503/846700000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3374306221932352564256892965770154963986752264089784423341879944792332049945064774187695420828650633697304028030965925557139063126326039265662562498755881420146062963859565986524520521603175844686094407893651079631442911836396317552103938813661444 (-63755912464508030409428691/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3222368688783163540541210877795154120522018500741417958977855521582201826662660540883438977321515574559508276769656767719883576801175294077882087292707232870384938801433585721717813379388754298728368121308378611154613346695727158952039312113270913 (-502889638874131325589317091/131238500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3329392456279258406723444342154745478836207164886405594568070670647545631658658489267891645767776947138293095595057986489355148633841527395140622764971158220229660805642226883873324095644685676970466897662470068012505797416980381045527484113162500 (-503258304961097078689425963/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379248601114479606855145691326927497179746621462398556205124186026560175196990929514617145510966060399525981139941013260698614819401305436955533469457962800063151716595587261419151312209751763093340554827005745785989028078796803192655203622760708 (-510794385054089679430474779/131238500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3321100624050383833958433135840029562804222055962393830449560375710527672009385981670250619574486524340534470364101699831876734376126421097223950953589481446775030928494258522959512581190450569843348890099545793237534597875798866025593757056602241 (-50200493931598002108746847/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734392843577807503348442031713921632146193361151892490811834408106270798996973890729486655048625573136319733058267818637915550207814773247002673616144005691453656845474853158670923314359193950153619365577555465669092474634044571220335039065649415 (-64122219269492086236741843/16404812500000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3308583901411133215621271490147497787519336445488932238707104604058933837529089254717073482658257686688671296032124907438313325551311605381375370068664288445582212816263062826289495681472460352309038888923558548738673493875257994230462583091712129 (-100022593124378009255929287/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2460314633274558132773657439195077355381192473339239772748948289127209524894640631293062573166874881544322154930425360347850292521771768306638982493140274927031978072830256581864713574793974445315106687239997494810517394802016911574498232576934017 (-10218055212875858055297/2624770000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 776 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 776 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3362935824743066682966737288839205819799595591864064891200147226377846357224270962870511615957252261345115692044956012588404120605264504760855285130061159512430363624807971364425510280768342241015121420841564685186780637241035304138634092056482052 (-508328591733054285428908191/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278240789171136725067765347664500871354490197370569430939890994749701054020589296601519354030163544058279744364061500812961678508698700232258475657085704575538487900413930790156785699393328133353533985470449177006191630727033184724849886523641985 (-247763208721596658227149979/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302156977375091790139642933774204605208364586247179826079178984861583846931944625048695663340191415839839226717936073532593346377049490116471246238245356387164044160595331819889638123656035928103722394741390656909159839841292067163218157894541441 (-99828298376339901340270713/26247700000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3274752089229240106502587052460307549294573735041974562138547163261602778665005724187820363195261116763310981083109410961597626417623943229781178035288960798407553211859639361444192557966033324234944865887036864313406499910403317294015268403089668 (-102751481411045223093083373/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3157257767882190188521488075557290970355358096708433419990474905992807726205797558948441905924606427667333581225360531173130699643934986156819592787521950200713384863682697192637350706836825113988974562571671486471574576514209350809778529281081473 (-2042036892010079125173/524954000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 776 29 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3399049296019847215503333325927643181894879999788622812260111199828947868601896080658443072478319143816567462640447213192750848130765334310463269020083043364788056516234940060761344918945203661828832014744386216104165207439033426112343346892050693 (-513787366004130832191055491/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308407146934798867009721858556351389037123981571257574862869186952234956807891824187986954088991404862817840346651217309803313027544981284551251316236279097887084311049447348809863927107802844724739613115410779386515936014236613494622053525426437 (-500086247082379054116075963/131238500000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3390823388574291798817621056001418421143302907277933468477197581911514588329779066651836846944038831846936506868481595793728583776048863326385868326876524708312909465864376876724058040341333071381489827232976019774709682667120326535665927301173519 (-512543966732594460264619299/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3362726381367852404331121944898572197732665189529879000339462666862017549293586316384937698201767737267906863900891463065053243383898204498978055153929945613791625653665427914984311652789218912685790869527089155958151786701030027808002941873197185 (-63537116604720531092461101/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281553017804775333680819768275958212508986231758358984803925767757457808966615245736659712331970634310166057291415362778998448253263057767597793000676728342950463838269047809749596742535574853073097558783979726671701859045745920909246966685831440 (-998968831424760527532831/256325195312500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2849532808844492162952352294255385499276598380657619502698727559205006050510770307691235733831827991607787789172146650904981056830548498905647990071921140086142871703481193743936382916142611615660329245138889458468701746162743039462335916901208325 (-81706105608633110139/20998160000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3394003849130256265015700392844233202206739699914575771127195643799271423753631546594244999952320745808750998030327037914754618819412837674480865952141548646548075494317325603604666588366787386681238298022387595819241815050360625872789046480519436 (-256512354581061866332805049/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260558230725462787934294250702002685877937597879744829447284023584417307841603191069973894005341810957209385550872196919948472975524282071258446623849280284464160700602105768169293574196533763101342687232498630296737753744215931417691713881833601 (-20550224885881928236057113/5249540000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1920341272911497067323846014333417411869233391281193403901386009245137431336994507061523928188535143569731657351644915056601462815213314666392322295219360654189682134125214595153321237818421032431571567918366112450093327339317956093923985697267985 (-511646990757510287291310051/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383044703592335465403481679724816396033086765876626426725115266996440262523644613307370014302682965228997746820650370993674463295512968397109812440337666948339641823906579767546344615682405272175495440711204002377751588932667888254019789236814098 (-7981502342729837689013703/2050601562500000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3353805125042217891628173192907470659325373505714197378468234848028964110593614920916798748891220283385051897793133108495964566540178522100345416124775769005893665484438609069980579390038216162350115446626350945402792410416751503144434865988550924 (-253474214626318509492488367/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2980973438659498493612751485730361843793001371387713795929155415715079396276967502757073678950139436070810654155538430641073652604583394745881369216560175767873221649429658579735673684983506335709660712657790510254452488661479615718888361092538497 (-500615821156930404124750911/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2743707069957148670947227271600807185001012810750876736944299993271053226782374536985152976082024007998851443898984297017843038204443151223514577997450021571437485806133964549180435259283861657141019868210196594436209547894505904779197426990596225 (-102479169024113944260964767/26247700000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2734758776916743034419392631779798148912490467204749652114199341209289638576242525342049708817679590285421471748051240611584968737470200910053015966722204441832631057899571055141132063930725028340934868178240350025254025883551248678097026506363141 (-101959198680460018243939287/26247700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367077417066895064997315367205801071679543173523860404375600283760820948655866081687850744537842132300036475120245008568372313797946708338569316778423763417071076579116869433406341741475960940138488177870015055768224934068470132330016460867961093 (-254477317411730575996169157/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2843111641180285630813778207345682242309961457581123893583424517826466700150622811741836694709914446330613818227464363396641578975484660455222141215787059463479126408509920601484616728676731099818150589212579888073839017517846069047317021688025349 (-513890005059315725094639759/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273785930403620220930923346677523055061756230942310297486241722371258864462793281379545039268620879477784256875649330686100395158167698071841306607254170752642629421791251795349992330213744895666316330838765476511937399915942951612536441655165058 (-102322266372919252912579287/26247700000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3365448337790762105238250990334819093504131258889447589748920073132303616822692479643996573453329676829919901572976441367929177013998728363938172573237828613340813922757190178378686816908292294368289730834386875620851012446500975741752746904269068 (-508708382987518161826310487/131238500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2926592681374528806386869163404426672943587147231156110997627760944582147994479672542020707012790589185565709311762818735188615114848537532980202547026637917430917811122189529872412222059679036694829016466473305481472249992057047648481051042001162 (-510084269975372292324918471/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2105779848261003543595531889985781903133053430509468211279793174355807508599677076485504540931103828663988457177647141079029070556097279154327745834320477024872398191247319972842841369666666264443103283060281622268494638851762946287289173491720459 (-102295622999928200326040781/26247700000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3303874043185421648177073922537183804361157140726039726010737753183575543378484164214908204869078864241981399344333685040424621385213447279537336071603460190474129045608252371051280053671338360534975690820559583735337241936407480837363471526342924 (-49940104410182491408591317/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391812182183280483986858960377186819078721841986891499342225778845192605117513183291470748522549581428470635511700032804265869040538711291264197206825474515254898773112070860740217046968093278265172963755252424826547339165698735820711730711105804 (-512693434299275519220159621/131238500000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3365183700967956513700903889468608660848821694650908516317477176799797462629024894434909262337227525795673741860158043410617332254867944430015538804514727684883539775201113154576844891117940570378645756471656656311310181832420014978770309576323203 (-508668373197220006596375963/131238500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3361616130917846814075679248320865872567749094210358625295660417353007181457393142510493039884344037914058652435419246162661529742353873105219895118362054144724896760165029440879055012657387545504326598983335843294234690537402296220993206690062467 (-63516139489983120888259941/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389554929063093012899747859442666534721584532591839553885653367732434597115102743721087646110386678098860649103749538729632459505070342740416686276123490202908563834687365691663779233559754742408377076551459091403186127882176444849197173577998467 (-32110020968684593876056843/8202406250000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 776 29 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2895793591553821974466071136797933378925560281403238546730328707266931992010227161197442890656753155516604174686000333168547446893849466849286550815891820824984764490116198758806990884380136207465667193855813494694727177868762663390937564312047893 (-256148077002078587276277093/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1840603697694962396475981311460735915436114318171761628300748470013131946452217361658564447663636155760566737141220506351444659289447038011948764492874302364899802111449451731878250571844068249024213317522831307478171712272179180686281126988812566 (-512961832379974956107246559/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2395398387138707526158743348817751495618014742567792177245728192227848260594495168461379108082600356652889826355941318150816057521229645114293830863245422524494035835844850083010070345503347232513355453605370981101735898319795759009282888910733589 (-64116662288693514903210111/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1434203194996477797139187293385812366334297306066643862224182898755416066008856959119339317329865462996802088558876977594374614578655759565821039303707773822150554945745286735009414625842265995670631984477749115952046845271717533262904926237430038 (-513963836980008390815067777/131238500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2875167443346139380366122570163500666508114881159341707071942247765104139615454714095515738431853887739353877529427459036515574161780625881356561846621243834155880975531983491823370534880576410541820417743926475159160754150057623581890402908848407 (-63784343985947599043317917/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1876132727925474208137779187450738213183968151194949946634906968099535380187448039893030585203912634305469332237408592748998093343152570710364785019063204139383222399151679079094306201185234273227134103985981003519732862620445154035208608691765527 (-127916602433964493227348813/32809625000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2531785589691792729150237047087264665492313896957171368377584171980681676716713397663435287240110160757341140077358052405006329453252623895595706205610477659193747171109901301031251118934045147397781735214383625302597332389517916435635623571296535 (-4125866501081870317366983/1058375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2400993346139589522783733001952401062637191755784259206137379082225574899782635109537804135019584984466215969141466512773990907526765956854312154945838841411041404373998581985580139947498192062757615300827659222356642635950807201052999737599672599 (-128243024834859809015684847/32809625000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1600360060548331859382704814489485248064292739447154636302703379509705822733584415087025762314749763506450974818912991664547510404573204127310727460662478299171341899512085738988549977074893098566787541084695748783004017002177006903746895739949336 (-102511149327747224018181237/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946971953418437655236390360305441155483204872689693023439701015713613783379518836889452284841411406124141793104555076108359271889107190465576545826798347264648142129043800610811956251999735389160938356319903716483248463987600650593055843283169560 (-995950055434843750146279/256325195312500000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3084035233470550527086129470503371782993566466484993738301293533811922988669893730996159553535432988047995726112500221855965658948577835787837271579099316767653826118229958898508993963298635763553140137357237428479681056346626117308699410370834563 (-101397527872542735296139513/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2793998563203428617318956765641411160478612347959654029163749750546722316243706206186022316107954433484740201496538195828968251093250638360752203079900897682232450713084516653833409995101847123456913370495678330813996463546254249460739581046456451 (-8032057803006273769290093/2050601562500000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2238146628815033106936882357353375972768744253933154132116910068698848274718271280704628460465414229667834089049018863238571343618439756092942491306119720569097121232092418825386343809873305599202272227698783042209021560366870240438149978501222675 (-510528830626378988989202973/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162629151373501332734761973643391861569659796856350382530589013099879989883689615275636664567856297116968737176603157958566911132481924729368441402120149493379734950400019710079508906730500613456541226250720071109795429873363849996152567935602964 (-256693115552588609784011541/65619250000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 2847066477006130117261118272993967918680103595099107344254780025111048033363569518935406147563734160255266182615719808018492689550633306972747228941464288849654425562451825024754452895697858730608502048149309532513686442815436545110517161769251077 (-102785262752504218128312129/26247700000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2605556906900644830114478099379731591189102748713876012292563145749375851998141467376496226295001277389045191374156653493889981298099812925984514496367068580791904183702875541877492452322040780827179431794824576425268411090516459793529992675422479 (-64206685956102669462365853/16404812500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2230173949636338849321056078657561364142328763444902216083468609874260774500174844735237883190223457565431442150041424135345971074091730089921660809233342428408790645697940403511811398193687371131574116424444073706955070450546430434061109245051151 (-513435367631543015791754667/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2125639591559806489031592316879372161184784316250654418469112879132029153586125288122548259058774657822021204409263376666264337170229109243055922091112311963165201134553057023525252390384797633295067221718606158174447303430666895251175342298497295 (-4015512816173647451430063/1025300781250000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 776 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1807355440963672222332385869766674209770304840140953371843361065827236353566148171358215711860992970014172704798025391000278205353185492212574599388388133233664224405569230923581753628658798127623099040439839199236041125401712603661347773100413200 (-512230079978382735444111477/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2122158940119706084545986777333352506288695504191464156671484801763920832966703508511981042224423004586198741562547760128350808710638051051230174287035577808220624524933575804418862893883328561272115658630419888935223818945080534998656139913654544 (-1595339193225440609964633/410120312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1368621658139359346359735391920929518091783036631798035152951538798278693399207563574413929980448435903250406960121261594266779730753029671383011286468020823682200516571447996621240602806307890803486072719069378343686523529572673410366667716575504 (-509618548516392223122083937/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2166879515682766123247933088405005553445434092926770609963831582208777338769116696515005732471155361210907390007751942985168263883434276589386963742944686005458060616683584408287505501561212950887193572925251500861666813138563573430157345970200848 (-510643051939254667873477839/131238500000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 2452579007218339153911674379198140562381327119900558168549628123925511717293900961028275578802628922527881118684178311298150184398217597677676653757762967281875495637106926201374324681391132020636277794842560502194282850259104911947661479040848133 (-51051616365432224479750713/13123850000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 776 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2697430659088991467616871368673949130469119861828919436250452239334739226100027959854654722402094927924314891511187485796655630555359565008461217165331025811439791396777133854161006416523028139073301331294703288464648572577392413701522428416934019 (-256719698591728123360388307/65619250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2254503841251377644701046645205010914668158995697578003875889704660086337109561106100563607212268338027801787797401914821985889580337354041281869212037925132109728689660595590836744021399263928121025586428380706413823132454249646898794720785600643 (-252798197026729855592783061/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608632357578672251904581494117605442892581628825996973473300140222484306665035797705723637808950542343101268378240128943442503721101904884584277201797522826616009611091849074528195105019553210729382795047366891841936359289217703022754024911511830 (-127331019750419939899176609/32809625000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 776 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2614431330843661155042164837072835684749521680868895809988044332361761070078363124347887213100962902557942016293435880354921104901735931662297902562526613563007236236553946751605636422364110133870981340638361267191527483664845078813456553256313111 (-511569866090156567101881591/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468037690012302621222825148329113523982327707268540333266182970329898836348477252512743143270345092701807040756697106737354970344390066600380307483081169406557409540569126231332417122576482285500646192785561125596655471265889270927387292160229656 (-64256579442035357597355489/16404812500000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 776 29 4 :=
  .leaf (decodeClippedLeaf 16 1399731045053577996379160185962957765589441520862308908544049455474200730522707810945380841602775489198600272386203536310874757791848851707403086523478924545452089156755807308319752843989811133466775867229212098008124495159807232841598750893347077 (-15836556758750036463303117/4101203125000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree55 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree50 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3378343235826695981504710290141239091896255751495848635651362169547323466054846506417210641534448585350667210875560137030754591138231585226550271420558578522623482108168065088712240292428600466562544105757188515068336245138618700154795661775864090 (-31916095062924356876476137/8202406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050617630940818683208058203148086854025392977112007373285749860470587845942379220144641508405568148646241137149124387049364009519967363991461661537279164988165392605478545984342886784458014312274741882057964837748296946652957098241433943409832065 (-253340626232001415060158561/65619250000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3381308652917199569786862772928064174779386407285790624280529805622544438784096310336865813328989662661736288534484911813914521238959810764890579839174056739550154963109623836891428556267134545142801352987688260657421840742263271024587116863348865 (-511105759546490385728159643/131238500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2242440621734356376322035339693131800683146465942317114285127002119843866868012869462283406968368680942616220917245696189361598536564000724059387613519102008197577857144994952178990683065637549927850399129763543573871036270428367397072193611981082 (-127202563459005965564007117/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1848384332848603703713178746093280691866689628037354269243871366573600425358021905767716790643188937064806559748136697442886693130262401922667766352302322428309594215234661037213271826983468208390864066079828178824067545631366520725091861061144705 (-252408875608066177270487169/65619250000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1898021839741833791480693941051531048300119841017935982409773143485204704709644139261145682158597995958867998151074619854573673475893495422106482626366234627253106949294526813674892548463794199581108510477582363838048483834803666993227313585832209 (-50974275277820639810509989/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1619342725526828733122708509309140191261430043786874878160410149792746929725847440435223207606168030059121518110850370742764474392947131886402392264572121472581091340704425300086466238291058092663629329382582353408663652665846117288853087674663186 (-509699165226742864897331421/131238500000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1767687839853372364331442725884301991591370503524428301714189362651306460952973365196722817051199557992024135147616481549776341344438867755553988573080984091757831307434038319392560854226165111002815836028388503275755619245738601007429972950323473 (-20546060449397971109258817/5249540000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2493665254446165951747810223212228051386577171828222995970234958482028580859578554285512499564759828646320365682187484530461539736621614855882341663648582225245393451867649772666432247916279282633491125030522098192017778477027113950055239909548306 (-509695757413486584690409431/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990524975282459327415099913807493964862361513282169685202127608685991078958839291084815589537259437072831732881476655111151821897383342666896961061675085052471068863512330725009377540418268662112521787760477727281406522056229204399347760486621458 (-248478666088614802430487/64081298828125000000000:ℚ) true)))

private theorem packedTree69OK : packedTree69.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2235764949503651782825171612870390566205188514881476027925770204997068089529632883366964760940165518517274908851922396007392749592524183497885218913393700212670487135628816606652666780666265344595921548613790062902436544253469589579662799540359450 (-3989994371657850469209603/1025300781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559997266839540972708659385272696136015893709662164207978921174400749274557508264201110535495416382069438468911906115122831490047633671086585688416805204976573657057330679139230685669890776636952461757938171537481195818057530112708379465105756442 (-2039586674996535324869151/524954000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2199519758894889850738964525816276079584247651983565641122861423899965422231036440627614242289644393919283174028629045740880129639419667364544102616109205839496267471120080126404172957295564379119283002514519999758365739934963055500834330961625370 (-128459700344980858960567461/32809625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1062642781193545453099881477533708783672091844269079383306561210313388480006814920136423590903122368126322657288649669193659366148323631609235841892960283462828513733925782725336860190346191262494542363228999862024199686441151796579330175303999618 (-508749974056789004006016231/131238500000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2199581985013952613288462383807983505913648059885578956078164719208216158749595678499242539890685100070064767447966072484322950721472013797853250899155747747512760973843444977216837068208504141173064243593235671212631770057173769892346964750037274 (-510836235790667400105184797/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542678870541469512860625690753659427205410944854243501821597660801022548283946678164900288062977509773396527039461829069639113083625033548762842710501157490733194714551398075445536172945560873834033382730228866292961096741836351492239690619347226 (-10202551808112258197349/2624770000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1025000381091781529211690538601497471586221506799195814302399693109102742942010842716199227909253435036755702137679717499396167648032672194342229442979206864530946311285727999449125155230979586652332709953339802088546840727782061436687997040955521 (-12757909440444628992096381/3280962500000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1148069214598581577277664728591475163701444775403460253669881900680417907823235880399174643399362769473845154232102393641834017065637036826603378470834001032146919283565459932582454371810341789901192990232215513742932182939206097320122649691631889 (-51325784840661178855038519/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 911928776598927858556984306857784730761165276020579652259850349311998039402118027094648518434877790008752082967198410430776945514945290474724715783314023678109586755219791907477973959396815364734978599229630744861985501195991768946899243600834834 (-509854052843492758971475833/131238500000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1388955481636180943808979868913740631620095935686719583749494408966135172881312390568669106202115531232082180259932444764324988047164618407202614185027973776000386695071476140489008263814677354388485125640240257310092470501156394437351784143581457 (-256237002827512323726105333/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1059380741648504334347997200683308442876762002714176290250488145499990357996252840749767792126970395780584155630170739770261064422644326368563146567930572523606268180179368795539027675340968547752966170535785232648800345656467020573005082803380497 (-509537058673588850538379599/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 736406632682231015758587136101488391025664731943611042124161224777213596722095202200336495763353270562774139693105753752082336940622292125515149540305591409072816812987708415315224128156979797589295572429867807484955124909455154907719083051606290 (-32061143303166711146860149/8202406250000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2963049685629260642270513424450698468783440433767126527811920748953906289958271936023288111784273556547727127097708827080772555996832226461399096293652346979599506385876706171366770844988037371484391356628511660584978640633012928027331211879727385 (-102253673357970105336916467/26247700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2793734864070153550613041727273885096109049336225424020006242160907211173618121140204383870744798106147142721595568537791983678108152476308087540671288870748179536895503191072624228375405875450776548092909110568150201215658246273848771836097847578 (-127492815573269534011911123/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2307627938285062549492179067522401987084344139420069987521054952229809287242273251587880084297784278712868422095265173927029493276708962588637074882865386255596991302603330096509745245166605545182039829532330745613510097239357661512766609024540945 (-509212629740197777341392757/131238500000000000000000000:ℚ) true)))

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2621850095979661422372528111547253366156123978171956077771594054800721782449707572203491719479788308174445125602537727929528250692036935071138384415047972882107032569463008311149876659724184884916814319682587309214261402711366574757054544595202331 (-101203014565569684463778799/26247700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400106760689330769380347393136326634278835728334480441795777004312487993307159951768588155094685655976457248154252553609901200192568765830509519091080402846613097515923430226650364754433248925616377697887100417077294111025046456502886663415672961 (-101253132450856039860379287/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2213245866604973063963699058179696086019749792434406059491364934690417364247443858872260365987297801244002024923948107996686821174281849234360643183813402895801461700845043076387254529443392442766102001381697592204690113221444987905111072343236882 (-510283946132629869806014989/131238500000000000000000000:ℚ) true)))

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 776 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2084277559422545005906445449722108144757479592743234899514897782440610708863680260199280875216062990998155990538842019720478841609504238605833837711921324923514751084450694570477574599133328983131863308836053816010574702381597069128600821391470874 (-255917289984569122408147881/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390578752446616939311373419988849424261372274365976277286554156423369417554052594425790266276575374147667041739938654351278103647110120596482438815527166195182393180876954618235314434997898054938809256387827934470715485094968690195123178799485058 (-501431719152092683299761289/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1559938895666322381911903873376645856484270682124102830102005136370398909374957729716211345768268515951865708733244235809193756312299517884087944764475001127310798230983996311055514799917215942854687606886100214157414467299569082586529726983991424 (-127016394507202931062984071/32809625000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 776 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2801857938230626762099038465458270548346734822644892571535232875648175668193040526290342262346926344605156037683819902180267794380475191762947663310982376925610859119135229470723999659004662669751956344066212259889835629199872615096346356162298138 (-254423798498709166443918273/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883057408820157369033932497771170165647761215968251145579967597879740594305887043006096524138508819981222994605388796209552824199717135467631417751534349858596801814215782403250718939245288008738244793161369941238210387507073892700860116258820378 (-509866629296434110208340457/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1523340560761931388906758808004237994338073611945086498164047754757261852738374245762691970517514804273229918835128240668219819671478786068734674210203781030310210876859299412411915864169289966947147325113988837961339573551037672629298859895083137 (-254904402118063142779698453/65619250000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 776 29 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1870212989737234078968958534263731488998280392292074431459349164908575103699613809145477121445683887128105670987968276932001395178611276080537862663760390649190092596917077768469333542849845397257707186975768627030456999662898013477285269284798737 (-508901612588499179138513883/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383731951876755047888051493354073130330264454381909351988656770934893044533951458533328625202426046926149527765023485169409045543765059859580403070023676612919739321097563685367203678406330373124970787031858880992557285230174104682066890583388434 (-508365022407107448874780293/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1021705704741722967769726843924425750103825721328942017717471710379597063639882135345062689049881722389844616849708222868022527127920709452874666550673162452240538556435083545602652076671508827240734394947353666196093719827837842049217436579602699 (-102268915719713573481763461/26247700000000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree82 packedTree87

private theorem packedTree88OK : packedTree88.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree79 packedTree88

private theorem packedTree89OK : packedTree89.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2856946025984108788386261648733826770215235318538491036102685617020278684753443257578549270745422125912511416823320145798324088950499595640346630333632302479046134600387527528628774255622011815454953189742578315211257169948343391179784059928252698 (-253876268722113057517026327/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2764280968020485420750408108080987357735806152791247469768861243201395946520656985314525933767107300647882982018473715560561812325823739694528955590329596106440189069737615052675808382159537756135080524885586887734999365218464298057062298422374529 (-252289944273356825422073673/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2360563768098744890828549952248600224360311981292224544736654951131498561286085071533299038539248998926908686189066750716945111536410976465995143329621109857414638154021592868806554600922607410481294934365427680981011900207540730281536658728358154 (-50818909970091383090261259/13123850000000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2054823428950494601494114519492743178152874976385385499924418606465768893032558722360433200403686787865280931440173311972122603525539928493526452520313700926023176916990973095790293028771376416296229822912174070610849445669447254605344642816188689 (-256078007050035913176725259/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209153488283899528903234554352017723546558287720952484618158407473012047726441996225665115490056897881845471776154343201696690605135429134718539209678297337202909421448983265348440553340021772810363461505001313058571578881905829452688785255502098 (-64035257345463423151827303/16404812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1903456375692356653549614301423780070804009768236898900301689870366440766671976487549132048540743735086294157295953026517085064775562133105631512225473939255062856936128925469240541252150446995924029714430690093935448806137406118808050457494753547 (-10121501494536783615243/2624770000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 776 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2215609313064389291345298107682499555962297263484106035097850123853988739969022404845036117357435604483374975655670328066188799924953912583001813865968349245692469068332407184532641140711422163538750352041878995569385638168047157728571676899864705 (-510709985141138401526843781/131238500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2126607391342103852217150178114355967807195754968029289832865089584849859342614186645696836454377714743089606978849796258891161039158683426734055446929939707652373422657859036365013546636166096421328984813642547637288635093381605686518969242894609 (-63591713130387233605899873/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724628303151246470558143947033777403804432685879085613980134123391527286612121125207379912981384653528345841812508839654340326729130011255844419263576778339180632350496352562857878699542957862807383863397158590294369237593092977074437867088892178 (-101762559671312386393975833/26247700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325126043712096089156977839637794086780107323269387644424586039903156428007154794691948558944927815930360233521931700026439925556465699534671787012012995664984646413421392291419854031231945622435221123471764685060744554722735654394616295193121035 (-98930546175541189272348183/26247700000000000000000000:ℚ) true)))

private theorem packedTree93OK : packedTree93.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree92 packedTree93

private theorem packedTree94OK : packedTree94.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 776 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1993663176366345987425405929573862417585498336249512171861972316996376944068548714026898225532392349372348179364912001054785021788197627608527132808513478764881591919321493759480897224898179544749048116890086766630339748746577351428886060953751681 (-8249919955061749587146817/2116750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1392699545693311872396619279984764189165756114027212197388009659099073962904726376827132878202216018951091418176189192449790049143542425225916916438311937995873489945866760536024948819557026083211404616846725669634758516020489937112261125560799505 (-102248929952909308248672909/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1120456862644300696588925963019040090496327040872347244589649656421199923911482509181969676873359728664986500507528527045294377837073326550265198611676165436226419011842306479740185457309190317521163031729487629642584139167397725817887591192060178 (-16443912098272745575313397/4233500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325126043712096089156977839637794086780107323269387644424586039903156428007154794691948558944927815930360233521931700026439925556465699534673367937082584878306569182810668177970143601540723565203506095136029746247732456080203708705239225959256331 (-19786108958618879060325747/5249540000000000000000000:ℚ) true)))

private theorem packedTree95OK : packedTree95.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2311076187342528831642315725387552322400078907273729977734677183436634996753955065781211301193208040082041801252715315217181314060210615940290065161331855640419287275927813534057878990366112547109148350086899727866156433410630734975490952695308417 (-10239650295143603118357/2624770000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1957495735847748889964455273947122388048509059716437596380036432427566751704172664462057045308371469585066491096681551846034645697593817848515428411691454545141617614349775140020845073525687431515652825661790692576787724533245518933708870630256769 (-253785547844960068822425867/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025675949001563003076750327510092910630118117411418392371857047170618224735694676404338529752214965637837525525572389032416318488490875207080014771664280921146546885490246908232305343919236302881200804347075994734535085002352556690555816767459457 (-25051959427310659412227623/6561925000000000000000000:ℚ) true))

private theorem packedTree96OK : packedTree96.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 776 29 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2131869496606901132815573021973337236540057057160543299750308287956698151053139225758861642912615907674780174196929557020136907018980750675651159516096976055774206849698692889886461629547293212935131173775951229064419684545362081335917781897789713 (-16452295002855426684678729/4233500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510751662075830813286456723915902469953121744241802418812443000655257340979945596135067035209887890323477699595365405198133986060870847528300470154795432288463435085283010626092289673345417847340159278423658958135127775973028207682593968710721810 (-254320300051457798260915959/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 697767077906506610070119484950010179741295768376204784239345048608760273513663821800734523499978591223662861074602115207489948914953654432542424955134060255857383875478043449906876477964448252808323137564138446552464195372417915696721243548156171 (-510980423365126266115518939/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 344994133378321052636228396281652478239247840644093436730131616598769768231447265477002646541073641028088792513948796500583545531748492045965366126718174993545323033237744824426421329793465966679732141377475350296288602455442354122375533676748929 (-100600043747185819020317967/26247700000000000000000000:ℚ) true))

private theorem packedTree97OK : packedTree97.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree96 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 776 29 4 :=
  .split 1 true packedTree95 packedTree98

private theorem packedTree99OK : packedTree99.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 776 29 4 :=
  .split 1 false packedTree94 packedTree99

private theorem packedTree100OK : packedTree100.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 776 29 4 :=
  .split 2 true packedTree89 packedTree100

private theorem packedTree101OK : packedTree101.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 776 29 4 :=
  .split 0 true packedTree64 packedTree101

private theorem packedTree102OK : packedTree102.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 776 29 4 :=
  .split 2 false packedTree41 packedTree102

private theorem packedTree103OK : packedTree103.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree102OK⟩

private def packedTree104 : ClippedChartTree 776 29 4 :=
  .split 0 false packedTree28 packedTree103

private theorem packedTree104OK : packedTree104.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree103OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree104 from rfl]
  exact packedTree104OK

private theorem numeric310Signed330TailsG0S13Grouped4Support16 (p : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(101803/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25401/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25401/8000:ℚ) (101803/32000:ℚ) (101803/69803:ℚ) supportGrid310SharedP101803D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101803D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S13Grouped4Support16 (p K : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(101803/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((307156657413/131238500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((30260368813/26247700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(6219835070157/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1219835070157/5000000000000:ℚ):ℚ):ℝ)=(6219835070157/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7067055454403/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1219835070157/5000000000000:ℚ):ℚ):ℝ)+(((423610192123/2500000000000:ℚ):ℚ):ℝ)=(7067055454403/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25401/8000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6219835070157/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25401/8000:ℚ)) ⟨6219835070157, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7067055454403/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(25401/8000:ℚ)) ⟨7067055454403, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S13Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(101803/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((30260368813/26247700000:ℚ):ℝ) ((307156657413/131238500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S13Grouped4Support16

#print axioms solution
