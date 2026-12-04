-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:19:42.189269+00:00
-- url     : https://prove2.me/submissions/0c0e4438-9511-41d4-8295-d0edcbafacc9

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

























private theorem receiver310Coefficient21 (K : ℝ) (hk : (887355589/778100000 : ℝ)≤K) :
    (0:ℝ)≤(209817/1000000 : ℝ) ∧ (209817/1000000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (209817/1000000 : ℝ)≤(2*(887355589/778100000 : ℝ)-2)/(2*(887355589/778100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell21Anchor0 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (3/4 : ℝ) (534021/625000 : ℝ) (726983/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(674640790821/1250000000000:ℚ), (5406839158897/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5397126326568,5406839158897)) (right:=powerIntervalFromScaled (3/4:ℚ) (5397126326568,5406839158897)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1132408854461/10000000000000:ℚ), (1134446771803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11132408854461/10000000000000:ℚ), (11134446771803/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5851829980533/5000000000000:ℚ), (11708517973769/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11132408854461/10000000000000:ℚ) (11703659961066,11705372552168)) (right:=powerIntervalFromScaled (11134446771803/10000000000000:ℚ) (11706801999688,11708517973769)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(4270395289311/5000000000000:ℚ), (8544335731957/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2023922372463/5000000000000:ℚ), (4055129369173/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4047844744926,4055129369173)) (right:=powerIntervalFromScaled (3/4:ℚ) (4047844744926,4055129369173)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(424653320423/5000000000000:ℚ), (212708769713/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(725375015649/10000000000000:ℚ), (45436378539/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8544335731957/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(45436378539/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell21Anchor1 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (1 : ℝ) (7562997/10000000 : ℝ) (793423/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2098169999999/10000000000000:ℚ), (2098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12098169999999/10000000000000:ℚ), (12098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(6611136560317/5000000000000:ℚ), (13225708596043/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12098169999999/10000000000000:ℚ) (13222273120634,13225708596040)) (right:=powerIntervalFromScaled (12098170000001/10000000000000:ℚ) (13222273120637,13225708596043)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(3780515776293/5000000000000:ℚ), (1890749024159/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2098169999999/10000000000000:ℚ), (2098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(396608239317/2500000000000:ℚ), (1586845152009/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(1890749024159/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1586845152009/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell21Anchor2 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (4/3 : ℝ) (1545621/2500000 : ℝ) (801161/2500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(9247547139947/5000000000000:ℚ), (463209465321/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18495094279894,18528378612840)) (right:=powerIntervalFromScaled (4/3:ℚ) (18495094279894,18528378612840)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(970146299131/2500000000000:ℚ), (3887568815411/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(3470146299131/2500000000000:ℚ), (13887568815411/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8087365363711/5000000000000:ℚ), (506059945581/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3470146299131/2500000000000:ℚ) (16174730727422,16181966473728)) (right:=powerIntervalFromScaled (13887568815411/10000000000000:ℚ) (16186666063002,16193918258592)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(154378944001/250000000000:ℚ), (6182483138991/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12330062853263/5000000000000:ℚ), (154403155107/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24660125706526,24704504817120)) (right:=powerIntervalFromScaled (4/3:ℚ) (24660125706526,24704504817120)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2587056797683/5000000000000:ℚ), (2591712543607/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(127803870879/400000000000:ℚ), (3204643820393/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6182483138991/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3204643820393/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP503D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229969035567, 10229969035570), (10461594429642, 10461594429645), (10694862744162, 10694862744165),
  (10929760849753, 10929760849756), (11166275914187, 11166275914190), (11404395391432, 11404395391435), (11644107011255, 11644107011258),
  (11885398769351, 11885398769354), (12128258917953, 12128258917956), (12372675956895, 12372675956898), (12618638625111, 12618638625114),
  (12866135892530, 12866135892533), (13115156952352, 13115156952355), (13365691213677, 13365691213680), (13617728294472, 13617728294475),
  (13871258014850, 13871258014853), (14126270390652, 14126270390655), (14382755627302, 14382755627305), (14640704113938, 14640704113941),
  (14900106417781, 14900106417784), (15160953278755, 15160953278758), (15423235604321, 15423235604324), (15686944464526, 15686944464529),
  (15952071087259, 15952071087262), (16218606853693, 16218606853696), (16486543293907, 16486543293910), (16755872082688, 16755872082691),
  (17026585035486, 17026585035489), (17298674104534, 17298674104537), (17572131375110, 17572131375113), (17846949061943, 17846949061946),
  (18123119505752, 18123119505755), (18400635169913, 18400635169916), (18679488637244, 18679488637247), (18959672606914, 18959672606917),
  (19241179891457, 19241179891460), (19524003413890, 19524003413893), (19808136204940, 19808136204943), (20093571400357, 20093571400360),
  (20380302238330, 20380302238333), (20668322056979, 20668322056982), (20957624291947, 20957624291950), (21248202474055, 21248202474058),
  (21540050227050, 21540050227053), (21833161265416, 21833161265419), (22127529392263, 22127529392266), (22423148497278, 22423148497281),
  (22720012554750, 22720012554753), (23018115621647, 23018115621650), (23317451835760, 23317451835763), (23618015413904, 23618015413907),
  (23919800650173, 23919800650176), (24222801914248, 24222801914251), (24527013649757, 24527013649760), (24832430372685, 24832430372688),
  (25139046669828, 25139046669831), (25446857197300, 25446857197303), (25755856679072, 25755856679075), (26066039905566, 26066039905569),
  (26377401732280, 26377401732283), (26689937078457, 26689937078460), (27003640925791, 27003640925794), (27318508317168, 27318508317171),
  (27634534355443, 27634534355446)
]

private def supportGrid310SharedP503D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP503D160N64[i.val]!⟩

private theorem supportGridValid310SharedP503D160N64 : supportGrid310SharedP503D160N64.Valid (503/343:ℚ) (503/343:ℚ) := by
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

private def supportWords : Array ℕ := #[962695476881707545620181241081924694737950873941429569886385658838090792877903849675257347816704821104196252752295599853748948191939804585322871291671698325236744370582644866053154426933410181530664874763444928406971048168315970872810128226506050828124793707822063822273170451454937461394068650566974142764319193025182267300755471618320474199279178151447904227877149155122928286331059959909127585579874624931762873,
  965995971721255354882795771319445520190113942795430156354342281530395700769107115924134843188604479524391237002221565013890266291898309214211354882516339832798742328866453205198649179043403966274049934192175726887746015926038479887573349972988893137854515097118263696115613806191425203566458750497900720059228693818041299487241075734817049280919350102014908507392471026442432519194653863615728131038903809583964787,
  956107653340261690061831202944371922351260440372100258157497998476809569679861711453516020342925570366146767420455252416766547249428607093003347055899828641260459009828536678562031618030194721460236678102286438443148945808226558425879690162014849402804428672338946602986542727309667144208460377551572154999136019914237822694419511391752992860767699857315356497750340787603135593326791887252659877597413542082161690,
  876701164384926940108946186296907002522228293670197993159170414514011933846107500503807054147055059328255207950937086061645307315678247674150954816741306855339455430291655679008055255759157384878185004728292047919336499535139827900817130621037832707503656597513329604517341662974903231866729474517062426245204406894920227788224711539038894897002394248994427792038652669649605521378922709680638097930550872948983402,
  873492451174980579656776706976922268527591714679953178057264641648138956009657414307494127884482942262056369241046656310433188305179244318231829602067305028448006696227829064782617565861596025333276620731887169200485897792228520258255376247624105199802509409959418508558043591089898665845984695238657313304799212771710279685748332046991635777907158572105044698494968634454592770083763634201665793966442663993124208,
  966575352738128748832569612875457100145383570012392532718775310543154069947704806467372005847175583887379053214831913486246316316947275418195889952755855073434176367644339849830076474949182708886741663400527600338673696090048115766479425428018260492154664346037204098458386846814435271717707540271466437705515250088243411775840836648991030061130826552983834476868255606673365085477902840729103858857527583604199672,
  1005488157733290415680340634406635822385853706191269574629961132483433597968708871153941235147738627596448392607065607320084607919827898532801980574350270198832819963289864713664021392280893819383282076392314516083790875316565464741755403958013986948635347050124885730735089628292757943563022165525770483832684293570369628233235062953514201338971976082994181147388889570742966749629056129287763306549151704396543448,
  1007927434329002546925800114180025925933532387546113106736116239261864593488547832789264579679113219965200568396284163698900756008638781493578228360873147134349959932779307013984040635974098398735817736439607260275032965275427743242089833969543068774452283300192676769611937511037144069930631475168652565195118027373748073177843096554638283315315298148541713640958213133916640534304836705097016939981034597695792750,
  477765226780944006440168356873569624525527170552328092443330034373359898338209467506123238907024204179075870523155590020404126399959639295903666557232125780474063071563583606568496497543049738939261277291035860014475087294672766485504541042396636240949880585439220843922979364697655169876239812490073231206293610080562100401496628773230776655519467573042301922899297674293350174265302492963397163321177020116502711,
  456701908894726678121225011686859730894219118424266474690836891258281423219481062446269344999910326913921253631112403530411592757859478256157889248777033671003480179712224158756298328765531912549554057543013060515552557463924779568003689645525203527917341355225247638223847875226681079624196993881794427902690191761905177676476821961941138682945986807272052771782273853750653880757565302234871709633827080037229143,
  905327615796709417649487897423572716828433028563243713447979849904530582951631500594209066527789987087353215691971153866831511756305937966366929543045882757600416021499557716859594669081214204230556835834112487162160324266388609065536845550450582597087144194524019137404068269508314156551556874688752827090903002041831066835786917169232861969450039187777409432657416716551767807215688299409083482527696920999503108,
  971620554259416490877128364045291020439202365126300156650261915126394445359067913793564665583830693972786169997737827207571151683447830784776182321717168654885154807943364919546959764093496695390905018764023425794235041125294161685771941025989138721119008094117450339466837402604202284162400114521712098753657377266836211873798513900565506217332236744673777934309997142612181437448097453328278654367554887149397813,
  1018771746350300329144034263016073232869672129454366360830855597319270161821579393211679728025173062087242845440790331128062501698206796558180216192556262799473118562962340078638848245844212309984198299126520744589253177834667304970604733750687376570921490740831941257636425940521056664352849263438075991820527402380681973009349349426204188273240878878920792247267711253429714462861247222700542995844568489443184649,
  572816461472478692577621499694110739303882780053623960982202661294246518327783389609652860001219274299753651076417575841944626671272618242256822627833347644052098429671808482167121086280969736508376888085278480639107159497444597149834756775599818441401349155729115862459094224359650912997081618616928629222513305516284455990208622447103861496157776115735306422779896824259321765832605053325063458672045795579681488,
  673305640807816044947475667146641582459645064677684408822257134649758165794374207854302806168673111190576760624873729966920499073717378924489421971350868714678963668008569691736586719479941909366326616537040228789870114568959824831665676788384145676294966469048547992540223630956656927798918720337344649641259785424209194548904548581647078688351017043735136464800250884633999452576521207886801910344845265086809123,
  618387257284668524320644472860176076108608341894950609030786846993008834001321732364852579430536023725183056050897407609665095030126006787953597846567291349738736809954397478342290079581350142090046558352052108122484535940388498593101725182411405143262183630406346084268014090360964566551080344500737892034134088716344966313986141993264911576467648276166553337690776625177642237369817357111138844971751274051058112,
  1146682314158688187042836874743608775624643812693787979981155244361197948705864973130129920267392134260409441441754998500170404592868112744705202482848737205039060467648318630078964788416309606938414105860326397798338055492415029886150614780522067883393671794716767171473856583975491817629231534835802653251493321813628259064653930333563367345155092221662263599204613384877230546025071497015147994818960913891445512,
  1186694550894559017147269675593325544112893474404530718580489023954234596215516663355096311631835911616341470789900057189300997278520796751325217712959411215664799917861327287305720242444925174915197098611214886826627701608152335811715742068508747552180547997513550587501301528155754890058268099370530830932107969461086576772250716215604563608223720106703516656207716786923380914268591289120197921973227559015405218,
  575236193393705970577370491972045904303747899769788583127090495001877074843666521934785081365395372534448483556206311011496119306188442407173982699268301983049049409279866507056663637441056129058097392773633747040478045630368906619433141300126119984694629455688646648985232602371639933101409367975853149843790576333414434537673495876637260906196061420843754640025122932797322304013342923986929541636763285912096175,
  583845055316184599757458289052913105210555866883781050986273947021568310900164711601637970020431055637481088031902294148254279714881543488420819415118527906021630324999445567574195821426595958387692010815345955677668842549926653500238584577367353880196077237815473421406380145685536682181673481781879114335633941441447144139954390480490446074337957417904098895505828760109098168691239862066300844299857614728299753,
  1082619191366950030034874962319420392600606515380023616065197488563970506278909294742298706841217763698398439704836723932016364069406453991181145238049372473908852431850230292939608028395213210331923949354004543369884715534363307129067080395014683184129044675880558615820743170899617865844915677430263429938744330215297852013716831380913977207138887746299694061847626383549536403020580627551514758724274898175754760,
  574105360743338725747713041959561932103080601496318701312901836072721784858843382211312139924276713602152234633902852148387577150254516346076906136483082962288027048114990929767332628888429391888808140723276722101798237970975746547376393737004813182628094384642660089949502137698948369322034622848907256566192080088749045747202060974281376955445707780425855136031729972526052206188123647031720043910130288166149070,
  568629526694694011813006051343549060973691391628374737500750363956495581436603010095785271393677911340279439696978855594140157562579696473147118168480864398849609315839309909287374386733261204161871371216764686278775495409532722748653160422427474363867509414940181051118935766774386941005414003549740177792752287050941687137072219675858278176510573748457388705191821280702250789184213625291173717603150091176151010,
  992775571962006451474796720688950385223180019657555579279868676151320987099618225181517172629285998024013653988729829620176150458120101643760500436188061904456687894677960986195170287228490375324615022623599695640718710505237856325565272111282599640595462301569194975333640660901293867155950460643607254003582143597765679152015734311111866233512880919163279491550476168444453800886285001987044118811822478805506048,
  1081549906396906790666129297481543082215645983291454571272981537783166640214625762797356611798661111178105914646043420906388134872918725236615831702741698611470165671042041413046525289742967047517316814640892639051579023151165748983297028341213929637241498541269942568464980299740777866429721155156759821860245384874297378908270490995266411037670307891656443454154272743781386605770439692751258149715047963639022780,
  1067612795759162510532088027648611124151187765985785874070746256352547768205639474679817553154609093043572290509695754640781655679338230624576293754872937884224209372853652814253759974688132645436943485419304059638189124339585663749436111227605831292112230370522241887953980249452065534454588383436664700443982933566621181567253652901961187976379638239409129798117709900212484513277096145992530439163141133496702092,
  650806022751111722334324509561616212888999173984273631314587193047503500963376672383549787889781260313257194631599609313255590100185856521002837048547075794299233301387125845890445878057383101280329898451957937293847045565290441246761051341409837973395204000463060434845545411424299910820637897194858716064192678588998368899883232192368804211130052813225924388139892877559592431287286217632259863821817350859597531,
  1092889233569358535623598414056564785615442401906398388872476368635078367150273134039977876633178823616903814487563520229276044622739182313305969117905797012347731158877452510199572572338314803993777213572662005300859165783748276759024564263734022753960344978706420086751437797079797403485583505629060900652999863409698848711641329453870134622895750061168804220787186635304900446660592692207091808104177388380027883,
  648933594696385928104817723768288737622908324274016282474645737296105668251091802153723941193104936166466269192073888133317354237905614269672353145575198034629539700942613794639418107200442428720780726541877884518716137813714634762888911919843722925166511463190820423376399637806981773058819820859805154961313187300337198138651975531190125830226156082092030602679084448608750159360774661570634210158914129148676810,
  614719334713010242350443990996515176974092096731802532408638131405734647842338632894456700092692434592723693028799202204863963842272587446199682308791972257596048605844903537258731875159730871038871298898860308217686385817523101284332155109698329787446393128485480797342137953001340924919728397497525602277688036565913967737427742645298898816984596728800084268067432635164990435065698105761238684581382907943200594,
  1087953307235643344928508448904902845215482855385391831992785979272113238281309440164823059428457880417606470228831507208123659692396755701787642051004189896179732996535946759169522737615474402982978980267792109023604547767252192544517619644942597393146222355552096562430573909882416299451696280767028449088366434954203009794036300026984150000288667600924044476688057881603601642917334341109881345414865501853974166,
  442630581599589752273796699551074607940643402083788462473583986467569496355082929040776888599126739995283279958890306529023425383446716531467688175193168212757233719848553123809387793019717045012601972919740912960825584389617828799312220517007170166480542888922180743147525870952852667186870477245157877847114280647932940683926030249377533289648478196083849934078063667253640272713846738003024615567771540342476317,
  926270460448133509521663322062183839111038271997851059869263914321666117172103537581390919210304683253194685923970608187355128004409999549612725508413385816502267222505086080442831911122601876753886534505551064118689234190802614151154564123301865116240201238410299637925315331375018768717240885916233547955435289294878374105273046815440375537037630570120243763558722532832299000304351800573700112597513121814786224,
  1194030125154861441363626797328615149372129828123539551066992351040900127902409997675621033048845189401241445067552634453562876176785917689697804334353889671422234164241377179851953147577089849931805101087355835763372296884476331089535633975525248274985617659637871875002287669591629286008060141319620863691776795349331107774624233231515509594441197952005896148477612458052439736710835950461157839033017422084845321,
  742195607731675084226674743504838409488327462005737959572930539579133953821633022034931894051720425360503843521776433385152918217718784529841472624258864465467764307649842738295752932784673854065986901683230724134879135686888206741813669807570533767032067148967836721457682615166489193900078433326739434715439536555003824574697661079686650187845350246806151802011098031048151046028423858305710422071936142732706995,
  821479008517987647070464342735200594144132742482482290624889669595787198356569353502161743891933502333656670114910896622332917484785219348361136512177248814551845578538247794548051429782406519774373405683875713148432352753478395581219670448847735829956889758164539875170854963218164883486947807508451547134815108997042640461450284018142894075372238627128911721185306225452433749409239831354786350044345188296745840,
  1074497934388909219062774759763969506192400115903023069516163382021118691543104204791037460234648970371856354016468612761830881253182297137351257698940723441308511694939621927788677569247805813307872249896825283640545185262168473056971694603469290614485208255556057753037666024964325135856397184067400007025098483821855198219579083990818975737693806516832765998452568031297431693642352476713642854962674978550221522,
  191336219568292908873477257975832149718485127384128812844502429266827599602400851950694509469770186302582166876242480095801510620233251545671608696386227805928238083915117649047012713755154349560610193591674857654443878378639394474864228015922603669617156707881165789393006847415856414561392775011127811586583892162952533214689047201306117056465087593820742804884]

private def model : ClippedChartReplay 64 606 39 7 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968371275461/10000000000000:ℚ),(36303432337/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(36267441663/1250000000000:ℚ),(-13461345143/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(36267441663/1250000000000:ℚ),(7197941281/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4385847946591/5000000000000:ℚ),(395715801583/1250000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4131535110701/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-534021/625000:ℚ),(-726983/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7562997/10000000:ℚ),(-793423/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1545621/2500000:ℚ),(-801161/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 606 39 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335415001705649253124768162471211399893211502928375725864774305905526621866640625894557697733852967146306793399320033212030587412073752001682337315124159528542052805368538769609276193790850183843788675548979954657290141275582670447928316799164672 (-1494582835986403824919797/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334260471472299606925935308592412286498602881401329498211966661762311142841099241600342986856464000095602060695988462508225925355198694151797556092148879518518279502877083976850036378339619151966192881816428515491819265825983607333729302298435840 (-373516375196396091651351/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336053594322254650064365466834094386500331089237387088248189050987696211007374566005908724728584523962966048388191687070957840076210721219334746432437409729174808329849196950424574486964925033798928217864963695763098719323562936515105674632306944 (-1494868997637135786215439/389050000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335953443871104213323114054939685993441351743423734008978798589796585949783820023718145814124093289334928385090733291706531548773191264846745875050817538776137285076554452067024776047413750319515538687478442639139989326657721217003784172882124928 (-1494824123014148225450091/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334938967987776994280856973439429283304092427693083801728088431652145716844407906315436885774364857375528083148278389036575302961827609402173325241668932893976903432081492471218079145050362305111907903650057955711346611223466006913244114662293632 (-747184789880253681174381/194525000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3322418182027230517316748384014782560802630841266736118248755231336668708632780153902295541778602057228114714917902134068308760294931334277861032826700946734679895885027302829988932768233830402771459705262642853038550639902279950519017566554235139 (-148875904286082726634449/38905000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324521706158421856327059416451305817194352560860313736345696952224263747174262768740991095310244747787974767064120028935306997778390104138433061189463909297540958014662328724956391924003673679912538147948460401045911004172016282115059573986619650 (-1862127048217885885525377/486312500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335054668456960234289529272010606438893982893051049881573375564421455805316454509571779182767571691508417715735784001235369119663591949353661907503043574862672414141198357332109451527021392450516878373016438109468381755129416311374808268413059202 (-747210687315836923616409/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334026231418413459706817033290193227995794813883171276616532794327707747562293490345606055582818469551212725776181816741294036517301609692097498490980044533363101898722234326143227446444685604333612719803756749123195273336352593812558775496683650 (-1493960550175233502709427/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3322385571269145400540326662993077529981398734897464800468363570856132438712115150220250236560949898998840565402832254409959256506459809718162448920852796120196871775361887504001446637980006017465011871585921225277730032754084804824511023507513604 (-1488744473067615716467023/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321742628814999689900639585845064828050803472741150195268223723833237675828725834765812970900718685674641403972832123900895003919084617943593896594655502573829999605317654815064994906451921987059451355087260891635420671458394639809181047702102276 (-59538253972411801020393/15562000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3334526202266223127284034664277481126701470753117274222723328608653356154647533350648966212050344613332854903623053850137882773404529202159365223668907209384160713339497849006278310810020649908903613547599202218097612321717152151462455938465489027 (-46693269702660378382809/12157812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3328539705792860073973971906358803656247402350139878599202452627289257487024533985464133343816030883360740538750438847674984191197995410132648191732954866731455629007139595091713067295349557604452020669978130336606310546296758060216379979404878085 (-1491502099880014702367529/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3316513577106121360411300200989100149323253110873266983312976753170848814612376454835066788278317997293948144883875104943715703235463334033470909667075590872911337100402353660245670364556459575928512502121339343757224907566789579380053461658706181 (-371528302809849258845991/97262500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335695188546486869569662294392728574874519327048943120805843576841236867523601309705386993433077320925417485596291720490043346814643114793533897234522181975711086953886886949112208214019634867946795715563626414489116618734929911960768845135589504 (-1494708411553241714599869/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334785864125134156502091397806116362603800667663800705745904510895165568674156368167847290694639008179193466300972135675033678258727975388463617588374240521995440944988949825195207109964320098711954589480471450817770908210033305796422233237692678 (-747150478517245956141429/194525000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3317315483982469248715137311434857246881219150172759411270152739801722113623379083171331897813405528711682231238436200457865280732923113947841114099030541959634178239376135723714202383790472110310200128047034306448038849715309534083144500139229447 (-297294506785944878369019/77810000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328590471262116314941960952137510052462904444022721459835098977694674833847643605458875878076294751160074210289954515718546113610870546736312697656720364889034860808378634569543961475785580476171858568433803044334469095882340907798916235176632583 (-3728812142373246021631341/972625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323126007387440227335397829878150853507913065816100227296543130495873435484897995113875487681956533064527640858553117517488128216881087184676194920611993324813417634391916622743216424891476814934759099651533080210141347343653820423320979949994114 (-186134531565930439295559/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319036352644780098019277218601094492541263657248584721138573569552334337616355501538682805162055400167771310657962762309213631200083768142417999469718775300183532509985529326523438928361840888241332235468748798804125632848162128996118832152338562 (-148724366263644549718107/38905000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286784078475538431152910006030987166409428220093507725181842939933545485072123620615592951047986766098857450903990194146152025255471457693925541988344182860392504486110594829027854429046374011202712206781665008046704757022204997236594175629897858 (-1472791611329248959419667/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289331911162183043185245334085948140026724358222209691819842479524044612932351061897849100164259347315639840873143542979585141994607978174313038162357462694964047373682254031638363608774177129149892332295901206441064738086494963433160541086884105 (-294786655071472770369519/77810000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3335790311939881337559873409142887894463043741575222866543447484998462633848963059323661579218593507128899644799012084106156122509436374737334262353723454090775885540524954204550383908156543790433081412287801435972851182283343514467542308908638474 (-1494751039061444459206419/389050000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3333541992917157058960758324780583972416576286892091342866821763920972347541553228352487172158266900698125511754196452065079153985428590107755519400388105081719590848157753077582497919516926629196134658867730273150973158850533205146932953747497226 (-74687177399328903315147/19452500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322021357027680230255921174202803072208389245263350697768051775882622054151664335695910726528413456656795176274756892986381183657284798975836679722182515540421855439201643445599394899112151286742631825699207243758603925903136843182052051559325962 (-1488581272055842314696357/389050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3304467001578251518128027242140972700073523604264780625400455694167962571780959861601528835128610977613916803827197311590586252626033564249562089034884634355501815722490907491500244523165395956339693920180564903129628266295008431302900194661986433 (-740357597488369166996871/194525000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3027706686657101173594556990862008129943186213441255610210016704311594881279004522989732008229836346163367874507256152854842147362235344141635218466222740987389102648931906096500942618764426749434725522932840806283912894763573699012221829727568144 (-2986979099723322161909763/778100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2953278882589787039541614048664783860082359281639561949379929086524787433438614630409593660539357121743854290355288687931249985465400073249730189402958057940669068298842670981797933025550262989467421456229749647232018178641406704406568335308882193 (-7420717727407919896696677/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2472156427827930939676840933755841288397678285942538650451752379506555498805988247780246785283288784302335012609876048074702154606973134114354703964576721968743537418484583191906183926071759790134293804971756575378545631823801359797766605414158608 (-7466985701713682733725901/1945250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3334856451309170131221709947189469821597830824020605878949287234230160012156893382963441795637088092252667583541151010303252024518199954759332670609133854939632490221547956268036354662133097091827838429326835374390089990007724649063741759730688267 (-1494332551342504755278751/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336121290296907180062190550349970847040419603588402325396864536890911332300747842113897804249103484104393905357400541804302303052399786636494760296881618816636246457502706656649213230596746210194677804935815518175209535625921101918311331189960975 (-14948993222236472936064273/3890500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326494552834887466673910377568146109106698260556562042247406753316390141769546641313359848681050658370496573821538936903423368132823196693397258795810517976675802601562576836362583479752387075550961679464898887339200997184729275873014598133186828 (-1490585619048351012005133/389050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3305495100006689549100309122373393959871054226641196893783395853185717403062751381720502187221891485551749433147201617375352859199861549741927043028225878903028712880389092737736305588436363764144912221059699030426574593442240089323205215846518912 (-370293973756234719013779/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1425235653273784035980152407249064239946774032913174498121545952569277926477655504469917704677804837882310231641922085506943298506784470661940581661150155068107598316643517522657843254879032117047981028034620366165657148001022046106215104131014786 (-3717990115563412758809631/972625000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334057722158450299999926548961329201552288391827367616343761983364589059258919380866051231594580471170104520660279785607884276560155718263203669496590042789835343194253594023281137707793027552897622912945757319079025548422185546825981020395311232 (-1493974680475905363928833/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228143788361459036087904866788595584845062488464626687340706104979731129489995221151273293718396761302156274538066658999332693684576146404496788461072525245584491512472776786209133298026365389107315623053016196205182773259023416974786977067135258 (-7470130253792960947117269/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3076124728317056083017542990328661538261370754698761272225245670576650324976121658800512398841292128865822588105661064162686001889590759999312384496546681802739821109491638304406154860681662646011847693204304817995155434515816097936510770044940557 (-14948828933615010627084339/3890500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3316976040372745838932000608414637437753879134562435182591445478688061460731006686637392663677512767856641727023245147840435422898978261957127742301548930488789321690334051075159266618642785080270311136122023494316590923992132183352484252655919235 (-3715801151219123439710499/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420714233247214253400543183106885853592891826242816281464925590750903646459365528522544649627757652744930919899651944095588816407710696874411102068643914805648948466606139329196437750918126311522573007491643514472442065852193941363075283113812247 (-14880666278946216436085469/3890500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2210550530145932157470034371081861289928385064593771321001503563340792713685282357333753939517333634108213825602842531745603952489994882343030375642469973677765781637205979658363461496563946419375089296057826976615810128699395238012828432483324182 (-747286080998383433789187/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394952240600507267435512857220716068545678606686558900822521930010992496928379587924415270987807843104572120078236703759646278606200408138789251988644626315462845109651305435389804753622602592719176696083671171712572708236826623695643913531420801 (-1863663679130931645660639/486312500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3073583172940873448679990543231616002723275010583661241346165222520724135510809528388233538340400769732973407450705397513004886583420436890455118390583201020033940232357335795099030667963654987253247613435125464579474891045949924914097548755726617 (-1481627849368363503965673/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261147579944213196872797352347904597169056876805940272458266954350241470915538450913123617044811160244947551139951647997598962234450367364797960616058708446952314450033983631836181958437616736545855087806005697253995466820614570656094424056201497 (-932806928622048115481739/243156250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2347222295424326674299144318352274695134112578618224879246007986792733483101795495672483805473225270199500971269218335714833805935729408493208994111331476386423661365680531772595516080136695281322351398596789932762492504696432907966687348927422746 (-1848954580248295850681877/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1204941881808526086221404107747315192969683547905219569283309920342467458503838405544726285841958343088630162628592148152950662704301479230088937296530088572525459776952840966147165414451688959441777824842835406657387082453425610661987569722003738 (-1851191213110896163670241/486312500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2489462842537568345827649973667125691230572931922109508983601292374010921179260320739410642965734583625280689205042864155058789087808381627199561415800890459056681417183218804786005412008485208690934935211376767827967064071656447931429805303324953 (-7472156423631097019915901/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1852013946689257859530601917789436787195629822400815328452431295178596864712814107838566244288389568240586833524864813147569573199742604280441660596013776541407228753223990869480359172819925907079385229811206696961721306371574045854469857907368065 (-186219017822383981856931/48631250000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2837570911890532940975259984819719709316459068162620878057141496177234351639804141581914066680780277436471278748809337497385393826252704940890859766847288861095354795222320271636955237944157967631673502877616306374895166688580512718076753530003722 (-7442814422935972673224977/1945250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3320938377714828065909133434386479743332201110744807351541912184412091755619742964477960343501563859090154513274252732842311099587476869539333627062115493864969524194742405761427970796476371273949696626266593136881982142941922961452876898839892234 (-14880959658775203899301447/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3061141804074100789138009818266228483322756347531828138051982537127586630866057586762379398994215828336558445386267270796589042942613416330215883333824494976026409137615178928992080332604380242183923551220043496658426702872261160586320023470952718 (-14786065063218749128975509/3890500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3171898695916146955488676868236565872308915907137109296886598527588942550024382183967422768296221557550214957527427808875656035746045934236851187016196339947306276783766687199333244293741551325382404678358257194920154253101091150387683378483007617 (-370469753016652502058339/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221311313603856033348288534984725152485526336828315789080034584313212121576712244332903703542944513761084951808302181435040235796563277556944229294114118091243297246249335188276339824164914030772963009326673219030371906649298295982886242995179792 (-2987431754767626573991083/778100000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2418946532202285494937183649284520811376294978758795239810009060229933410511109392607020645680906041792607716016222721499009559516064317127887286358529248568609539179041273236660935440547693667432458173278827962644391137272235548148546794532049163 (-14868158597753848782442221/3890500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3289566750295491401741017332835714031087842793631770542240850538966428148826199619649962176179625404629294263804197058641016140488695663603363785588554617500004043901118061849888775056448186940366744680534820570645543123948971273819576412175929621 (-14740385138190922574808399/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3175895805911619578844220255966274208782935520706700754794958141604696339796427974877132601411429442671626823932900072503151089795224846655360926108831759717262775346193106150167981798663859749058836353303816647431043889186326577944701848648118402 (-3729702862467459458163177/972625000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2633730700460788189910209506624598787766331839769197242487468160361848862137940963746937252315427925881182594362568394836752339999591566523686064170825677599921523714006349490387585480631416427052195342542979875768928088307985345425824703610318979 (-7470583714605341835626061/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2617997025514712030022718417038730811177383535928095493785518791224118863835190058046728510081343253272416635979429632298355849011834805014944469941988769901511789245688794891027026960720543864413312133852575727525823643006603884485092332427596044 (-2987643136529873030028207/778100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2660797681765867664645166022344916766575412768076653496189236053687773129641008738270928153968221787943666503066402238736654254388054157820508195558554411716217091693980036232542054556585078594547942699408777695734057164565556289292531248113361164 (-1864045322202634203634467/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2589760016052113700415792287309421293564509255879176645072850322409245631734144675723375402429822971299008583728165218339378153781392223597428034603195334167351145468260580331139308707055057184177954603842046727739682527021428571337910985295036546 (-3733518032915080413338427/972625000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335254005622799041090786730338154521822324055023262014272212636487369833145760974380364142065263486150463844244432344869823452866338550214754629813662068939834926913528377578209111041210392846419990385794323202074389563201935974920707177645637762 (-7472553548813215080270159/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2962905203300904111348947860212222274091777171035434237744483182328718474829283373513613833970779488186391882574716775791255848681700111436851647246451326803066555893575845016687973804903929791186880238201262148106295574833017432503754447682859297 (-1485014939120073870242103/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388834404149752844164144922644767401851151081736563937182836271535257274933989053784172232365179808417770816322394692056231195923941868970859864375322948579618534860654301601948893263135757717501474594778434865248491611945515746373997619903991938 (-7456019291209482640591137/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2484576021460072043564111401205480266538503497299311313818154461881813261382966776571260565061325899018079413634721733234821808724926958697775898843096959847773965571306183501227804166404681936463067142045228743642464861220751567635318160670814338 (-2968816186994582178889803/778100000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2918070464037611999043495201894807557333353699805181273891443935899207168168090466170927631945761285387243279930698909442080357557803287739968561807144933095041538705356811510921270861374722749955189883460350356608572075242284099706909624538964234 (-7452421065986716107138219/1945250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3315286948966717226429687589161264478866498666169904247710883238130392550344890170847597644942367389366933470527074751218924607029629952486222914386140027641894906275455977479025897761109915578048904723366278922783567749946932381927159144107471114 (-2975481878770178859757563/778100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279456790162538693781426292481083336467221177060888320351603029288859358551157348128860513847640874310900877146609167696766214755956179404080916225680484139449705550887004996676672732613328834003836384050244295847756123032922379940789569577095297 (-3698394572897634611606439/972625000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2998391386329298480694607365612812073043662633076570676953444368136573449395976284790975239263580446038382382481126567780943010169019474319757811616417828950084188597037008984435628870711838042036083590818753234312091005953666895951149905291489552 (-2988513423232051707649167/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2997274650193379465978012336041852037185795289732095966739851521488657520346545444951209234668666633181214075173555032657330001111170126221506840294853653221380867610382724520990964510686556099247538294317259845439372126129345322244930374086025488 (-14791175593099813886353761/3890500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2640519624749127038454418534167098914926319846943041445014408794025971950395479437483293509401403789769424738076962596805688034433986631845267651385825892944162420718779633852904880029039384571500392118133789758661843827328328937386892907883073803 (-14928202681972464566308263/3890500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3170699755664797980573126638776488866507182405664522486253204548274439476971913928916835719340207234415156862586700118185236291651685893947438728728966891314753944233810171658808608853230438927637570333889431097487840853988777255528542544137203979 (-7399776586430080811397459/1945250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2521859651129029369728684064404787970179996675623118722698996370498795840907119979013269965046142031838512564511668361295047776851480670213102557737595866464519622254744935779683483070842348484108171540373993145283224752599574272596983091677745280 (-373201502796654109627557/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2356758493752874958510912563140114063994250195669479307183478072643434623435080258226354130053222328853603617705176505298943540251320267182015915179498859122104069576082327544952296081795827099127173086987950128573750680607031864773969131736772738 (-2982982118771768807496309/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2253599413653124305792515290829710386489658234030757650224741785676599054755990982689674696999380977760209011790723923762008685988728603088677580436161462866380588063714999269302313408834072419715742188026724159468733835938808984082019900022804610 (-14723409883221509341534299/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2599675353513805874956548550318235063131475402145831362949585389321332991120055724421468076904820059248058174592442961377555734032091370679710633206653861429930454348638628116115746533444656619673902939477941874234829945304684810398718596929081613 (-14916686042174099332411491/3890500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3329272093409358426213935236248265338021908414619117991464328242604910916212456827173153223416763860388465185998679843591858038118222596156304227552907430919280179259518247657023534872120214053483408616158877176052497458601332204572445886449475850 (-7459151192321146313928417/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140545379489569245618529411508144936481690150896428354342274014866906383683835021811799297062762190268201364586595547814013120673498138347363502459237503116597592223717715827881077111935542835531191894483633572939316793266452912485353037610659970 (-14765229909137882978292627/3890500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293402317222553806569900037525447018912775009034357546841617672024993664751146568209510791043854235744080306243594585466105211390110350246061517936114225849139142016196642366773776993607792712126729005213341946364690930254502154346948339307188354 (-1475757164852738473509411/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709941469074819272238407573079928373710385401958324978505112747569694843904208804375236528188706434521974074881426433196678029841748657839053071248598805296978536644935295208127623248529843670583403851972320316996897809161071637793534198264856862 (-14938897344497572356772053/3890500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3297199829582873323604380927848485463474161095106210862418807648048219996958639022706562315365272563921723889059906222628057303462587016463326883954375353003577122191583344470435841730172352673472098782596652242410903890139803760246906332147175554 (-147745883320178996803893/38905000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2943666965831721615672357344399638723585679454195544070970590307147692470689220848548906744669677660441326479057364991160762824151668237538793365192613612404549999431691395663364504320842449131223956747896886713602332619249498112164869812477915266 (-1494619864787698233949977/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1661800421832524592770117225957616787756871245152959437516497356247266020380219201161526667126994919880743716546423387025857584688060957945530356037137306650600055376277413000924066135015782370055425575024873025849941464539967893772838941591851138 (-14699473205974773782289369/3890500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1962759950913987517379878770807039381924961887404852465061070725073947959994071397484888573493228433690486641958269676307094026620921848102050994683608046744252483776852083067382374813336138012286745582956234533719834147291154952889534014818037890 (-7449959850652503402290523/1945250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2249666952141333102849693559864857142102903482969676459940415444721919199097954492272408607529754107607789805971128662316324079217952204031681072591243045120479645099412734746133002782683200691127755432851304504477519408137210065797771790374076708 (-2986122972598779723935523/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598722620207226769149662515083784243313895074768688929362658994307335018332166603173043135141741092949225422810965830649144695387293759400287880983605341983430872289098839760620953379790061627346252769211122442478421251649602912196633390486614146 (-2987441406912169536860883/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2079456663128367110284566585258558548178654753236509288538889278168187553592559332538475124421387067001716476311337057715265903073982562790707212192904284552636660574807519323103015206830614331439722791274011088206480600596936496211064722658705538 (-7469254319076174949873497/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1861648732653072822708258253246728929160082646937290975160025122940346673865069070089713288970662464927064563490988855123047235993823506971102669770416127561132610640591692109611396646203253533544740694477908806671790074628442508162873838139924610 (-14942093241466392312466593/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1255028281517132184447272769305572528163727758539267701724611807312924188988651494217157446197513855003931742493070551075603832098512129005115062280533751023364567011618128627997792484321628613622177656556605062124865888743162389956083794874638466 (-7330236926037267326578677/1945250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2786769523915588701853570193494926605149182801935196279448428318575801717849564822498043538065468837115869005971308293452251018248968936845477525076679564548158208267087808740792072826769170781884115012477975224792866763805255122422719432701030686 (-7347769257914354793745449/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261084546370276897330924288341941213099448688314353050322553606641473596812558773335821310291096414395064793565811980250727511896967346187006810214298573433175713865708069614356146866962836607226192656758550008470913699056506779404773858341040258 (-2953792971606376804687089/778100000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2365469342966834042532922396239721806752239987094080099057672669148817048285721708608468387627943371160158920404184792841526968912892646326158226608382881148588431316142980632644711750530255183188624670371304300017710328805987179483120530402918686 (-14733117098256641679973809/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408009321528753847162856527932321019675345509665751253358536385683013632261803241815843539757716304911292915351785415418368152309128123387959254338408924999635412232713400982245121620577592058069633840717145269115564812594738591292521550873219358 (-7365799824147584985182187/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3026218573373588915475759045373340272159361150171458875585917760327043239388987957237961443748283017770234811305077454232517416558365579506493557409880338122647475288994085979828654597188452543724601390526237530458505902353387458092666446557782146 (-1410792484806403778634759/389050000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤606) (j : Fin n) :
    Fin 606 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough606 : ∀ j : Fin 30,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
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
  by_cases h606 : j.val<606
  · let offset : Fin 30 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough606 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335415001705649253124768162471211399893211502928375725864774305905526621866640625894557697733852967146306793399320033212030587412073752001682337315124159528542052805368538769609276193790850183843788675548979954657290141275582670447928316799164672 (-1494582835986403824919797/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334260471472299606925935308592412286498602881401329498211966661762311142841099241600342986856464000095602060695988462508225925355198694151797556092148879518518279502877083976850036378339619151966192881816428515491819265825983607333729302298435840 (-373516375196396091651351/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336053594322254650064365466834094386500331089237387088248189050987696211007374566005908724728584523962966048388191687070957840076210721219334746432437409729174808329849196950424574486964925033798928217864963695763098719323562936515105674632306944 (-1494868997637135786215439/389050000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3335953443871104213323114054939685993441351743423734008978798589796585949783820023718145814124093289334928385090733291706531548773191264846745875050817538776137285076554452067024776047413750319515538687478442639139989326657721217003784172882124928 (-1494824123014148225450091/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334938967987776994280856973439429283304092427693083801728088431652145716844407906315436885774364857375528083148278389036575302961827609402173325241668932893976903432081492471218079145050362305111907903650057955711346611223466006913244114662293632 (-747184789880253681174381/194525000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3322418182027230517316748384014782560802630841266736118248755231336668708632780153902295541778602057228114714917902134068308760294931334277861032826700946734679895885027302829988932768233830402771459705262642853038550639902279950519017566554235139 (-148875904286082726634449/38905000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 606 39 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3324521706158421856327059416451305817194352560860313736345696952224263747174262768740991095310244747787974767064120028935306997778390104138433061189463909297540958014662328724956391924003673679912538147948460401045911004172016282115059573986619650 (-1862127048217885885525377/486312500000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 606 39 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 606 39 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335054668456960234289529272010606438893982893051049881573375564421455805316454509571779182767571691508417715735784001235369119663591949353661907503043574862672414141198357332109451527021392450516878373016438109468381755129416311374808268413059202 (-747210687315836923616409/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334026231418413459706817033290193227995794813883171276616532794327707747562293490345606055582818469551212725776181816741294036517301609692097498490980044533363101898722234326143227446444685604333612719803756749123195273336352593812558775496683650 (-1493960550175233502709427/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3322385571269145400540326662993077529981398734897464800468363570856132438712115150220250236560949898998840565402832254409959256506459809718162448920852796120196871775361887504001446637980006017465011871585921225277730032754084804824511023507513604 (-1488744473067615716467023/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321742628814999689900639585845064828050803472741150195268223723833237675828725834765812970900718685674641403972832123900895003919084617943593896594655502573829999605317654815064994906451921987059451355087260891635420671458394639809181047702102276 (-59538253972411801020393/15562000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3334526202266223127284034664277481126701470753117274222723328608653356154647533350648966212050344613332854903623053850137882773404529202159365223668907209384160713339497849006278310810020649908903613547599202218097612321717152151462455938465489027 (-46693269702660378382809/12157812500000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3328539705792860073973971906358803656247402350139878599202452627289257487024533985464133343816030883360740538750438847674984191197995410132648191732954866731455629007139595091713067295349557604452020669978130336606310546296758060216379979404878085 (-1491502099880014702367529/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3316513577106121360411300200989100149323253110873266983312976753170848814612376454835066788278317997293948144883875104943715703235463334033470909667075590872911337100402353660245670364556459575928512502121339343757224907566789579380053461658706181 (-371528302809849258845991/97262500000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3335695188546486869569662294392728574874519327048943120805843576841236867523601309705386993433077320925417485596291720490043346814643114793533897234522181975711086953886886949112208214019634867946795715563626414489116618734929911960768845135589504 (-1494708411553241714599869/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334785864125134156502091397806116362603800667663800705745904510895165568674156368167847290694639008179193466300972135675033678258727975388463617588374240521995440944988949825195207109964320098711954589480471450817770908210033305796422233237692678 (-747150478517245956141429/194525000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3317315483982469248715137311434857246881219150172759411270152739801722113623379083171331897813405528711682231238436200457865280732923113947841114099030541959634178239376135723714202383790472110310200128047034306448038849715309534083144500139229447 (-297294506785944878369019/77810000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 606 39 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3328590471262116314941960952137510052462904444022721459835098977694674833847643605458875878076294751160074210289954515718546113610870546736312697656720364889034860808378634569543961475785580476171858568433803044334469095882340907798916235176632583 (-3728812142373246021631341/972625000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 606 39 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 606 39 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323126007387440227335397829878150853507913065816100227296543130495873435484897995113875487681956533064527640858553117517488128216881087184676194920611993324813417634391916622743216424891476814934759099651533080210141347343653820423320979949994114 (-186134531565930439295559/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319036352644780098019277218601094492541263657248584721138573569552334337616355501538682805162055400167771310657962762309213631200083768142417999469718775300183532509985529326523438928361840888241332235468748798804125632848162128996118832152338562 (-148724366263644549718107/38905000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286784078475538431152910006030987166409428220093507725181842939933545485072123620615592951047986766098857450903990194146152025255471457693925541988344182860392504486110594829027854429046374011202712206781665008046704757022204997236594175629897858 (-1472791611329248959419667/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289331911162183043185245334085948140026724358222209691819842479524044612932351061897849100164259347315639840873143542979585141994607978174313038162357462694964047373682254031638363608774177129149892332295901206441064738086494963433160541086884105 (-294786655071472770369519/77810000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3335790311939881337559873409142887894463043741575222866543447484998462633848963059323661579218593507128899644799012084106156122509436374737334262353723454090775885540524954204550383908156543790433081412287801435972851182283343514467542308908638474 (-1494751039061444459206419/389050000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 606 39 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3333541992917157058960758324780583972416576286892091342866821763920972347541553228352487172158266900698125511754196452065079153985428590107755519400388105081719590848157753077582497919516926629196134658867730273150973158850533205146932953747497226 (-74687177399328903315147/19452500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322021357027680230255921174202803072208389245263350697768051775882622054151664335695910726528413456656795176274756892986381183657284798975836679722182515540421855439201643445599394899112151286742631825699207243758603925903136843182052051559325962 (-1488581272055842314696357/389050000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 606 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3304467001578251518128027242140972700073523604264780625400455694167962571780959861601528835128610977613916803827197311590586252626033564249562089034884634355501815722490907491500244523165395956339693920180564903129628266295008431302900194661986433 (-740357597488369166996871/194525000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3027706686657101173594556990862008129943186213441255610210016704311594881279004522989732008229836346163367874507256152854842147362235344141635218466222740987389102648931906096500942618764426749434725522932840806283912894763573699012221829727568144 (-2986979099723322161909763/778100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2953278882589787039541614048664783860082359281639561949379929086524787433438614630409593660539357121743854290355288687931249985465400073249730189402958057940669068298842670981797933025550262989467421456229749647232018178641406704406568335308882193 (-7420717727407919896696677/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2472156427827930939676840933755841288397678285942538650451752379506555498805988247780246785283288784302335012609876048074702154606973134114354703964576721968743537418484583191906183926071759790134293804971756575378545631823801359797766605414158608 (-7466985701713682733725901/1945250000000000000000000:ℚ) true))))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3334856451309170131221709947189469821597830824020605878949287234230160012156893382963441795637088092252667583541151010303252024518199954759332670609133854939632490221547956268036354662133097091827838429326835374390089990007724649063741759730688267 (-1494332551342504755278751/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336121290296907180062190550349970847040419603588402325396864536890911332300747842113897804249103484104393905357400541804302303052399786636494760296881618816636246457502706656649213230596746210194677804935815518175209535625921101918311331189960975 (-14948993222236472936064273/3890500000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3326494552834887466673910377568146109106698260556562042247406753316390141769546641313359848681050658370496573821538936903423368132823196693397258795810517976675802601562576836362583479752387075550961679464898887339200997184729275873014598133186828 (-1490585619048351012005133/389050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3305495100006689549100309122373393959871054226641196893783395853185717403062751381720502187221891485551749433147201617375352859199861549741927043028225878903028712880389092737736305588436363764144912221059699030426574593442240089323205215846518912 (-370293973756234719013779/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1425235653273784035980152407249064239946774032913174498121545952569277926477655504469917704677804837882310231641922085506943298506784470661940581661150155068107598316643517522657843254879032117047981028034620366165657148001022046106215104131014786 (-3717990115563412758809631/972625000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 606 39 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334057722158450299999926548961329201552288391827367616343761983364589059258919380866051231594580471170104520660279785607884276560155718263203669496590042789835343194253594023281137707793027552897622912945757319079025548422185546825981020395311232 (-1493974680475905363928833/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228143788361459036087904866788595584845062488464626687340706104979731129489995221151273293718396761302156274538066658999332693684576146404496788461072525245584491512472776786209133298026365389107315623053016196205182773259023416974786977067135258 (-7470130253792960947117269/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3076124728317056083017542990328661538261370754698761272225245670576650324976121658800512398841292128865822588105661064162686001889590759999312384496546681802739821109491638304406154860681662646011847693204304817995155434515816097936510770044940557 (-14948828933615010627084339/3890500000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3316976040372745838932000608414637437753879134562435182591445478688061460731006686637392663677512767856641727023245147840435422898978261957127742301548930488789321690334051075159266618642785080270311136122023494316590923992132183352484252655919235 (-3715801151219123439710499/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420714233247214253400543183106885853592891826242816281464925590750903646459365528522544649627757652744930919899651944095588816407710696874411102068643914805648948466606139329196437750918126311522573007491643514472442065852193941363075283113812247 (-14880666278946216436085469/3890500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2210550530145932157470034371081861289928385064593771321001503563340792713685282357333753939517333634108213825602842531745603952489994882343030375642469973677765781637205979658363461496563946419375089296057826976615810128699395238012828432483324182 (-747286080998383433789187/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394952240600507267435512857220716068545678606686558900822521930010992496928379587924415270987807843104572120078236703759646278606200408138789251988644626315462845109651305435389804753622602592719176696083671171712572708236826623695643913531420801 (-1863663679130931645660639/486312500000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 606 39 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3073583172940873448679990543231616002723275010583661241346165222520724135510809528388233538340400769732973407450705397513004886583420436890455118390583201020033940232357335795099030667963654987253247613435125464579474891045949924914097548755726617 (-1481627849368363503965673/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261147579944213196872797352347904597169056876805940272458266954350241470915538450913123617044811160244947551139951647997598962234450367364797960616058708446952314450033983631836181958437616736545855087806005697253995466820614570656094424056201497 (-932806928622048115481739/243156250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2347222295424326674299144318352274695134112578618224879246007986792733483101795495672483805473225270199500971269218335714833805935729408493208994111331476386423661365680531772595516080136695281322351398596789932762492504696432907966687348927422746 (-1848954580248295850681877/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1204941881808526086221404107747315192969683547905219569283309920342467458503838405544726285841958343088630162628592148152950662704301479230088937296530088572525459776952840966147165414451688959441777824842835406657387082453425610661987569722003738 (-1851191213110896163670241/486312500000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 606 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2489462842537568345827649973667125691230572931922109508983601292374010921179260320739410642965734583625280689205042864155058789087808381627199561415800890459056681417183218804786005412008485208690934935211376767827967064071656447931429805303324953 (-7472156423631097019915901/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1852013946689257859530601917789436787195629822400815328452431295178596864712814107838566244288389568240586833524864813147569573199742604280441660596013776541407228753223990869480359172819925907079385229811206696961721306371574045854469857907368065 (-186219017822383981856931/48631250000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 606 39 7 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree26 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 2837570911890532940975259984819719709316459068162620878057141496177234351639804141581914066680780277436471278748809337497385393826252704940890859766847288861095354795222320271636955237944157967631673502877616306374895166688580512718076753530003722 (-7442814422935972673224977/1945250000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3320938377714828065909133434386479743332201110744807351541912184412091755619742964477960343501563859090154513274252732842311099587476869539333627062115493864969524194742405761427970796476371273949696626266593136881982142941922961452876898839892234 (-14880959658775203899301447/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3061141804074100789138009818266228483322756347531828138051982537127586630866057586762379398994215828336558445386267270796589042942613416330215883333824494976026409137615178928992080332604380242183923551220043496658426702872261160586320023470952718 (-14786065063218749128975509/3890500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3171898695916146955488676868236565872308915907137109296886598527588942550024382183967422768296221557550214957527427808875656035746045934236851187016196339947306276783766687199333244293741551325382404678358257194920154253101091150387683378483007617 (-370469753016652502058339/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221311313603856033348288534984725152485526336828315789080034584313212121576712244332903703542944513761084951808302181435040235796563277556944229294114118091243297246249335188276339824164914030772963009326673219030371906649298295982886242995179792 (-2987431754767626573991083/778100000000000000000000:ℚ) true))))

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 2418946532202285494937183649284520811376294978758795239810009060229933410511109392607020645680906041792607716016222721499009559516064317127887286358529248568609539179041273236660935440547693667432458173278827962644391137272235548148546794532049163 (-14868158597753848782442221/3890500000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3289566750295491401741017332835714031087842793631770542240850538966428148826199619649962176179625404629294263804197058641016140488695663603363785588554617500004043901118061849888775056448186940366744680534820570645543123948971273819576412175929621 (-14740385138190922574808399/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3175895805911619578844220255966274208782935520706700754794958141604696339796427974877132601411429442671626823932900072503151089795224846655360926108831759717262775346193106150167981798663859749058836353303816647431043889186326577944701848648118402 (-3729702862467459458163177/972625000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 606 39 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2633730700460788189910209506624598787766331839769197242487468160361848862137940963746937252315427925881182594362568394836752339999591566523686064170825677599921523714006349490387585480631416427052195342542979875768928088307985345425824703610318979 (-7470583714605341835626061/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2617997025514712030022718417038730811177383535928095493785518791224118863835190058046728510081343253272416635979429632298355849011834805014944469941988769901511789245688794891027026960720543864413312133852575727525823643006603884485092332427596044 (-2987643136529873030028207/778100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2660797681765867664645166022344916766575412768076653496189236053687773129641008738270928153968221787943666503066402238736654254388054157820508195558554411716217091693980036232542054556585078594547942699408777695734057164565556289292531248113361164 (-1864045322202634203634467/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2589760016052113700415792287309421293564509255879176645072850322409245631734144675723375402429822971299008583728165218339378153781392223597428034603195334167351145468260580331139308707055057184177954603842046727739682527021428571337910985295036546 (-3733518032915080413338427/972625000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3335254005622799041090786730338154521822324055023262014272212636487369833145760974380364142065263486150463844244432344869823452866338550214754629813662068939834926913528377578209111041210392846419990385794323202074389563201935974920707177645637762 (-7472553548813215080270159/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2962905203300904111348947860212222274091777171035434237744483182328718474829283373513613833970779488186391882574716775791255848681700111436851647246451326803066555893575845016687973804903929791186880238201262148106295574833017432503754447682859297 (-1485014939120073870242103/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388834404149752844164144922644767401851151081736563937182836271535257274933989053784172232365179808417770816322394692056231195923941868970859864375322948579618534860654301601948893263135757717501474594778434865248491611945515746373997619903991938 (-7456019291209482640591137/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2484576021460072043564111401205480266538503497299311313818154461881813261382966776571260565061325899018079413634721733234821808724926958697775898843096959847773965571306183501227804166404681936463067142045228743642464861220751567635318160670814338 (-2968816186994582178889803/778100000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree41 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 606 39 7 :=
  .split 2 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 2918070464037611999043495201894807557333353699805181273891443935899207168168090466170927631945761285387243279930698909442080357557803287739968561807144933095041538705356811510921270861374722749955189883460350356608572075242284099706909624538964234 (-7452421065986716107138219/1945250000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3315286948966717226429687589161264478866498666169904247710883238130392550344890170847597644942367389366933470527074751218924607029629952486222914386140027641894906275455977479025897761109915578048904723366278922783567749946932381927159144107471114 (-2975481878770178859757563/778100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279456790162538693781426292481083336467221177060888320351603029288859358551157348128860513847640874310900877146609167696766214755956179404080916225680484139449705550887004996676672732613328834003836384050244295847756123032922379940789569577095297 (-3698394572897634611606439/972625000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2998391386329298480694607365612812073043662633076570676953444368136573449395976284790975239263580446038382382481126567780943010169019474319757811616417828950084188597037008984435628870711838042036083590818753234312091005953666895951149905291489552 (-2988513423232051707649167/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2997274650193379465978012336041852037185795289732095966739851521488657520346545444951209234668666633181214075173555032657330001111170126221506840294853653221380867610382724520990964510686556099247538294317259845439372126129345322244930374086025488 (-14791175593099813886353761/3890500000000000000000000:ℚ) true))))

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 2640519624749127038454418534167098914926319846943041445014408794025971950395479437483293509401403789769424738076962596805688034433986631845267651385825892944162420718779633852904880029039384571500392118133789758661843827328328937386892907883073803 (-14928202681972464566308263/3890500000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 3170699755664797980573126638776488866507182405664522486253204548274439476971913928916835719340207234415156862586700118185236291651685893947438728728966891314753944233810171658808608853230438927637570333889431097487840853988777255528542544137203979 (-7399776586430080811397459/1945250000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 606 39 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2521859651129029369728684064404787970179996675623118722698996370498795840907119979013269965046142031838512564511668361295047776851480670213102557737595866464519622254744935779683483070842348484108171540373993145283224752599574272596983091677745280 (-373201502796654109627557/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2356758493752874958510912563140114063994250195669479307183478072643434623435080258226354130053222328853603617705176505298943540251320267182015915179498859122104069576082327544952296081795827099127173086987950128573750680607031864773969131736772738 (-2982982118771768807496309/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2253599413653124305792515290829710386489658234030757650224741785676599054755990982689674696999380977760209011790723923762008685988728603088677580436161462866380588063714999269302313408834072419715742188026724159468733835938808984082019900022804610 (-14723409883221509341534299/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2599675353513805874956548550318235063131475402145831362949585389321332991120055724421468076904820059248058174592442961377555734032091370679710633206653861429930454348638628116115746533444656619673902939477941874234829945304684810398718596929081613 (-14916686042174099332411491/3890500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 606 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3329272093409358426213935236248265338021908414619117991464328242604910916212456827173153223416763860388465185998679843591858038118222596156304227552907430919280179259518247657023534872120214053483408616158877176052497458601332204572445886449475850 (-7459151192321146313928417/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140545379489569245618529411508144936481690150896428354342274014866906383683835021811799297062762190268201364586595547814013120673498138347363502459237503116597592223717715827881077111935542835531191894483633572939316793266452912485353037610659970 (-14765229909137882978292627/3890500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 606 39 7 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 606 39 7 :=
  .split 1 true packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 606 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3293402317222553806569900037525447018912775009034357546841617672024993664751146568209510791043854235744080306243594585466105211390110350246061517936114225849139142016196642366773776993607792712126729005213341946364690930254502154346948339307188354 (-1475757164852738473509411/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709941469074819272238407573079928373710385401958324978505112747569694843904208804375236528188706434521974074881426433196678029841748657839053071248598805296978536644935295208127623248529843670583403851972320316996897809161071637793534198264856862 (-14938897344497572356772053/3890500000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 606 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3297199829582873323604380927848485463474161095106210862418807648048219996958639022706562315365272563921723889059906222628057303462587016463326883954375353003577122191583344470435841730172352673472098782596652242410903890139803760246906332147175554 (-147745883320178996803893/38905000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2943666965831721615672357344399638723585679454195544070970590307147692470689220848548906744669677660441326479057364991160762824151668237538793365192613612404549999431691395663364504320842449131223956747896886713602332619249498112164869812477915266 (-1494619864787698233949977/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1661800421832524592770117225957616787756871245152959437516497356247266020380219201161526667126994919880743716546423387025857584688060957945530356037137306650600055376277413000924066135015782370055425575024873025849941464539967893772838941591851138 (-14699473205974773782289369/3890500000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 1962759950913987517379878770807039381924961887404852465061070725073947959994071397484888573493228433690486641958269676307094026620921848102050994683608046744252483776852083067382374813336138012286745582956234533719834147291154952889534014818037890 (-7449959850652503402290523/1945250000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 606 39 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2249666952141333102849693559864857142102903482969676459940415444721919199097954492272408607529754107607789805971128662316324079217952204031681072591243045120479645099412734746133002782683200691127755432851304504477519408137210065797771790374076708 (-2986122972598779723935523/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598722620207226769149662515083784243313895074768688929362658994307335018332166603173043135141741092949225422810965830649144695387293759400287880983605341983430872289098839760620953379790061627346252769211122442478421251649602912196633390486614146 (-2987441406912169536860883/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2079456663128367110284566585258558548178654753236509288538889278168187553592559332538475124421387067001716476311337057715265903073982562790707212192904284552636660574807519323103015206830614331439722791274011088206480600596936496211064722658705538 (-7469254319076174949873497/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1861648732653072822708258253246728929160082646937290975160025122940346673865069070089713288970662464927064563490988855123047235993823506971102669770416127561132610640591692109611396646203253533544740694477908806671790074628442508162873838139924610 (-14942093241466392312466593/3890500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 606 39 7 :=
  .leaf (decodeClippedLeaf 16 1255028281517132184447272769305572528163727758539267701724611807312924188988651494217157446197513855003931742493070551075603832098512129005115062280533751023364567011618128627997792484321628613622177656556605062124865888743162389956083794874638466 (-7330236926037267326578677/1945250000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 606 39 7 :=
  .split 0 false packedTree65 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 606 39 7 :=
  .split 2 false packedTree64 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 606 39 7 :=
  .split 1 false packedTree63 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 606 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2786769523915588701853570193494926605149182801935196279448428318575801717849564822498043538065468837115869005971308293452251018248968936845477525076679564548158208267087808740792072826769170781884115012477975224792866763805255122422719432701030686 (-7347769257914354793745449/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261084546370276897330924288341941213099448688314353050322553606641473596812558773335821310291096414395064793565811980250727511896967346187006810214298573433175713865708069614356146866962836607226192656758550008470913699056506779404773858341040258 (-2953792971606376804687089/778100000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 606 39 7 :=
  .split 2 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 606 39 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2365469342966834042532922396239721806752239987094080099057672669148817048285721708608468387627943371160158920404184792841526968912892646326158226608382881148588431316142980632644711750530255183188624670371304300017710328805987179483120530402918686 (-14733117098256641679973809/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408009321528753847162856527932321019675345509665751253358536385683013632261803241815843539757716304911292915351785415418368152309128123387959254338408924999635412232713400982245121620577592058069633840717145269115564812594738591292521550873219358 (-7365799824147584985182187/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3026218573373588915475759045373340272159361150171458875585917760327043239388987957237961443748283017770234811305077454232517416558365579506493557409880338122647475288994085979828654597188452543724601390526237530458505902353387458092666446557782146 (-1410792484806403778634759/389050000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 606 39 7 :=
  .split 1 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 606 39 7 :=
  .split 0 true packedTree62 packedTree75

private theorem packedTree76OK : packedTree76.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree75OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree76 from rfl]
  exact packedTree76OK

private theorem numeric310Clipped331B0S6Grouped4Support16 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S6Grouped4Support16 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient21 (887355589/778100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (209817/1000000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S6Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-534021/625000:ℚ),(-726983/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-534021/625000:ℚ),(-726983/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (534021/625000:ℚ) (726983/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7562997/10000000:ℚ),(-793423/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7562997/10000000:ℚ),(-793423/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7562997/10000000:ℚ) (793423/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1545621/2500000:ℚ),(-801161/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1545621/2500000:ℚ),(-801161/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1545621/2500000:ℚ) (801161/2500000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩

private theorem physical310Clipped331B0S6Grouped4Support16Ordered (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((9237751389/3890500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S6Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S6Grouped4Support16Ordered

#print axioms solution
