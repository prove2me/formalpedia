-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:52:06.166655+00:00
-- url     : https://prove2.me/submissions/c5bf0027-b859-4d46-93c3-d9a53144cb60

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









private theorem receiver310Coefficient25 (K : ℝ) (hk : (81904297/71300000 : ℝ)≤K) :
    (0:ℝ)≤(109521/500000 : ℝ) ∧ (109521/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (109521/500000 : ℝ)≤(2*(81904297/71300000 : ℝ)-2)/(2*(81904297/71300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell25Anchor0 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (3/4 : ℝ) (8503117/10000000 : ℝ) (46867/625000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(2679224582593/5000000000000:ℚ), (5368092392921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5358449165186,5368092392921)) (right:=powerIntervalFromScaled (3/4:ℚ) (5358449165186,5368092392921)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(29343135551/250000000000:ℚ), (1175837693931/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(279343135551/250000000000:ℚ), (11175837693931/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(1176039352699/1000000000000:ℚ), (2941346209347/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (279343135551/250000000000:ℚ) (11760393526990,11762132981361)) (right:=powerIntervalFromScaled (11175837693931/10000000000000:ℚ) (11763641938871,11765384837388)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1699901896659/2000000000000:ℚ), (8503116819221/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4018836873889/10000000000000:ℚ), (4026069294691/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4018836873889,4026069294691)) (right:=powerIntervalFromScaled (3/4:ℚ) (4018836873889,4026069294691)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(88029406653/1000000000000:ℚ), (55117391903/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(46762923541/625000000000:ℚ), (187467848849/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8503116819221/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(187467848849/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell25Anchor1 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (1 : ℝ) (1497437/2000000 : ℝ) (205001/1250000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2190419999999/10000000000000:ℚ), (2190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12190419999999/10000000000000:ℚ), (12190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13356155154723/10000000000000:ℚ), (13359680986507/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12190419999999/10000000000000:ℚ) (13356155154723,13359680986504)) (right:=powerIntervalFromScaled (12190420000001/10000000000000:ℚ) (13356155154726,13359680986507)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1871302168461/2500000000000:ℚ), (7487184660673/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2190419999999/10000000000000:ℚ), (2190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(327915015667/2000000000000:ℚ), (410001975611/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7487184660673/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(410001975611/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell25Anchor2 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (4/3 : ℝ) (1516343/2500000 : ℝ) (165293/500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18628591440021/10000000000000:ℚ), (4665529004627/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18628591440021,18662116018508)) (right:=powerIntervalFromScaled (4/3:ℚ) (18628591440021,18662116018508)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(816088785241/2000000000000:ℚ), (4087787216927/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2816088785241/2000000000000:ℚ), (14087787216927/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8243518585619/5000000000000:ℚ), (4126784824593/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2816088785241/2000000000000:ℚ) (16487037171238,16494557526003)) (right:=powerIntervalFromScaled (14087787216927/10000000000000:ℚ) (16499601742863,16507139298372)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(6057984862941/10000000000000:ℚ), (6065371173813/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24838121920029/10000000000000:ℚ), (2488282135801/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24838121920029,24882821358010)) (right:=powerIntervalFromScaled (4/3:ℚ) (24838121920029,24882821358010)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2720295950803/5000000000000:ℚ), (2725191477951/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(411987792317/1250000000000:ℚ), (3305859566697/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6065371173813/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3305859566697/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP507D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229116207313, 10229116207316), (10459863540573, 10459863540576), (10692228633602, 10692228633605),
  (10926198428321, 10926198428324), (11161760163211, 11161760163214), (11398901362357, 11398901362360), (11637609825054, 11637609825057),
  (11877873615934, 11877873615937), (12119681055579, 12119681055582), (12363020711586, 12363020711589), (12607881390066, 12607881390069),
  (12854252127547, 12854252127550), (13102122183248, 13102122183251), (13351481031714, 13351481031717), (13602318355787, 13602318355790),
  (13854624039890, 13854624039893), (14108388163613, 14108388163616), (14363600995572, 14363600995575), (14620252987546, 14620252987549),
  (14878334768851, 14878334768854), (15137837140965, 15137837140968), (15398751072367, 15398751072370), (15661067693594, 15661067693597),
  (15924778292500, 15924778292503), (16189874309702, 16189874309705), (16456347334213, 16456347334216), (16724189099244, 16724189099247),
  (16993391478170, 16993391478173), (17263946480652, 17263946480655), (17535846248906, 17535846248909), (17809083054115, 17809083054118),
  (18083649292974, 18083649292977), (18359537484358, 18359537484361), (18636740266123, 18636740266126), (18915250392011, 18915250392014),
  (19195060728673, 19195060728676), (19476164252794, 19476164252797), (19758554048323, 19758554048326), (20042223303793, 20042223303796),
  (20327165309740, 20327165309743), (20613373456209, 20613373456212), (20900841230336, 20900841230339), (21189562214024, 21189562214027),
  (21479530081685, 21479530081688), (21770738598062, 21770738598065), (22063181616122, 22063181616125), (22356853075011, 22356853075014),
  (22651746998084, 22651746998087), (22947857490986, 22947857490989), (23245178739806, 23245178739809), (23543705009275, 23543705009278),
  (23843430641032, 23843430641035), (24144350051933, 24144350051936), (24446457732418, 24446457732421), (24749748244923, 24749748244926),
  (25054216222341, 25054216222344), (25359856366531, 25359856366534), (25666663446863, 25666663446866), (25974632298817, 25974632298820),
  (26283757822609, 26283757822612), (26594034981866, 26594034981869), (26905458802339, 26905458802342), (27218024370642, 27218024370645),
  (27531726833038, 27531726833041)
]

private def supportGrid310SharedP507D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP507D160N64[i.val]!⟩

private theorem supportGridValid310SharedP507D160N64 : supportGrid310SharedP507D160N64.Valid (507/347:ℚ) (507/347:ℚ) := by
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

private def supportWords : Array ℕ := #[960893242112103454792866964145735409804035597480818154985089653838311806836567048852064866038927289586304714944537050745071569147498110974704488531165382174864379657008979642095725893354367592611747546621441066242212064335649317915880067255221866353762286005623257841773952181209810367939344215387288350761573141527006482114960926942060565445694423139486194090252804685699139468659904084612032767470186068756398038,
  857023012290215361055300931871156114877482293231540894360318928422376368022436527337622486358749966344648821812186879713037838750061572120886782756012476203729547610075056711490787859624291237209769351886243834586847076432092693516234461942280408503040017703474908817719453069396180473388577774841645254774647004725422393620924920852627080801163157644852684822882696054327354776537585164228900621512779442515373706,
  875760364449110140763371143984162022712531885870321300935158782750509418067119051746657086926478125417549341224821288634903661203921238821418467678761962940336217141024593843322659575321913059380376403673125018851616170304967372365013932434690265195414798419975023122865452867543769326252130551492873507473153109940844077559446725141723124831731453996196798246441243012059549531794709216059445162319171249845734192,
  914223575238587152243035104660950079709369801067586830020095462200882636727391645730302826337377439020661970072979282187690796013466681637768614878237519713234194511842756230296558106029657480620214606087055279989576293124244141874286789952070682627962528743464232282013191865094144635277493870665941123570448148508231912870448379959040377850161160991328975431973791964209481423995267291925033264052124933717265167,
  998907872506470734494107564812342245204157835419832574438371508114054797407410256595128532726464069536424144465602719434613445986221202387666209096079482268632597804551805141153704695215020970246811642481591420765454701125551158239872628447342188916594926478223297788537165973720332970686814382211674341110878323817933225315173917842655720145064642257279283204775157820998800301055350799500058565798357537030613317,
  442401505463446720182422982519636360125927076712706960894341590338324380385381729012471641389635049088264541078312921738466835724426414641975080796728256671153506639438520353100473530130333793576453395528201508654528640285367218909326744643134406056215297359793636196642489198741274670609577700936973752423703604345416560595562581717241662317572470182415195718961898017018867550768182243574057876358151582913236714,
  976903852993854569756925857824310231902224318742478053787097411849556670713184541089210988382655452106915873051069033713815058111755251216569173878430908399168436189769062106161767988790799810975768578624386307299674710636396197593594402030263408433814699219141019325588695916595069472699191912941531563722905463636561108621660661290896890800740553972570354672367839681179359897042592760495631342345919150549408715,
  870330584152198001554791178870860146867880471343495542586565019950508898024555935595273829850096509153121505447084434881034428588762378011370624388463093668828228137012655352240067293460455259456954996117182602874263408297746423265552640587398962150096580995558263296460504502592038034689454291143137415553222463974100232194448897763787087062434376147036588012355350005760033775781209992817551544751230638947750562,
  814547570540067591756838032488880846323024841437217089479032533775054374572389459416182697017484821642514306625124606503621294739647465893537308026451298249225997982628570723837452443822019837792374597131712128586988133394553182189910033458290451118950994151824703027189642042835958446291863473309681786871763787873193097890859902903452087254036143231706405696648260622886288569321098037763962690880811549515470467,
  740897806065972916267200074556588115125751867311256174363277262565924089926996786391073259632301897785193831320618792211343905883819355764720248635680980111999008789316202165015795823008314746309092567280120281427117609933715690985301110591842607950385116909441781934326485978277424624501970671074999078890618959405480754661246659717710852168604559178852937341143894768076525095335266792048570316047981209422419710,
  674522178127604504425135820788029669282138055096909683697881212339188578963248247234904688540584239496672226895959209682411033038663670501429356805438682779336304529116278307383489382443395618890671654625183262822624072737820283193202411996611024677706618298791100710535710378040422644861816093588919717110055223297986103117020462006319019112027662229719521418564751952508111792486278584222314732423552707505687628,
  1051249318762494981431157877152640393264393534096283306248517858625745979746268949815891012986816343811474000839130209162701463180035375749873350014379824292904888249925651617255960397749881337994784934139881602543436257886626774819367013437553175407810867087221267393522273878817702292158178625670350475001512867747808962347376652974086729110303903918510264085893972217787948267350545275285818962398505973475826790,
  787576765056956418191218084514791758852903509221694169442464595084665110231680533563191976235128900552433774316454782302436099226613976878843029117637407249530483372015906396487173455110807197804585482307884825570413763463120499981300690427982220830400577452225549378290487816974418579537281887283558446982142629489273702317470496527224131018225614679581175012940775719199358797949056971001777997074677181443250095,
  665382465382632371273757397528752378875450786294877450909929017688641307182956076208001130824610218236801931675221264269439000402727562830143247140356129701705280627791730824748922424777398564612417068995828260801344904812821199746369180988070514237065254535494629513555724999074135104251577192880078683364045613611884871732250913449328104298790967060534638944177870601683995544119572221775083801115343061257108188,
  591689019238545631794052895213457330156104784745510753226545508951994337085373078963871094158235232898300458759892557998774702484346002752819178218374609876556639575534223682032624159328954169388120792850301621129491721973951415842126133939496785298398548615041653295263952657283906135732441045225754753977658696941210965545364113776639071287324967658512735313455519085789517810410347351465766649742143832116674663,
  667234655080569059209644690902446752778112835826819780416882658347095730057580374840208010693049366488158410562089786819726950376928345775284777305886644750628636868662585859555271712017907120972598950755862712538144471779788220187447522423198382814683403169058610234671679213278507551152202448994183943121361753144995163079105115745784016886900758339876031439924399733392740498270966589756443239199588656467775709,
  1048626867634339246800377331593829038438737029996488557611714217533052718583536374485299266411405455261153166301789503091231286379880416444465024013505476019857914044228537162351057746011842104413171010675158959941678443944630604433866871569173937315988382322201173891092712832412336964252741513400727127932867547313361622964376517110720406112495930022208661728580709932482864366574770467224565521168999692844337277,
  619725637867395707807250039458467857833444002882567483122452890025436907159503083534363358544595833601893657029955777248972819386452910788082169371405209498702816435815840012794643164890495336350840678669051288567753959506902311353242164689627077008185205996102962873540688216049114549647843319467222798300089718910463658350162289512576203533819084440079523932454706970157887189104809149489902110621214731281839466,
  1051286402552901256261964997881297151730133158670955513001021549553755489438992647389294983824747155516247579413482541757053969498521183910233684069997618178569957708296421980659502714597625683374611204024890106669033100190961445869190370255803051465559121394666113742940146168612980179078101548565646194535074893092517388182128711488219798386276642829619045965478512667010304787481213495482502453742469168570400794,
  1070307104981730846862022697733100082669927429269110723552227370776745158013438602827132427814907597957304474557238709488537235659821903011149125385027764459708235197981797639682126868696994851502783315288255046402657699000966309122354990523254254639116084513819027337672633590754793966575739338488415305527523634641428679829633795885690767846116342239269995791507590731288031864913056559837829928993969736137345674,
  979908079473947807994089097672852740121349882078310284466337894014068906926252646171820686121759471511179659475262013503380464842053535858783310614473952667411148265093854731620914131162716502166771379555989544387962681307106670606624105054500007675899040439147992631722346823665016386423457089880812649345390249597288959776739795411089754518109072795470104416056134616295126486023770533078564891129970755954032019,
  1200364488221954301831220871761875290273169651109713878863511798550300850472452362545576016347412425185807574328768690481277829411704924725534089565448735059696989246775151064872571853907598888603270508970537506045262510725976892242875299808061122879754821821564596487266427533821222432128325317825847611626751490897409705687174681682469380892415945599157680753081483488213968833779231173537748281337342157435118213,
  617079871324483302574294576435693749274384810195130097935796032994485471404514400332201936145824715863329269943998843405874871649213348606978096206340947956120207391269021157373990805578732364132426383414195262607310803337077112031507947580417424303489802843126171425393782016783686912493317778785698708220137730474425479120374376107849043865155876112337279024192264846283579944776000839278803557777626587905469723,
  1015440334316895227861249093869044313631308512136559447579619533357364752757985687888226599450348280886906100445782806882795441881675626308555039502034389558288881364645398460202550100704286200385180792814090272692095379146791330704349305339707937399819497185254133140443533537628433301537402845890256708410289637433089171396777931800893234906505756654337715497264724658265586787045018736819653383953042811693266130,
  1070719172428744850535087267041873411028130819944117401409912302963474430424284070619354707501241969485733210289621957336174960571914072908757161959628633148951500018053808643062417763032248989018779678562740839956255925366231345545354488062851625633808666670063623544898974675669031640863074080740132155871531769946477256675079620430258145165794479209420944922284820178245302916041994441402719294856728374662214085,
  1189864232868335072670653217237890484864921496823629877555690695392489012953514303289690003159757978666829465122672985352919155311295286128488880458395093765526868698718089800413673800433149287045522308363204333747501026360120517503035332030374447530666240288439435515303184555614595149566297849402151059158554734213858388440847932724767734924278847882917211415891966374504893923119177637463231174765756403274145225,
  430461706141500630163525961329211524223475605443098158458050929118033260882684772193853719825039814261894747226007680965515093998679973174415903210811595191005499719026601339706407152240749570139569032230820507241358901163651183085352296626186494635880844562534650154892804554033484443609997015170622347834798348831409304742455669765593362202265043584909310480157472250805444801364777252595073790229997166364383710,
  1082844815817445292996961384710591023888847712377304763950802683759813925769757327629313378817701836600984354806268423018634721699908953797605017361363581629221615958412157856005346685345489185901668911248418323198760255539915675477984456417960600137533988278390420161569734753675379648204413357995228335915593889459706626105873476436962055227038919135329784403031878698781209399156917421127176764606271461545856493,
  470100715800925341609311215098098735528575728229833243781694225137487263551467110331223133189912844122292914664770798330832247169698702798568004761623803845749192419130860872632077965041682899182838829915982646182284839095672191535933478697383195673821603998885126384892268916187714961599437778921745060963920754603773125193797347412803017092848353894628513230525316005282014742566287420513203823486024583015127835,
  449000707398450657024854836495267001336878397062564353700257687970914744475712232708345922422744024440037547777722976611786182547085296634783398467246850636979159044523244465520742160822360600005635791991374907601895954498026022546370379655601298160294649403827330532564802112753152102537773411889402549835485252360484584861400419829165841057484257456943950339771983503338956695116676159303186930579937672925798067,
  797495162787338324221601200782616976726369611674383965686198684189055769305276019146363265986718768860760451848625360156854711998824836537101959031321978338152279418714720052068306290952506061133023353228421953859877993807464221591175648639067788170247579350588684948661246094505503538266383000888655890371352760007432864336880836957669965404016928426738763344129144483185488678692264463428270329745074187692278182,
  1084949912331462547806359604633763945258152792360728834660110761509084654289534524233645479918672228187679556452206816322071685787179395266301245720971153157527269992863383637845906063730796176002863618586440694762773067142805937436054972309326857010247439068322706129379560080427267001487253037113577243662335563748318867028698021709048343398531253322812590478304312505207038909934823904611226373300214782169827083,
  1124029071666758181066314844997907778488969490344182316365439683750604341298673920953484445232866021727859951401817720916702431405133116820913871314905375500424368141617739919949657288319902659689623698626874259878639470536026427508754948081715002729749644041352795320534079085047877250951803112218253415655949921847998513316077116628195570631067629332194967302641864894744460166238834178897482241855342595053165709,
  773569338677595750896370673315867141185191679187753679741850962269191455507316585352251710775941216012064806411856700907791125413154630134546101124652971007890837530004271309285299236673253689071462913324280175389215569665664130982262915214144230882081221561321169347952983667496145842206789987345009513440039522652611021253532141282427767882809942802316640725766564305232139185411915004351368328002610563983301595,
  2447179352817275511082483977514317927566695341380095436832896968762266764879964773105315233834476652670249881710769770888067477877852475505004138114481148336491118423333452670473084710124561979854832787682844758167975551587779066823132193775684294804747096356]

private def model : ClippedChartReplay 64 554 40 7 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP507D160N64 (by decide) (507/347:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(17419356917/625000000000:ℚ),(17289663093/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(65019307881/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(389523801693/400000000000:ℚ),(301179541641/2500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(170227062803/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1948578173201/2000000000000:ℚ),(298781629801/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(298781629801/2500000000000:ℚ),(-8822477567/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9498183521349/10000000000000:ℚ),(298781629801/2500000000000:ℚ),(281254539477/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(170227062803/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8230392260561/10000000000000:ℚ),(1055030932523/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434443934321/10000000000000:ℚ),(1004018014083/2500000000000:ℚ),(107887948709/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(389523801693/400000000000:ℚ),(301179541641/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8763063704829/10000000000000:ℚ),(788695210389/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7393578106837/10000000000000:ℚ),(632117235477/1250000000000:ℚ),(107887948709/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8254484144453/10000000000000:ℚ),(20980159231/50000000000:ℚ),(196010023/20000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8763063704829/10000000000000:ℚ),(788695210389/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(286601974881/400000000000:ℚ),(1321366654657/2500000000000:ℚ),(31200734747/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(286601974881/400000000000:ℚ),(1321366654657/2500000000000:ℚ),(272908081121/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8529049280321/10000000000000:ℚ),(156669750063/500000000000:ℚ),(281254539477/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487320603007/5000000000000:ℚ),(262933434557/500000000000:ℚ),(120853673187/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8230392260561/10000000000000:ℚ),(1055030932523/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7997730857851/10000000000000:ℚ),(20980159231/50000000000:ℚ),(281254539477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8779103085051/10000000000000:ℚ),(156669750063/500000000000:ℚ),(31200734747/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(222443616609/250000000000:ℚ),(185950389303/625000000000:ℚ),(272908081121/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7191847299513/10000000000000:ℚ),(262933434557/500000000000:ℚ),(196010023/20000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8687238052733/10000000000000:ℚ),(185950389303/625000000000:ℚ),(120853673187/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(358143201631/500000000000:ℚ),(1004018014083/2500000000000:ℚ),(1487355799119/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2131651171981/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(358143201631/500000000000:ℚ),(1004018014083/2500000000000:ℚ),(1487355799119/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8267670542653/10000000000000:ℚ),(1004018014083/2500000000000:ℚ),(191274644543/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7594955232961/10000000000000:ℚ),(1004018014083/2500000000000:ℚ),(527632299389/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2876673307009/5000000000000:ℚ),(1140351768563/2500000000000:ℚ),(95972349973/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7867622741921/10000000000000:ℚ),(185950389303/625000000000:ℚ),(32575750089/125000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1261264800139/2000000000000:ℚ),(632117235477/1250000000000:ℚ),(32575750089/125000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(402606929469/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-46867/625000:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-205001/1250000:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-165293/500000:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 554 40 7 :=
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
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378604408407627824866858183948379050350520750531107784094306938831032380716211680677603745725892573451564434392558247440538720875920323309505096344912752172386118859703402158312147043270129672384132104212227375012845432271846082033999141693894912 (-34681796902285201833387/8912500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378013637957033866323095048608633963088591317966842254961955572075892869484095769434146958785268061052354753303942471992094864103290579285965405407941963180809311628519103177530651607835487075595311400784545311701358946191532075963472248038621313 (-1387029311377209139914567/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379380893478950609736674553470468313341155775254986711450797008336485498876375287891309658303357354905008968174421010821926337911388113786309163468790360658741497725513798720747503328017183296451126222424064080997565848642227912723667033962393856 (-1387590715500259105839507/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368021956939470980172189465565133927670541434857322762596760514115449234421612336432584520613540968033918092495366811451347639124339708354534296778589001650093091708824888806957160607383927051235145962978454664719984037614049626628394555979673856 (-1382926685019900094840701/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367143393944076373015030592631435608040438569575673662467143822935550302199415639216389074338765264226022178436746760057890382870218040010428416069514866425735471867587092204624952641131690862007321999855767751290593554746194307121214979204526336 (-1382565925511657250970941/356500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379443249832670323501814548361076623516520019961436317701077627212103049842406959364159365304436689900579975447327245961300371156955270401665863688568081450060151277394006530540748954928579069818712978544111872597183351921749281440651405611053318 (-1387616297533134155023023/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378716722775731849069258094359708027150250135229459216852599814642913304076130440142756465721110259495484090060641071907795008245537564798031488023437918300246333445621670516197943796863493415605155222839620610375490691883998383553379903798587654 (-277463599299957489178479/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367268471308555460574193571932229754371861033697005735935879464965150702221325778312048907827042395570934576388353294045688563289080013235780162756319574444022260034118967358891551212796741118004062966092762739424176964743683399604404170417697030 (-138261731335158013143/35650000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364299928586286251858345054233855534081681592114745556959184797858961063290095347936006688248538209923761160718333069699785884349320310967338834521410035879306471832458130353736271793293945033030992661106739036946564286249716412966635322993537286 (-690699197057057109332049/178250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3371426759715397127353051906930590657670736992858686287183029738625521524083269559277916201512948566596941494328048049424730876668491360568952847056014818300619342856302788527215983616688046191485771979410320962349461071095443606680258037495443717 (-1384324704815902462449981/356500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3371075803362004325507359064766294600777569240290766823721270805957759101973829968301113976489577947902914288183888767451627745491758475900790766640833324237880247482441910953619369203028647136044272275996051476307532106415757709823124403138670853 (-692090291698415888583219/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357953072817302876341933741299080479449172577791497187800327889135205606085718446177581830832476903884127748690271417385000161497660472872131402077170243121831933204631175171909064832596313021248834705919787838028953676612395248980097153627926789 (-1378792356543502977827907/356500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378800802270221541203951202090725430877746232385772172220706217318265417217204969519917196374137997453445268737489133653131898475415829714050282294730088122763992069429036930529854488785337786390938224970420182737768716973519182090499381401849984 (-69367625593734606114801/17825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379423376024028670634553543482273931309404544774922283680150297389848524863813749853996472895964667045256738254351189013244073611926045331382393647910371866090464951944194535385575782263952711704726426655673967760715562952089074909325184452079880 (-1387608159467493469028091/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3360415367381300270764288686660438035143472025337204905057542208535210142956471594089224299679641517487490356386412654746310098991411878528744650880120624047198903847115297335582481151229226928128845460560041756009763336569533129936243239568531721 (-1379803365390218394350127/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3370104070493068966279503197032504125732243615551895176300212580926614112084923719589045381623575095856221950599813950927106370114046334689818670546371786733333065100361216151879944223790733135338165991058648187224385910643427060857408833004753161 (-276756313592549234104293/71300000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368420839646600319294573870067457047590658601269114210614627964824019185163315318925968779735731131863414939040913430224425612782604648261046949095862029991952909436250977498030081056063828946768694907458878512764447299111972331002998833220878466 (-345772611388856732405817/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3361697866188511744083097166401128963931687815084159629923690137605891794364108600480923245055337070575511606775424272071234817806627786752862881524257506650804632272218498036141688385419693837279196696995906803954499062476439866470518753626681474 (-690164973470845708251957/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333698769397123636515808243028266723064055088470881216919373152206118344857867001504195653862170500909316163828883344849144728690893095515858816699450551003354634247083555527767893503921814765428078240125936531277757019520179874927574839794266242 (-1368833378022545975389707/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333452521707872234434698478348141447004120546187265082657444517615940389173195884618066128729335741719251629346268251653066527910610425709628664646658147867190702964248129187862892215232208413286035471627786795716352520012028503200079438759670028 (-1368732290064566067408717/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377862435520381882368253526791305198207428276307608284443434396018412668785298348980180474084269722280588373933090182292465801922415069686348331687586301550070848641111453617375309043493564543597371157127943565895226347867500781551444628676096269 (-1386967196347753397650731/356500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379239588876222534311598446103637633637765669798391595277252303240809984524498953910344358136446503536911706718351569121225095616713832180468162745434042113378761263039122650005899727068511109581246517467892463688217495661599708656276367900225805 (-1387532666810778025450731/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3344644054619382092376972842890935076137446014861753961193250765461108306119753701583473554227931809210316280778034274794536050066685291644100702959024065235017631667181066691022121822450151360242848254764794224210659495123164551380903632610078991 (-686663779514664272836419/178250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3148675824931622736205701894825593390828848213765436629041190735084015250909075329036072944371676183602485946746312726373372605686248820352840285686705650838036594273312594080329258138504674020280050666597125740600000296836168952846027406490964097 (-1385515383915332131447893/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2635295912661181322217924822281750039366198989452889996752224655856511947698993998282100723875770371834597093927187810518120838966347018634981418016509194203092228607211156207782694478195173927748330706728846719301767735342171222736466751142285585 (-346896519538635561167361/89125000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3377922109040169583303687636251156649495958812056892592319119384170066778257136306914263419482907207744789352852269864949699394803125951392189611609818650729244165163515633807563355997534651005931775748836505058644869807326350299012512464043323662 (-1386991718436125477832777/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378259208426069133353213693082104476221572766983268025752870034876829608413634530441693334182686834314106466080880917090470416756313713672927783699011699864696347431660314771094028132037760151146055792309569662529385694173260686611950263182819600 (-693565062288487077470511/178250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336745088256489015417200470941142877010479951406664992951316642356226190167011897656163106737452023182248131580422480036199299025598965471209415176689718120674785836309638720905373280597592184238688094777884689016832121855005403015897088391983380 (-345974704512942953936823/89125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3359937197815055526020074152552099325025053857200414663866798960036120172341891915476377413012706338478524468980880682707709694730780549842623346701160934364794386924269027551075244807668894475863762920355304461462136802181223534576142756434354304 (-1379607045325001605065441/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758363611452381700710751157308542965108209059330898517887685161122051453726452385738193183901257845399291064216333409115708167868635302310340986060991595062887269887843949564885033307178071420845265042307645579287120834993721001870953016674209922 (-15157039175119144373863851/3921500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3362505373155106232579131226997127585906371180396319318143070205884232434191688257725875351050898801428925712181614108281945770872953836336566340995297255265660024664380719501563060175952943589516350762913957867909884500132429296625480409965514880 (-1380661514036443415459649/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2853421120807596345435895570318814568818512330808993045187358385779674482675752417081452719384904480104656011608010980375392374296294996134256731466409886617174032464191389259304709043764406192124301196851141518859735541960434627864682508197978393 (-1386098256413262640567443/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3191162719847393804113293600541556602621836512288742001760705323778240770976836557215083174799731026395311692698773200718790697019819660384456175586352704586932323370806868958936119194604073777046861071030885862262954477144765403300162950554112283 (-86712760663229813359479/22281250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350149229847803512955781986145279315995670145450609618455442117436191103562532394123962918022231617750052811289442635232594567261817619835553909838949487981185009626216136241200045314245581570729008226561353515795678961991135385501849895028097155 (-1375588046150182785024669/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2305706925002040160735477199925998172716361028181793065674031518714085315150466803825051082738111797877664341647123694332158556159371581062226943851016169324473149819969855608950172942682810564241511025483827612708185869201171652260420084395172126 (-1379981781616141757494209/356500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2225325026843997594841748795735609073766392261299270756699959931368002528146676228181485334755314993837070944182873060829493170116058026193336016716204083093999948281420112656177200494123942170879220129440882157741982643109487340789315125852283164 (-691412559482665441208931/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144027694585109278391674766353991995075217422444380110208586154168715757272184413544663549143073475452510764771411033842063105540315218712248164458137768620177020283677087078930441231361464708453508179842528528341118639431876995671027201426694430 (-1518869545059666192593133/392150000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3203089479490923350255326394248691105445285196970761007175388347303945033803846553928381141608558514401164240066991628595009567753349464480635156100981910365590967776981054328910154184860388819273140136343350003148140904171570208915233233089257752 (-1374126028182430169550441/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388120587995326641075252942750407111857768280929944981929179139420279819049456581017427932399391818703097864154203794461476019950050666747365349828057231230351793820838632183635036708247534166606393259579610553636217863691058904619219734316699778 (-345606540962169168410697/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1782317333284453551786165489985492937154988023060923460594785136599410762149142143589081499745293984792441589733560832779777713348598164159357664796951167926252512335037015298227642254673550653355611859520853529133773492653394796916111994370101529 (-238489976434884166429287/61273437500000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2450086081463040137122042993941957385891249094239830226552916559109636827819247187050979455726031356089191460843921941282380049974764691314415564062238267597511533814807809391667935527450152720487877377748606898027372620419998315388971998588363032 (-173151446216365474176273/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1866546206925503655325401565421650747764729598774112041759112689325963567593175671578069825645506360030245972543911969317014731235163564609473181065762714628809594907796507908891343462413954785952095011182619989180646685567996752989161008643260545 (-172474228613732772508143/44562500000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2975400619550287165266916055304869462503417213027088171953757885761774982642513631895563752597328555646660208496436111494344587956180138479176852592735962815669298216692952496956726940832445349989503250558484457518235261275563210076213423321723149 (-1377216202936558713355377/356500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338604031702036998222384487013035667488012417050306510433391025620304110035939740382429037603670949275149953692129977674375369400766346812132812411037103442364511891516996519510324566736374078124206827826017844988008271383357834207347053682897165 (-342711876033497804377509/89125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190883027898251959140361063785602315172900126276310413580475320769976334162529122220992379890011317682571403195392334989305643623621321985166388326660718076230700110970287793654424723949072988896024861157216789925863176966228058086479689215271183 (-1370030831722754953031493/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959730525163705716680437138796071172961188378874904302634697082693882434867770044484512778409731658727026955970028886115129567186567476271453118530767934444654978283658188426472575120717109067561228682007662449788254652192485009199178325990715665 (-1387313619095196191982687/356500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2838817101275403007054680862773076643289199344878258352641219151692022338087602376505563890314631837687646647005115386540148029597078874705604312687406152683186552039730809400966797402249542675621326209681737273969280262422387066831910314124259598 (-688169217032843602285053/178250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326823265108883836729747003891071527446860228548628318490727139673026389792692905792278477509571610353367029311173953122187324497317081823329083126951835688865022769095747740895925991581157624764848393904171159579485646229267103403177179007582490 (-683005154315120202588189/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171021331079596035223705601291388767874263438007572503330501969408653855290733579312398575453584695124120965670524143237658994952909647697388340500164072612843350372383018954414990854960180634279901915901058912792495398387456870529773977090248986 (-245194762162857170191959/63250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372579518757413326598512083677782489559001033933871060208267748260318557847847092212905394281848345006812466263867556647705632832114333861897473804418775895614741659916130086691740578673899521353911624085715243483867498324163538759638021385855259 (-69239901759342820233879/17825000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2910711737078438770746049076449744428980270925103725390669185204810598850582385597632831353554674083786166049603586981198099077537500834970799553977201089327642535539966001407125527089010808189826159191426214731275669628390131166804175834799157524 (-692995039833781417629057/178250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3037924090381989453607776006795791089461326618634429924998663883642443002254201861135597383936997235861928568003505788148702723880371229067275830210781600498557351252204605270251337386383376091104706637159298525959798486955825493403331887016616213 (-7550603085144877310482719/1960750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931865893981474570282311578296304754662095460258131269297071106172147712418499838193563679861030109911953714752772046654259425788157103961632554739063069354855777846305507480525849683096667897406091454361436212186099617992780208184213760734294146 (-1505843742830732916881031/392150000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2715705342425691136014409931798219248950576275847988567171401893047939216783913613216225107709366706386015017827288914488747236269475122620328359379214648960684833566177165399593282201229194266834837996727908130874958441007390945851076442109944099 (-1387431307771528954111581/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558507891953940966576089915354530416093687667313117494198769341624394841309666231199563438353607096207699333588076154588517790215840983635549097285537220884069718775644841745046685062775392318055261695806441584144293787145147501820150625344766235 (-1384860906259702783826463/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2460585000422266142016675240914260029749339721205851195388802439185083377959262384930018669807331037382983870319576143270868334595677905504354327889180963895726465488736974692934328530575839603816831574198031503191651730132811566496569887975997570 (-55062391706269890609033/14260000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929613526335005714695839239349770115679456284745598883351463293596526310280591753832233243619404543023673497805270374825758069196260883991494509672184670636197299596634316126767575805727684455799807255342462837143245269945490645573691942964637965 (-137403622317055743039957/35650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339549092513240779409481637722049463352152543416445353868544825462859098412338691035995362519802228777725050960584248891261548324328078208087141020526808834679664352581173718429232766603534051566484982846913919967646355330933610606401113502331149 (-1371235566214656599100051/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3164529185527383274015548806767710164969918524868648911571220745554955809782205174447154185616952330620869127401908600895899829451138029982347407674032355310952553960560154042731041005760585963058515962618452349034035806472725362677533944793108609 (-685132903228107772863813/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3024972644458032197446287900548078533327288115337651951686563264936599807812196953969376256035796734230032388610593885672581218097431149262905922621867204381366323385029734739354585782815118082469068660302333491878252930891235232210347106811556113 (-1387102946103611155647549/356500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2824218317176416293183699511667760676012781781896042967381410856216422784267393428054630616405027579839080639916524353218998847542612334481667252345468844635807718340568562204371555847612362283590610888852299933089898915753941200759032101560082562 (-276764239385556163788897/71300000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343024143863095070015449099197276255326138431681920095377147838635023456694499567751921984724242846862034968826536469627894089231239172441489784815207601416599075092756738622526794387235596473138703794843671425284320587551068068289345183541051662 (-686331220550107016883927/178250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2649042128602288668945435911776420048785958890739340211935499129918384164737589613226402367332504158048332929972559829009032505712284344821451090042601800917094974777444589619303479900236566158163274972871512910994934036449289497627270473533841536 (-3462091032807236382981/891250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2366663334301221791733373723542927098606669286160850168350735772618980142989911454321361176649744623887494109988331775333766653151106645027276801707371984031009933590319405376705436770349101532087329815643307726294748364027355617558489399122739330 (-1382832100370495314240593/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2276663658825553351393776317117080024962235531734324318299762228900328033250994715550332160591534228052603482696614095690409765732411949814784471694449395425874132561590314784560024499854803366326607303836268126681201997293094824757277116889645186 (-682467376537443596309961/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2704940796860267419469189300589569478039419000250533057983733383937651580455717619213967849273420242103445079208025187048958866283284188410328635396571389001222457480538966823556612561187912029026797616929691977093412902504376816169231915116855579 (-690966359401005038425773/178250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3365347379884739213598480335635979728569821367025544396812499990737171546416885545631758302700691897350232180384711405168443493088125737592009579832406482647543462180034284395873744042904980467835132819923704596622760836923774857825489269277348109 (-690914231492807593486521/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3215236023141424076314659813329220137283093646451734896790658243140321720939674494900915935968656919572314112769091336618407393183181236355356473141577992049281744395812414268480130346938911872231844169548610044931971880635036274233413708062670978 (-684299963521057419884763/178250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3333836896274223628456988448579591607314759469707493004601723168453385913491642165882857589591764367595579255576346315945906135395163454744523819105016188157470644349722247732675366648523727573244859927583954984831642050647555754581995071817462048 (-684445062771898259193027/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270369536743230050226214250333614138733693517040665077629996981155734210721266020737616700009769362523047516348547998768963595404655458168510035853961215354697678337542799842627166553908474803927915589990223252491557324477387545280399516702806304 (-346605376676201513038029/89125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2988291897062760393671341098222888542268504986732030289607423073549059996570825057707758330394072511280673825800750682964547411497539470064523336254584807049331850518204287722130089986236699834874246663292125726191073173863144562345691254751875360 (-1387360060557307576271121/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2168015500500974101093296173886065649497828505532567003790094316265468686665521173049139103352792461394857077433994258980407581087028921580395405858354498569281209743889997461583532371050025459957277921069446065373262424069253337940921257609195650 (-3815065501725522291882411/980375000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2221130246686294256216464496271516438716049458379286164175340607851162179090922031164515967266787609249300842706205110006510603408446520611034848170507556536597372982467529415417239986718103974772209523901541213792143588650478382513133324558278950 (-66308308175513651955681/17050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1386878447234201546812545368488950451509197365227024254593203279176555647136109534358199576343761116840228315775173114551591142804744020916568353132903394036768444788979637492535473231750492741609190373964075507527528418020734697266773442464325927 (-138295849465994356466889/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2132330397057642712225349454945709381562833582129350615274916034778299419404013878616103398379109699054427329335245461916581129799813368741645825118744312515200128416500294102988814061096017286207325308200305549342828977736486309068700883875491970 (-346864426597853902907793/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2158971537081615937316285736382526512195772037915551426678492982578285998795579241710633872609951733637390238437612881395087772474619033574872132259554279662263756739424228027855031165960032293725191629213171281400539656354977930779609448461897858 (-1384806146256720430078677/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1008267676092685224610661542928880245636964220370656085375976582662764445339282869176880595554707993499513032139864999147528292804877930438366611072135991925751080900707489649363991218900538152326448564857534238665836823213427000061607440832860290 (-340033151014838072936103/89125000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2673609281715253781763081593182313202047666155025705041663149328296891773824067181075718427834702364096666793672042227622743176492002800412440284134481611694752364492301815784843800814324100041181963142410761315628234050743910808451277627464298784 (-1362590124376329236609211/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206809904283743872805858136327626031785553404261906070890398361129441464177791499605381925591969095736420821764521449669442021772556349943792603754099902588000585482802075430327925911821020929422433677980836268457392779070310668344755185986879618 (-1370009706040533537750357/356500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2727811200769378788311321463429150275134924672592920340362651687185636840927504120792969488291027258863689367445286181816583748529954803790584370320855116367950346363721558941598498410419829714224639388155983787841549193843567632552139921607262496 (-1706148755337834718101/445625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2386098694947075615189979044437955320385719433687365367469040497095424319984980692619088700937267239591555083273375381106918879677660976476884049368050325972850302989246812158444612505806365656489071535655171434756034306116513409275315663892541728 (-273090626196255810595911/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3078317932032983656711369592799713485749151733688037635715750148835576880033590596040275446062892585841797698866979861374985452835281485607900182458796619649023593721441930582578873109883516858322164154956157019060989487938923797908553787143000194 (-6485909129974875218433/1782500000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤554) (j : Fin n) :
    Fin 554 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough554 : ∀ j : Fin 42,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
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
  by_cases h554 : j.val<554
  · let offset : Fin 42 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough554 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 554 40 7 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378604408407627824866858183948379050350520750531107784094306938831032380716211680677603745725892573451564434392558247440538720875920323309505096344912752172386118859703402158312147043270129672384132104212227375012845432271846082033999141693894912 (-34681796902285201833387/8912500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378013637957033866323095048608633963088591317966842254961955572075892869484095769434146958785268061052354753303942471992094864103290579285965405407941963180809311628519103177530651607835487075595311400784545311701358946191532075963472248038621313 (-1387029311377209139914567/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379380893478950609736674553470468313341155775254986711450797008336485498876375287891309658303357354905008968174421010821926337911388113786309163468790360658741497725513798720747503328017183296451126222424064080997565848642227912723667033962393856 (-1387590715500259105839507/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368021956939470980172189465565133927670541434857322762596760514115449234421612336432584520613540968033918092495366811451347639124339708354534296778589001650093091708824888806957160607383927051235145962978454664719984037614049626628394555979673856 (-1382926685019900094840701/356500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3367143393944076373015030592631435608040438569575673662467143822935550302199415639216389074338765264226022178436746760057890382870218040010428416069514866425735471867587092204624952641131690862007321999855767751290593554746194307121214979204526336 (-1382565925511657250970941/356500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 554 40 7 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 554 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379443249832670323501814548361076623516520019961436317701077627212103049842406959364159365304436689900579975447327245961300371156955270401665863688568081450060151277394006530540748954928579069818712978544111872597183351921749281440651405611053318 (-1387616297533134155023023/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378716722775731849069258094359708027150250135229459216852599814642913304076130440142756465721110259495484090060641071907795008245537564798031488023437918300246333445621670516197943796863493415605155222839620610375490691883998383553379903798587654 (-277463599299957489178479/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367268471308555460574193571932229754371861033697005735935879464965150702221325778312048907827042395570934576388353294045688563289080013235780162756319574444022260034118967358891551212796741118004062966092762739424176964743683399604404170417697030 (-138261731335158013143/35650000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364299928586286251858345054233855534081681592114745556959184797858961063290095347936006688248538209923761160718333069699785884349320310967338834521410035879306471832458130353736271793293945033030992661106739036946564286249716412966635322993537286 (-690699197057057109332049/178250000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3371426759715397127353051906930590657670736992858686287183029738625521524083269559277916201512948566596941494328048049424730876668491360568952847056014818300619342856302788527215983616688046191485771979410320962349461071095443606680258037495443717 (-1384324704815902462449981/356500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 554 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3371075803362004325507359064766294600777569240290766823721270805957759101973829968301113976489577947902914288183888767451627745491758475900790766640833324237880247482441910953619369203028647136044272275996051476307532106415757709823124403138670853 (-692090291698415888583219/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357953072817302876341933741299080479449172577791497187800327889135205606085718446177581830832476903884127748690271417385000161497660472872131402077170243121831933204631175171909064832596313021248834705919787838028953676612395248980097153627926789 (-1378792356543502977827907/356500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3378800802270221541203951202090725430877746232385772172220706217318265417217204969519917196374137997453445268737489133653131898475415829714050282294730088122763992069429036930529854488785337786390938224970420182737768716973519182090499381401849984 (-69367625593734606114801/17825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379423376024028670634553543482273931309404544774922283680150297389848524863813749853996472895964667045256738254351189013244073611926045331382393647910371866090464951944194535385575782263952711704726426655673967760715562952089074909325184452079880 (-1387608159467493469028091/356500000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3360415367381300270764288686660438035143472025337204905057542208535210142956471594089224299679641517487490356386412654746310098991411878528744650880120624047198903847115297335582481151229226928128845460560041756009763336569533129936243239568531721 (-1379803365390218394350127/356500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 554 40 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3370104070493068966279503197032504125732243615551895176300212580926614112084923719589045381623575095856221950599813950927106370114046334689818670546371786733333065100361216151879944223790733135338165991058648187224385910643427060857408833004753161 (-276756313592549234104293/71300000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 554 40 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 554 40 7 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368420839646600319294573870067457047590658601269114210614627964824019185163315318925968779735731131863414939040913430224425612782604648261046949095862029991952909436250977498030081056063828946768694907458878512764447299111972331002998833220878466 (-345772611388856732405817/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3361697866188511744083097166401128963931687815084159629923690137605891794364108600480923245055337070575511606775424272071234817806627786752862881524257506650804632272218498036141688385419693837279196696995906803954499062476439866470518753626681474 (-690164973470845708251957/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333698769397123636515808243028266723064055088470881216919373152206118344857867001504195653862170500909316163828883344849144728690893095515858816699450551003354634247083555527767893503921814765428078240125936531277757019520179874927574839794266242 (-1368833378022545975389707/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333452521707872234434698478348141447004120546187265082657444517615940389173195884618066128729335741719251629346268251653066527910610425709628664646658147867190702964248129187862892215232208413286035471627786795716352520012028503200079438759670028 (-1368732290064566067408717/356500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3377862435520381882368253526791305198207428276307608284443434396018412668785298348980180474084269722280588373933090182292465801922415069686348331687586301550070848641111453617375309043493564543597371157127943565895226347867500781551444628676096269 (-1386967196347753397650731/356500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 554 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3379239588876222534311598446103637633637765669798391595277252303240809984524498953910344358136446503536911706718351569121225095616713832180468162745434042113378761263039122650005899727068511109581246517467892463688217495661599708656276367900225805 (-1387532666810778025450731/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3344644054619382092376972842890935076137446014861753961193250765461108306119753701583473554227931809210316280778034274794536050066685291644100702959024065235017631667181066691022121822450151360242848254764794224210659495123164551380903632610078991 (-686663779514664272836419/178250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3148675824931622736205701894825593390828848213765436629041190735084015250909075329036072944371676183602485946746312726373372605686248820352840285686705650838036594273312594080329258138504674020280050666597125740600000296836168952846027406490964097 (-1385515383915332131447893/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2635295912661181322217924822281750039366198989452889996752224655856511947698993998282100723875770371834597093927187810518120838966347018634981418016509194203092228607211156207782694478195173927748330706728846719301767735342171222736466751142285585 (-346896519538635561167361/89125000000000000000000:ℚ) true))))

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 554 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3377922109040169583303687636251156649495958812056892592319119384170066778257136306914263419482907207744789352852269864949699394803125951392189611609818650729244165163515633807563355997534651005931775748836505058644869807326350299012512464043323662 (-1386991718436125477832777/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378259208426069133353213693082104476221572766983268025752870034876829608413634530441693334182686834314106466080880917090470416756313713672927783699011699864696347431660314771094028132037760151146055792309569662529385694173260686611950263182819600 (-693565062288487077470511/178250000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3336745088256489015417200470941142877010479951406664992951316642356226190167011897656163106737452023182248131580422480036199299025598965471209415176689718120674785836309638720905373280597592184238688094777884689016832121855005403015897088391983380 (-345974704512942953936823/89125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3359937197815055526020074152552099325025053857200414663866798960036120172341891915476377413012706338478524468980880682707709694730780549842623346701160934364794386924269027551075244807668894475863762920355304461462136802181223534576142756434354304 (-1379607045325001605065441/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758363611452381700710751157308542965108209059330898517887685161122051453726452385738193183901257845399291064216333409115708167868635302310340986060991595062887269887843949564885033307178071420845265042307645579287120834993721001870953016674209922 (-15157039175119144373863851/3921500000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 554 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3362505373155106232579131226997127585906371180396319318143070205884232434191688257725875351050898801428925712181614108281945770872953836336566340995297255265660024664380719501563060175952943589516350762913957867909884500132429296625480409965514880 (-1380661514036443415459649/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2853421120807596345435895570318814568818512330808993045187358385779674482675752417081452719384904480104656011608010980375392374296294996134256731466409886617174032464191389259304709043764406192124301196851141518859735541960434627864682508197978393 (-1386098256413262640567443/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3191162719847393804113293600541556602621836512288742001760705323778240770976836557215083174799731026395311692698773200718790697019819660384456175586352704586932323370806868958936119194604073777046861071030885862262954477144765403300162950554112283 (-86712760663229813359479/22281250000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350149229847803512955781986145279315995670145450609618455442117436191103562532394123962918022231617750052811289442635232594567261817619835553909838949487981185009626216136241200045314245581570729008226561353515795678961991135385501849895028097155 (-1375588046150182785024669/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2305706925002040160735477199925998172716361028181793065674031518714085315150466803825051082738111797877664341647123694332158556159371581062226943851016169324473149819969855608950172942682810564241511025483827612708185869201171652260420084395172126 (-1379981781616141757494209/356500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2225325026843997594841748795735609073766392261299270756699959931368002528146676228181485334755314993837070944182873060829493170116058026193336016716204083093999948281420112656177200494123942170879220129440882157741982643109487340789315125852283164 (-691412559482665441208931/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144027694585109278391674766353991995075217422444380110208586154168715757272184413544663549143073475452510764771411033842063105540315218712248164458137768620177020283677087078930441231361464708453508179842528528341118639431876995671027201426694430 (-1518869545059666192593133/392150000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 554 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3203089479490923350255326394248691105445285196970761007175388347303945033803846553928381141608558514401164240066991628595009567753349464480635156100981910365590967776981054328910154184860388819273140136343350003148140904171570208915233233089257752 (-1374126028182430169550441/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2388120587995326641075252942750407111857768280929944981929179139420279819049456581017427932399391818703097864154203794461476019950050666747365349828057231230351793820838632183635036708247534166606393259579610553636217863691058904619219734316699778 (-345606540962169168410697/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1782317333284453551786165489985492937154988023060923460594785136599410762149142143589081499745293984792441589733560832779777713348598164159357664796951167926252512335037015298227642254673550653355611859520853529133773492653394796916111994370101529 (-238489976434884166429287/61273437500000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 554 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2450086081463040137122042993941957385891249094239830226552916559109636827819247187050979455726031356089191460843921941282380049974764691314415564062238267597511533814807809391667935527450152720487877377748606898027372620419998315388971998588363032 (-173151446216365474176273/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1866546206925503655325401565421650747764729598774112041759112689325963567593175671578069825645506360030245972543911969317014731235163564609473181065762714628809594907796507908891343462413954785952095011182619989180646685567996752989161008643260545 (-172474228613732772508143/44562500000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 554 40 7 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree25 packedTree28

private theorem packedTree29OK : packedTree29.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree24 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree21 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree20 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2975400619550287165266916055304869462503417213027088171953757885761774982642513631895563752597328555646660208496436111494344587956180138479176852592735962815669298216692952496956726940832445349989503250558484457518235261275563210076213423321723149 (-1377216202936558713355377/356500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338604031702036998222384487013035667488012417050306510433391025620304110035939740382429037603670949275149953692129977674375369400766346812132812411037103442364511891516996519510324566736374078124206827826017844988008271383357834207347053682897165 (-342711876033497804377509/89125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190883027898251959140361063785602315172900126276310413580475320769976334162529122220992379890011317682571403195392334989305643623621321985166388326660718076230700110970287793654424723949072988896024861157216789925863176966228058086479689215271183 (-1370030831722754953031493/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959730525163705716680437138796071172961188378874904302634697082693882434867770044484512778409731658727026955970028886115129567186567476271453118530767934444654978283658188426472575120717109067561228682007662449788254652192485009199178325990715665 (-1387313619095196191982687/356500000000000000000000:ℚ) true))))

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 2838817101275403007054680862773076643289199344878258352641219151692022338087602376505563890314631837687646647005115386540148029597078874705604312687406152683186552039730809400966797402249542675621326209681737273969280262422387066831910314124259598 (-688169217032843602285053/178250000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 554 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326823265108883836729747003891071527446860228548628318490727139673026389792692905792278477509571610353367029311173953122187324497317081823329083126951835688865022769095747740895925991581157624764848393904171159579485646229267103403177179007582490 (-683005154315120202588189/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171021331079596035223705601291388767874263438007572503330501969408653855290733579312398575453584695124120965670524143237658994952909647697388340500164072612843350372383018954414990854960180634279901915901058912792495398387456870529773977090248986 (-245194762162857170191959/63250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372579518757413326598512083677782489559001033933871060208267748260318557847847092212905394281848345006812466263867556647705632832114333861897473804418775895614741659916130086691740578673899521353911624085715243483867498324163538759638021385855259 (-69239901759342820233879/17825000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2910711737078438770746049076449744428980270925103725390669185204810598850582385597632831353554674083786166049603586981198099077537500834970799553977201089327642535539966001407125527089010808189826159191426214731275669628390131166804175834799157524 (-692995039833781417629057/178250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3037924090381989453607776006795791089461326618634429924998663883642443002254201861135597383936997235861928568003505788148702723880371229067275830210781600498557351252204605270251337386383376091104706637159298525959798486955825493403331887016616213 (-7550603085144877310482719/1960750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931865893981474570282311578296304754662095460258131269297071106172147712418499838193563679861030109911953714752772046654259425788157103961632554739063069354855777846305507480525849683096667897406091454361436212186099617992780208184213760734294146 (-1505843742830732916881031/392150000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 554 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2715705342425691136014409931798219248950576275847988567171401893047939216783913613216225107709366706386015017827288914488747236269475122620328359379214648960684833566177165399593282201229194266834837996727908130874958441007390945851076442109944099 (-1387431307771528954111581/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558507891953940966576089915354530416093687667313117494198769341624394841309666231199563438353607096207699333588076154588517790215840983635549097285537220884069718775644841745046685062775392318055261695806441584144293787145147501820150625344766235 (-1384860906259702783826463/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2460585000422266142016675240914260029749339721205851195388802439185083377959262384930018669807331037382983870319576143270868334595677905504354327889180963895726465488736974692934328530575839603816831574198031503191651730132811566496569887975997570 (-55062391706269890609033/14260000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree33 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 554 40 7 :=
  .split 2 true packedTree32 packedTree41

private theorem packedTree42OK : packedTree42.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 554 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2929613526335005714695839239349770115679456284745598883351463293596526310280591753832233243619404543023673497805270374825758069196260883991494509672184670636197299596634316126767575805727684455799807255342462837143245269945490645573691942964637965 (-137403622317055743039957/35650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339549092513240779409481637722049463352152543416445353868544825462859098412338691035995362519802228777725050960584248891261548324328078208087141020526808834679664352581173718429232766603534051566484982846913919967646355330933610606401113502331149 (-1371235566214656599100051/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3164529185527383274015548806767710164969918524868648911571220745554955809782205174447154185616952330620869127401908600895899829451138029982347407674032355310952553960560154042731041005760585963058515962618452349034035806472725362677533944793108609 (-685132903228107772863813/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3024972644458032197446287900548078533327288115337651951686563264936599807812196953969376256035796734230032388610593885672581218097431149262905922621867204381366323385029734739354585782815118082469068660302333491878252930891235232210347106811556113 (-1387102946103611155647549/356500000000000000000000:ℚ) true))))

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 2824218317176416293183699511667760676012781781896042967381410856216422784267393428054630616405027579839080639916524353218998847542612334481667252345468844635807718340568562204371555847612362283590610888852299933089898915753941200759032101560082562 (-276764239385556163788897/71300000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 3343024143863095070015449099197276255326138431681920095377147838635023456694499567751921984724242846862034968826536469627894089231239172441489784815207601416599075092756738622526794387235596473138703794843671425284320587551068068289345183541051662 (-686331220550107016883927/178250000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 554 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2649042128602288668945435911776420048785958890739340211935499129918384164737589613226402367332504158048332929972559829009032505712284344821451090042601800917094974777444589619303479900236566158163274972871512910994934036449289497627270473533841536 (-3462091032807236382981/891250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2366663334301221791733373723542927098606669286160850168350735772618980142989911454321361176649744623887494109988331775333766653151106645027276801707371984031009933590319405376705436770349101532087329815643307726294748364027355617558489399122739330 (-1382832100370495314240593/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2276663658825553351393776317117080024962235531734324318299762228900328033250994715550332160591534228052603482696614095690409765732411949814784471694449395425874132561590314784560024499854803366326607303836268126681201997293094824757277116889645186 (-682467376537443596309961/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2704940796860267419469189300589569478039419000250533057983733383937651580455717619213967849273420242103445079208025187048958866283284188410328635396571389001222457480538966823556612561187912029026797616929691977093412902504376816169231915116855579 (-690966359401005038425773/178250000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 554 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3365347379884739213598480335635979728569821367025544396812499990737171546416885545631758302700691897350232180384711405168443493088125737592009579832406482647543462180034284395873744042904980467835132819923704596622760836923774857825489269277348109 (-690914231492807593486521/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3215236023141424076314659813329220137283093646451734896790658243140321720939674494900915935968656919572314112769091336618407393183181236355356473141577992049281744395812414268480130346938911872231844169548610044931971880635036274233413708062670978 (-684299963521057419884763/178250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 554 40 7 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 554 40 7 :=
  .split 1 true packedTree42 packedTree51

private theorem packedTree52OK : packedTree52.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 554 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3333836896274223628456988448579591607314759469707493004601723168453385913491642165882857589591764367595579255576346315945906135395163454744523819105016188157470644349722247732675366648523727573244859927583954984831642050647555754581995071817462048 (-684445062771898259193027/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270369536743230050226214250333614138733693517040665077629996981155734210721266020737616700009769362523047516348547998768963595404655458168510035853961215354697678337542799842627166553908474803927915589990223252491557324477387545280399516702806304 (-346605376676201513038029/89125000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 2988291897062760393671341098222888542268504986732030289607423073549059996570825057707758330394072511280673825800750682964547411497539470064523336254584807049331850518204287722130089986236699834874246663292125726191073173863144562345691254751875360 (-1387360060557307576271121/356500000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 2168015500500974101093296173886065649497828505532567003790094316265468686665521173049139103352792461394857077433994258980407581087028921580395405858354498569281209743889997461583532371050025459957277921069446065373262424069253337940921257609195650 (-3815065501725522291882411/980375000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 554 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2221130246686294256216464496271516438716049458379286164175340607851162179090922031164515967266787609249300842706205110006510603408446520611034848170507556536597372982467529415417239986718103974772209523901541213792143588650478382513133324558278950 (-66308308175513651955681/17050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1386878447234201546812545368488950451509197365227024254593203279176555647136109534358199576343761116840228315775173114551591142804744020916568353132903394036768444788979637492535473231750492741609190373964075507527528418020734697266773442464325927 (-138295849465994356466889/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2132330397057642712225349454945709381562833582129350615274916034778299419404013878616103398379109699054427329335245461916581129799813368741645825118744312515200128416500294102988814061096017286207325308200305549342828977736486309068700883875491970 (-346864426597853902907793/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2158971537081615937316285736382526512195772037915551426678492982578285998795579241710633872609951733637390238437612881395087772474619033574872132259554279662263756739424228027855031165960032293725191629213171281400539656354977930779609448461897858 (-1384806146256720430078677/356500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 554 40 7 :=
  .leaf (decodeClippedLeaf 16 1008267676092685224610661542928880245636964220370656085375976582662764445339282869176880595554707993499513032139864999147528292804877930438366611072135991925751080900707489649363991218900538152326448564857534238665836823213427000061607440832860290 (-340033151014838072936103/89125000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 554 40 7 :=
  .split 0 false packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 554 40 7 :=
  .split 2 false packedTree54 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 554 40 7 :=
  .split 1 false packedTree53 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 554 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2673609281715253781763081593182313202047666155025705041663149328296891773824067181075718427834702364096666793672042227622743176492002800412440284134481611694752364492301815784843800814324100041181963142410761315628234050743910808451277627464298784 (-1362590124376329236609211/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206809904283743872805858136327626031785553404261906070890398361129441464177791499605381925591969095736420821764521449669442021772556349943792603754099902588000585482802075430327925911821020929422433677980836268457392779070310668344755185986879618 (-1370009706040533537750357/356500000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 554 40 7 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 554 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2727811200769378788311321463429150275134924672592920340362651687185636840927504120792969488291027258863689367445286181816583748529954803790584370320855116367950346363721558941598498410419829714224639388155983787841549193843567632552139921607262496 (-1706148755337834718101/445625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2386098694947075615189979044437955320385719433687365367469040497095424319984980692619088700937267239591555083273375381106918879677660976476884049368050325972850302989246812158444612505806365656489071535655171434756034306116513409275315663892541728 (-273090626196255810595911/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3078317932032983656711369592799713485749151733688037635715750148835576880033590596040275446062892585841797698866979861374985452835281485607900182458796619649023593721441930582578873109883516858322164154956157019060989487938923797908553787143000194 (-6485909129974875218433/1782500000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 554 40 7 :=
  .split 1 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 554 40 7 :=
  .split 0 true packedTree52 packedTree65

private theorem packedTree66OK : packedTree66.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree65OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree66 from rfl]
  exact packedTree66OK

private theorem numeric310Clipped331B2S10Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (253/80:ℚ) (507/160:ℚ) (507/347:ℚ) supportGrid310SharedP507D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP507D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S10Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient25 (81904297/71300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (109521/500000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S10Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-46867/625000:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-46867/625000:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8503117/10000000:ℚ) (46867/625000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-205001/1250000:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-205001/1250000:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1497437/2000000:ℚ) (205001/1250000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-165293/500000:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-165293/500000:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1516343/2500000:ℚ) (165293/500000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 2 2 k)-(fun k => (1:ℚ)*coordForm 0 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 2 2 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩

private theorem physical310Clipped331B2S10Grouped4Support16Ordered (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((9222434667/3921500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S10Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S10Grouped4Support16Ordered

#print axioms solution
