-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split390B1S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T19:49:40.721151+00:00
-- url     : https://prove2.me/submissions/30b5147b-b0d8-421f-9fe4-8de901c60c6f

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

















private theorem receiver310Coefficient8 (K : ℝ) (hk : (291254637/257300000 : ℝ)≤K) :
    (0:ℝ)≤(4001/20000 : ℝ) ∧ (4001/20000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (4001/20000 : ℝ)≤(2*(291254637/257300000 : ℝ)-2)/(2*(291254637/257300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell8Anchor0 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (3/4 : ℝ) (2148431/2500000 : ℝ) (35109/500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(217052691741/400000000000:ℚ), (5445865598127/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) (right:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1085534774569/10000000000000:ℚ), (544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11085534774569/10000000000000:ℚ), (5544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5818199454713/5000000000000:ℚ), (11645789004351/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11085534774569/10000000000000:ℚ) (11636398909426,11639738617645)) (right:=powerIntervalFromScaled (5544722706453/5000000000000:ℚ) (11642436125751,11645789004351)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8586794760117/10000000000000:ℚ), (8593723950027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(127179311567/312500000000:ℚ), (1021099799649/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) (right:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(814151080927/10000000000000:ℚ), (5106775373/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(174773705891/2500000000000:ℚ), (351089742643/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8593723950027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(351089742643/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell8Anchor1 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (1 : ℝ) (1911923/2500000 : ℝ) (1529921/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12000499999999/10000000000000:ℚ), (12000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13075840654571/10000000000000:ℚ), (654124111807/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12000499999999/10000000000000:ℚ) (13075840654571,13082482236136)) (right:=powerIntervalFromScaled (12000500000001/10000000000000:ℚ) (13075840654574,13082482236140)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7643809347109/10000000000000:ℚ), (477980740597/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(95571503743/625000000000:ℚ), (191240094313/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(477980740597/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(191240094313/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell8Anchor2 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (4/3 : ℝ) (6312193/10000000 : ℝ) (310279/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1836255379391/1000000000000:ℚ), (9214352441139/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) (right:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(3673428886471/10000000000000:ℚ), (36866624117/100000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(13673428886471/10000000000000:ℚ), (136866624117/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(15842355670149/10000000000000:ℚ), (62026481017/39062500000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13673428886471/10000000000000:ℚ) (15842355670149,15856163529203)) (right:=powerIntervalFromScaled (136866624117/100000000000:ℚ) (15864908852489,15878779140352)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(629771338943/1000000000000:ℚ), (6312192585629/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6120851264637/2500000000000:ℚ), (3071450813713/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2448952590981/5000000000000:ℚ), (4915549882267/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(154228015223/500000000000:ℚ), (1551394876057/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6312192585629/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(1551394876057/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[954510625779730949981541940630781263402118575049200187774764465244144531861582793112803875326300513487165257302621607528231656969819582885629136939645874555548009040269589280208721660127813030044132538791414437688826555410174395480660448276265935201739539753183838294111517951883940732191502944866835869709121203286329316666950688486266466018295316469072468277114054117770003863209386674132842098359957118871875880,
  940233311102441724690365583198327637966632662387272149324779138748187955049941751150291822849637663387544084882471258990806406118130735053819641528855000898046224420233589690399508769913523442814592312792464416265929108599131800671965807329850548105704779843753582095894314006297129197171285747662305021648662868137867445550946963036980206695918263267283375690664047894496632056398253907572708538644999030742737277,
  954777768829634464274929650930782244258151088780156461176430863011711353570106563991328205459188079037412164479227499627200002439409995170833251478578510776665146161487025403903779933327017032388132379117876053233058287279604711546635274999390212888708388850823813932300577798914598952806546227293334939053070113265301588858021285149194773059383552631298030160061930517939676848767636953133245725320676906213217378,
  349631409006229620310573418835995999901007786950178468518741001147589317088400268854996957465560827560178492201849368419618351734924341285172584904523800182495586894583765143305208658820720079142593968494574305569439500907456731080539479988236891598521118539222062715357405977583480991160525871052784099547490002975041571940416972653602582138211509646227576856527730317376008773319267146908871501951120883503285030,
  391021899808842379756256674925771512330717592998461181632077205162384585948282285878689841635729981336702467520806266051883558424539712917011361344695018981223084111189318308036737796718989496139548546265442353372722785606018303643935289880184934284058658016282760009290155556239819052767064965983328189964073789547348746905624042230584596508608525787284866372056672507020032173147587220791871422498303328036574536,
  989077538335037708152203253056972870211038218200939113577143011357872986214090495070340146033300577836519578929524974655821631128321423967168779113090775803734341652964615804450945456079867283495326512604203951381465196268373847278496387061872542117207600529068471727976795559104099738760514921637112512317623118959456887478983238040515190345710780053792378595639330099482392949829332207552809890756079503251834527,
  958329782653485305061258581998137180067675157378891298288828473990960871131511156954936843690853170666962459192573956330595339126305333009438524876765516895407837923226705856100636507389452863615017314358040099890667111370546721851613130959363699634406089664873914934326763207817331353242713302655574849891746109279089584444370912552151592882134396772320251214491695219599586329734049703150420226972792278709471204,
  929403830084546085158460386619237368755048527677994367788788648476812610631147521284004132152444741424587098719075487074306629314645950357797692421239688672600705089857726664864098456302122657027182525103077542310313262800774426021241265909725748945223234004754365412505183109923170091434118378722543624017196954352191789547071831081177753235113343100923224184987641810786560317625622460144074589676980468555615490,
  965511020443537544777919350096407591392198807383656089976044089962537015801739620882302962608339756169818127848593124094161500079538435868762520122404202971178358587051394695215693364982698105779573740642672680867728036547166818010062369839231239082959218716677346529158475593127230357177030151527464708633291689423332394994779650913743685615816469098416084662350772771957541059787291209463171209981466955137267564,
  740773339538691773496690910537196491134903585423310666340874381897622927537027893221673009736543164802213264897065861264272403819335891691590509374536030235336478506058680388619275852763859185202025257460061357287691562094194017840481574867824745877187359435991867748533790865659237776910968752954557871857325680100747047862338892851111786142854464440100733278239892538042535696852403195024448106620113549868156329,
  530610027912238730590253574356030281736089021289317553624275277734502714090588338772710505527325330036611473565595074071994679386092412831659907730149474577908372297587171721825851819250361134203229470981636916563967832444787355809974644579479382731598018964356035596754185386815808226251488121028092075180948311756471388653526864183491853055341714975342566854626393798712564025762802684891287778894386208569766755,
  739384395874095156795882953222448959303907228456147407566835926474625534878508775510214587786870088796379667837682801632499314528882251064301397327483768487016762202651029485681009844917613883741507046665849156857340376985833739026326878733717842677202181124791545928046358500318072332290167557713715475755705034147541700533170767546292999770561044113126223713355839736829149407370122381431389526294323135499687359,
  830195496957407704385477711065285517909032233878290075191306545543875426687998962022454555811759988949699127219070240166676580308157824555144354009103367167106237734137993743587459910311645915733324293779320483752018335451826692281481685461430703221385647890588266292138614564803114026115424755182292026293389898552675348538747202685801910488576277645440698573232261195214073011562688311210143210505154888473965797,
  919423471753320754298828805420759750805002145771890049539171917185600892117592942457249858099527360659150760958166592008510858107519208485482329679068753986576101542490667078735575495509750274344909305382805068877341904997090223028287003976352734849124939446494577150030565400937328056265195720044641038397640233954051884636104344204119227076594528760875819487250194913157873005912389432868890297895070593244963474,
  935009180189305057255075761257241761618973215029840103304806792892721841810418850821110760069711516473995565192346324315077820955777886285350461563019131421452513253276333399428845773948711564713417870109491598241045637620336673348037137508808726732027099198556507107224032491365281815625269519367571486285705902260463819363787376847583585749080357566903877955959881404203802155159486712710801625683542674641954358,
  929922762357755127522309009011658010864061284380075623806837385286240349988346242029903311354754543369853008185152451137748820329018283656309607345134094098684582758839293313632995443045343481390289106702044572359838524629762335482616361323573818107556581970714319761891384400314460974961732347599892667287668429930784540118619512279480918052902413958998872032284187407032632667464339161040278943753241891668515775,
  1034939328819560984326283482191881173531070283577227282145984265114466176445912012706518355363218948638000281756354290300425430454115782265110604992033056479594383235679848745001051549556859610335673926397468436624409323277531082922784005683777923040703257973557567498540833071473891364553992462575838892308929602123397402305867775399634907740321390187862320072370341180116664602156558332837816684315214745023903264,
  956302483733369947289005112781813918790510425728313186330389752319066974950670743571197049717910923914156871312701749828657523653679733371082003912746529221143709161955647264196151332056960851619866337065958591821793093792604566861092034193901975182238333494486932208237955850015508557965383598496702937995955822844204962371788574537706946828471914786079036455735632894247189059842261998801211138578964607537636857,
  473836609917267927313922639972768686906867931602318071779026981705496139974846640535147427018450908123599590656682722891659559798725364670059253871418442703272425708350227495061183946569678085721008971381697758257759515166661494215005241389519819096300027919792253553308177205326123565604890299406271052592342547552788865053821748937600159091535341384359361976320637131449739986136998028086870238555619940988207877,
  980981238392678280368437359979484423980271836527955567434488877285338507621260706450162537437276796723147310388713469702797438498489025243140068286352930859057214079668381651395740449567993097589994506875846324248046338568460776175574539499503664341242822769570998114600471061073123721867047326275589506469674945865484132596285554457009865985833917217833291931142296295638806050274185774691497439008491942034363080,
  914768001681847542994691893478190385675376632541428424531078946405330526429531985227306077938472457997377784968327151994288089037686375260734844049782319077689469203796056393834284475409084550582238521272989135285843941349014163657594299997760252369185076919470500210370685818981340047471135930271527466383890440245271945358247526754892040163449170682851758034410832717481059737268736548225429152928670299575644649,
  931508325148083776296650850552561292738817144869809836747902355239692259735166728399569453732069802188924883833602750729568504836319736910443109352463139019780512082915418179992596706146321109369866708711043531885750714656336315900817970719166244472972740003854445132132671552498683491185674767164364905373157709761154206786552794246433512450692223276744245528221230779115313888789543606079575713657356630915686532,
  627901425366174023240853462109765754334147677573703394168762873025952105581277202220303950031117988949036405394099812933869021149351103677770898927454221607308141744145748563231986977362391803150198958978295835378469160282073171778323290885244232553396952515128153310778339312239869531098579390016012779157163729176977126610711016733687215248872276212570940555751074592547942874122531422297482692554110624246926846,
  549830114520758917745475773999056234393870287660311920665644349577118017294796573732672333256591958508195570557737755524612610585312806151066224825437515102675009796446451551653289959534503806328529828577870816711966284074727603159302304711704114708622973787452684932794757869862287685183335754519858218913836074694129223313111671654978864793202819147331144985918138003175007060516697700201405491958990106901719835,
  921914661612587511766805756463777559824423250508952508711458831359984279271021007754419720562569520321614652679788431343926771989385809069835322263762849567251475129503206499021860226605128386380344499897622866181776403264920159181852850781887670566631297742902559607795210181500832373563911486465029622789424922353146083506408927542826305772790634749832107356505287964998618121575915443714935072636654827352647970,
  772893328339436636363543541818179888459876994428204065100522563695723216934508321522885359710422541441817396653725458496400197470024461925450555028295497791362019905868677089912287200864899247419241831061066254395720427139806891879776893129211354518633714576530078527163220326178375207638647513536821137737704404377864543796549820726580651128963494744373193926075559086773009896865588951686748129193825186974869387,
  549653450860445104749355899622335969823174236399819684924633102469540367348661616636952307626939298113371986236937730848433002869056398020337886509716947901006716031698739076854005153595816474295294822488856464072134309370109189898540294364486202387533796219200165623893057243579642648978394031507296112229967275545881636874268613216250536096653398937481161061193487533764282808176758414333073355252120206205198188,
  943232810605432319897908494928123529373746659264973818700016808196966600134018481321695057221868769401541539609724580742647333503470708689710795605912118874300339960065125882961409898351327261485668324336388436149180350496187228722691786031176416078962279222091681268396120140290071018541148278322008801944239023227276339626960566015539505364819273448559356598523087152897303480542334219764965976457681052712961761,
  623398670671739907941090078556280240561637703561716565574748603594727085971740972932710045031845953645679958018543398680764203690039930369537371530940264902551436832082755626183600333179490421979613975848747171859249332032362862893099709505262992309559328428544873714487330749690608463465969633481566511533866441711316045741254892963753600152253727550610466878036411881373214300091915824454261672107899915327073918,
  355272272288120897292573229518356649542593170374545929529067170563896430457649359507310483701426714103703452231046257357905973076539566858534421545269208338727912875022342333555711332267348588321880058932607]

private def model : ClippedChartReplay 128 472 41 7 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(17563692367/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4983584513339/5000000000000:ℚ),(37794557391/1250000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10085135128523/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(160411639279/250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-35109/500000:ℚ),(-2148431/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1529921/10000000:ℚ),(-1911923/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-310279/1000000:ℚ),(-6312193/10000000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 472 41 7 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292119792368410960580777437816275914692294148953516834369305303309209840551019456078417641645191142564989283636846385893709364888730111788090150248901596293365809105559165873661675694808352553170598899808997412858984649368313459028793151681614080 (-4878093677211673391878089/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291437753470266776998979516621041525575860624209449528176688137155076539300688971041151641843011062068795215609033797086409348554307378836656761893697742542806051737438661442437248389039297172794479880775390112624826410358919908456565429579436288 (-152408843048664849640641/40203125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286391863782841827285296703837030843862922822378951492937513269096328248477897778415449029048077901889292893885985317898533543948713156803377674392709847431917915274565184418948197312306472768265649524503118753817497908541422445690849546733506816 (-2434803178562563452863649/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267580457378157937849973199685757221787979507807809233764699652746261609215524701945449926659407764017658360563844890491629372782153328260635972706097835638683681840332350697275247674886022395314320329505699307288481435345613731382342473756418178 (-193669299429586431962943/51460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274259072912109188191491182941559537328256132062496467898470302897739293726714633394241915330295213655304341670913734810158634870074005242324526073320154736725125253197082237988221472156807163620685338127141833381030579758512005506126004954747143 (-4851628488592700688251967/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3279750182797585465390163244974598911222414793102708957355913700438772796233145913615790757209992211081161563009016926855771715645114150946281034899067801094557363501455418758254666403047809707162651706244138965986692791436098433595787824057962759 (-4859764948720617196893903/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259376611683480407051616615929534456576096954262608788402438770159678192544061945832213646876022179489241978686717935337499953057231100858753321449521869544149008698592956406678172520829416014876431963834232390961814766810651838816081576985059456 (-4829576388832464969191727/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286958645009636840458884213040079222693203075135368061577454209201014061911428261405159272281967915746824988160772314102363301702379577372473702312876627128238411830242232727637996112465331801017921285118538806987732915059130023969589599525556491 (-4870446127576544798065653/1286500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290328336522064967793440714305918185597179133741067302421376164585532653290805333183270597393440622313114565479549431220048926580029435423461703820083378411488636412571713623532714212156569389793685065468400336135532784189010371679656793846415623 (-4875439195844024342662923/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267156491476111683182851214010235774287063490869695872701788434507267477458533872048147106542036216487148874891321409457211089141781715736076653519959956275191647044535747634597446914027438713736870616880305722167457717226147881093413244720009481 (-4841104261029281917222341/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3254783026959441810111167266212273517924474118114993057633722639601318485640278148927991805780764397163508850778718261556202865916968173439313654544048093630736301871017583294698231061524433228168534707275123103669843646775978250128356236152283266 (-4822769967734124634685331/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242263439157739107471461599187993658410388720337336606082777516747055113132542365885339986309155523359219473587628017573411805516051940613077859573481348389331814857519934634400673265545687798102261864932289945884065788753291722074880928823267599 (-600527380073399785255107/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286571613656284302164847203632938237577375344060073505340523534900095267332608514264820364406958269065679783935983799028550812331308911274078709484338058936390576097824755178146631330287359319381701816849584363147396437489645928722606711231107343 (-4869872544031915033039113/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3262314601355242694344595988357551918367370885778326064566149353647444321545382465548078863676953993670281376852162918230938468275665173673851889913432079039522038123396199479874119648841061507833156268105914254909522173846921321991579768868389137 (-1208482453399598434118463/321625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2556735997353059868716672041105933883453405156312727592914729628060315570221963830692229028353379760737532916149363560608585975926498123830896083742553430850358575283786349038728355535384900772835710857098230114525432269456252862264399920302969104 (-1208440292406247257593901/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280870669691623316306729499378102497783264595691672953407603260959405262681952120232876234169300886205919231566070889610593347940638586235449621016456962136954855813936358859775934800815606376705569630904017200344892520761749813816415091131568404 (-2430712610533562133181917/643250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3256877148148405144406023268394749097184472868232928425815601367662176616454361345425414989093994374843864612023014044275412044940369280073338256001477588479810267711958063696661887901049002708180181967793353639851590624227192401286059815732138261 (-4825872883249435184410269/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3273170780025255039731921210840479909084320133019558489050111302243070566838778002783963598965909503588957101252594957808170574501614200178683614949866771881989510253688884846736372806497977146781962753152520761618376487427143783539475847155962127 (-4850015903969564310033969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3235395722901980941520321854227853499217744689051929377931103667754333804955691889196509920541341213977275007220861046118898044892517534770366179898161243346440312412707723607746801099303608182517403301340496020154754222404557693548950467456684303 (-4794042784107368068730709/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2691162334818114020395417846223101671261781781329204535033903802372429111791115907588121200290832679866923040795545376745058199914700962199836848983470984239987279683492131307730249844985435619571648346248016033144487147176643615425943127167492369 (-4876651730659775422972173/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2593119262745058675454314494623909060829006492668470704082912620202138179874031779713183318022737282938697989672879233865274246668989423017952487794679794977566064668581259376186463707263909319840934874330478774683506036191949060789352353851265297 (-4877552510113981591160529/1286500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3266573873715038563476139186384831386700734944143482258221845011449247448301400760400311010191767179346186547651895339158122534039121919522438127532464524716661830402473709415192365947515192064562267104707967934244308441902441244143213476753330447 (-242012049243574437781857/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290106078056612626477009856510678561322743568138072291740454547534920506206166232241936464200894810465787805571222216363925871610169091191965000910468320851890665582621873277036095858114767263393441597523526743349940818449328160071485866905587983 (-2437554905370609262820403/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3005961692512058414669270385002168750380658143879353607504559918449723703480645812429019545744754423681775031039274170961396533565366787243367031193270164492076362470328184622727477752285422629401683408191753685297436080591574281079285860207055119 (-2425701065455550085296979/643250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3194287075313168740991787151749396847998463661218062193817040923608667035653874950652567955948955175917033578777304832919181794339888956661799866088421127157744501451426153927277901248049491196440846697765682980075973871050890607501895601932357907 (-4854238115921124436569867/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146519139013488346245230038992000033502795791989069135795494019319656610274654800541905324316073125899569453901850231250042702041087716259054771461443317078102265017016298565987416136277248063941940128010790752205180219512853050100336522828058755 (-2420450474853621231550527/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283034492468955462446033568671220788622092597533034373270637554371731119842097082757757679630560728892801626191074177281022938471181423208099562205401706750155765152924412659132683866058427828175821351001801485800893820579692783390837169238987027 (-4864631388030251065716039/1286500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3174673605750548654271171947847500168434991215562259670037768319778666349876462528344476619581257858307351290495081970845174327336453586685202734564066867560655625953336111650435716304417068038543548340443328276108606974133893352916281319468454164 (-4878039937954180218480279/1286500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3048702128257867103286564181807595881425865805359461270333960313340978903690437611503484722284815045236815980590640244947673635477603429879412538626311225964682829334015104706598809037538850685637394983991484114952484372803997980795720967378587924 (-96530288072565744833373/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394954286958704729006364982211842399977292703169574280635472116181983123606875169485476703877912405778377341276494987972696891135408025454642457330541987894446729278384988293906884181744352877147608861105931266174623691246723970806295117908824340 (-968463810848621322557151/257300000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3126189639307275308580840215953259390049063066923540836873347972382905648665847999170710325455970746099521395745261928455662156307031464683566011539331203468349013255606185567230562010563694874674853125950749258214401237020079065006158232088891668 (-971571776696127973554807/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558383648091266189715266831116837754737221481081828995294966640058771351865579291866955218917422011960053730034905801792881100635373772360567190655888324580599701133249796586208776246167530746911027145848133356916436444825330621790667850130284674 (-2417190820334997623798829/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3057094996533558380159043781133141082394754070627600796565851027180664078847258752875095443218148404680488220855428219003511952811804363646869795603214301306042838436437749019035669865057155463089778539936158057126634112505777989337506943858528532 (-4864306950742357156054167/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477086590999241802241643048210915488261897572956264055780266695083908309364994273887276571380172216825823469215387074068839324023290688641743751101718109322372056623005582918830342707473922851910400421340983406950317751856078533812743371971514644 (-2435488716684865964583633/643250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3221620542773181034286670963260595508039259208863602532585222521793941520157538337749254042066873994673364971965260813125152992955323151688168470565542729761582304197454468617256313777032300453400129470788217238640016563331440852077983751205859459 (-304598185596554402975589/80406250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3192916173220858811976927844731237789295465048946197598589211713028803829536086754221732510319031634487609632288387820650079090007250288599832282510226310712600420893382905631915425557263527020300862121856335475846259634759947508632353719791276308 (-4874070702849029406159501/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2712853880659967957869699287437251093204576772308911344987633775119584487877984616786815457221973430243891825468764474182170962811472998205651795139622075058853211034723296075290155094282952234023579002771317406113101355326273728287102000345010452 (-601565245810104094404519/160812500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250482600448067556007672829581385961334455213976494202782706275302391663408477260869740753897356752712737022363008140986541105313204348670710685577456760716454108221985181401753940649185734521997707871191212618410901130669203499704578399826497812 (-150512432250549719849619/40203125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2790150493749303711849227339844407132144078027739142535766758457261679994377072778220813262483403342316386437663388553216205637872666002244728617689299188908230271187594886350165561693689454528229817127681105035686413389776964175499279710635839764 (-2435006331366714409031727/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2549440694671793164762924320737213369757957688092929138711843979439069020192982208449500695053766567359673924022797539588915131894072065482826069568678017230193892020083454599877675857697788696206235816464744874188014814343124042075145326573801748 (-2409099782367928021871031/643250000000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 0 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3284575194506921730114886068626930281188034056330380360168679932115787016131259050453927662240892253664460404412577104241782523866777149533326580427161235728740488799946502967279389112984074901778878024582498724174851413347860927833102222408700171 (-4866914453365610671437543/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019513192943562230009323755802380960933408618699331487097698338847589769745927713839371864384081859770018917468293328724702562707165009722762906372711579257587828643929908432678487085806259788304287173843247941943512220523324591405374194330259723 (-1207529061962601234903021/321625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3274887715600928013201778156967181744450340934469470826965790359910688066208805408540487381895719244984851765171465136412468789996231543363099479106336842768052833480643068155785663402762580463208383168798883658440509483162351215926401644965548299 (-4852560019896324673081143/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271941443004987356806249548561108973666356639843036733525170719916720241373716782263495468602233055528396951062780550736492075929492331003997686065693230433991020153287783407489526139900657952968320412071452348259518187571713454111759142043406603 (-969638850075833140450311/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2352618438197997670267689420495188685492351715070904961351601149952157767012113203516859978818322182283817823394399715198428776799758419376121628150992248973617106096885640747064473316049686414067523764733473748710184604068156381037097723199037707 (-1213436145541960541846853/321625000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2903977823909171443045355575061392830570323958270062794002578744041372489994414763479162769644878431925773019850221357002443564923241159700121763757612291531863979633384328914292609242077053889298255262115992762286341096644599156050670216897572994 (-4873127156212104394255263/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2966753402989685717278623173270462321906654544393663237972166810198564157779945992941689274265066698314243548230343412765770361476217981790127471623795282535846335026408961407111594240013257252052115253079697757212010445184891408701371067961430146 (-4869499543635272534836593/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584862593873545749325976153514620513611879207348430450117580325975815949103499759044409960120068269417331173053309353697603331928377960825608148854356282482556249442273069295110085425223206667224812292767756391649707441805475867723854376687485058 (-4834611760012938200145771/1286500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3290591358435124330062908598601365217548891543903469355304965819516616403330038861178581802793868938687572126465962444389743750510770390318980694807843439862526968326487165327167852878655579052635785010897026072454491354892709132128837532110442768 (-4875828817815031437101739/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3291738673668481809457406162316407203880254445937869477721097103419615251917825367056834742291076958885583764347803345091082310129065471379582454744558559355251329187137276747168716706139204601663030661095466110176087982836785746901458965023838483 (-4877528762045476718787513/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2805823062594366028391857022645324839311196703303662540043463674165612483471236163172642194298334797081845530904552580480638305040144100011651456327307730689430063783409427916680908362433592631396792003600312005748519391695075533927001296136884496 (-4841563318112571822236313/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2819228141875210025640215487211066670459892681408614794705230075996979099424628078493896243987340634543357153988148969446174396339308838459453426469441183578950586746397057331521135615879931982818668370967526489357688798202938059396410873175490836 (-304521963551207201496243/80406250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258281468453673579325814904112119536314571263602121789609834301372675253194703397072582262533646188443162152564797203115026143605817897872562421396705749474976614623886652952064349773376728644993579206919931048931566647976263367716757248937971988 (-1206988416148479516998313/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2953225225911147583667594159237286081034768958613118299122491650569088952687535682522151445115906350366895647263001775629975910237307077769912573633117106463471755817328146036950296050100260103192886478961661873458515999120535902972414277441736980 (-973710849217736521120551/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1666174274643454531506954751356125105885602795229003220110722374241041900922113633255077196337794503725124643436775624407092448736202574517259519250474793682181786667382598674954093793105426957274488431744687298105481173670563621624591743567618324 (-1212368902158419098559433/321625000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2917404365861471581863916129922820046828432477554721314818442423654008703173170170629965575925130628712904279466508375622355717981362705682779521219078437065580558626057980134788622450270021056616874530746091875346730024581539033267658466353107211 (-58241839532092486659549/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3022538845236962384219921509013029371736146547403155036169486526145286491530210637867843211361845681732122733999789398092038849071637388824660329930650863782160545794646479274389025889485204819701816698614856624433391404834814720598193720208019723 (-4845297539986245442198119/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935557525565740357442266718474849425948643401760353148274331796932584372144149455047832474434732793238040025403208000333310983276108805306783739016979986799827362547083311461470445731798292081462641318894700681829142752062498080897379495492460811 (-29373472619166353045541/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2249082432954269609890723954842106369783199480298005313393611095947916592090684417160665908686541419857922444438165328696320577574154026735160593838365995855479040743490571183556849109469981760100953319109613288265430633216781306100792437303197825 (-4822541842527725264273493/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2710617621366472836453525600616052439478725238109032916761542751440330048444567048261133651186041068519797102338657498593383213022526329686197524607059899070913195106017404315355623701939805526958582777116042701261053947548734689254515825533411458 (-4803577355623051749125619/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2496109316158198388494745035233225373739004551723244803838958829340946186708675989329963122481898118243413222359044884216103045098517749028228256574200489681842005946424035101489540748971833776885741834494788477396745438824191389570735070624510082 (-486596914782526805853189/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1833293470122015892459932109383698937100207193176783319200795347799035478906241544370419227608529910787546618422495050222168070571494949245146725330139317862824521683977813069328197113874863757404566376319472111718273441651910948193394750631219330 (-4760712146937441777158907/1286500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3014080234506472029215109446871722005403487571253795556437404169967952428485220430333434887770026808695800902871286367917494357682942416795363150106963320883279957663035895346989855809987812237812727950882430855313331318665569556618846884417392915 (-4842879668889511516837761/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3183089160903470783389600162180031125232774910180276516811719470323041646439876849868525858193117992781119123445460287276562448560250516844259335816426439247995576585128190694368825967288906485820019002302435571832814301965903178091870327865606416 (-2411867327824428740164137/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2888284104955830210547362562582502663678795983436263026328882877693392397854214441315600297343887457990360470913088330290038554590085781542798500311219395314825987453311177417839721024103104554291318815990776487437354420801848943279645714876715280 (-1214700927649870644587409/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1798771831009496444357743155060041786901943233947779827451165344119824906392955243282725785434870401728419379966748618195970665647449909004755832550669851653432519204876995567875512368925109588249305983766971071472600217159504460738687440532869395 (-4868722039084500921179763/1286500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3246708973123822659616298741791142969267579244733429822770096218684789121919926292487987152711290617052497453521869258900889001421884061091654085474667562148390832670606887980518252202753909225437696412993965870495333084783575577493988969921007892 (-4838623806781658234497389/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2753868785342749126391807890064842510123646812191850604905855846909554741820191602735774273902254090613520003832142764255796139653864447982278415648991007614881111904166259931287522071408003077104599567737987062025231498127785337411558287614038292 (-4864409828956498812469863/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1632753691414164072988096542526101119789332500998260521818650562477369380761293966640852820887867539652372835327820604070608977702386470139213800862587223294037510908822277183229853573684788725150938162929598953531686945942746153929645926061818132 (-2428833310349988913659861/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1629639520298558334891651542243078062602613472430194927101373311344158126720312502495640254886661325268539222972968123004865937335258388773852549953891886866359378265011077786119477139555129251828059671109366833390041835840050175269365342930260097 (-4859007100232868591781683/1286500000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤472) (j : Fin n) :
    Fin 472 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough472 : ∀ j : Fin 24,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h472 : j.val<472
  · let offset : Fin 24 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough472 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 472 41 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292119792368410960580777437816275914692294148953516834369305303309209840551019456078417641645191142564989283636846385893709364888730111788090150248901596293365809105559165873661675694808352553170598899808997412858984649368313459028793151681614080 (-4878093677211673391878089/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291437753470266776998979516621041525575860624209449528176688137155076539300688971041151641843011062068795215609033797086409348554307378836656761893697742542806051737438661442437248389039297172794479880775390112624826410358919908456565429579436288 (-152408843048664849640641/40203125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286391863782841827285296703837030843862922822378951492937513269096328248477897778415449029048077901889292893885985317898533543948713156803377674392709847431917915274565184418948197312306472768265649524503118753817497908541422445690849546733506816 (-2434803178562563452863649/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267580457378157937849973199685757221787979507807809233764699652746261609215524701945449926659407764017658360563844890491629372782153328260635972706097835638683681840332350697275247674886022395314320329505699307288481435345613731382342473756418178 (-193669299429586431962943/51460000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3274259072912109188191491182941559537328256132062496467898470302897739293726714633394241915330295213655304341670913734810158634870074005242324526073320154736725125253197082237988221472156807163620685338127141833381030579758512005506126004954747143 (-4851628488592700688251967/1286500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 472 41 7 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3279750182797585465390163244974598911222414793102708957355913700438772796233145913615790757209992211081161563009016926855771715645114150946281034899067801094557363501455418758254666403047809707162651706244138965986692791436098433595787824057962759 (-4859764948720617196893903/1286500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 472 41 7 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3259376611683480407051616615929534456576096954262608788402438770159678192544061945832213646876022179489241978686717935337499953057231100858753321449521869544149008698592956406678172520829416014876431963834232390961814766810651838816081576985059456 (-4829576388832464969191727/1286500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 472 41 7 :=
  .split 0 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3286958645009636840458884213040079222693203075135368061577454209201014061911428261405159272281967915746824988160772314102363301702379577372473702312876627128238411830242232727637996112465331801017921285118538806987732915059130023969589599525556491 (-4870446127576544798065653/1286500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 472 41 7 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 472 41 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3290328336522064967793440714305918185597179133741067302421376164585532653290805333183270597393440622313114565479549431220048926580029435423461703820083378411488636412571713623532714212156569389793685065468400336135532784189010371679656793846415623 (-4875439195844024342662923/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267156491476111683182851214010235774287063490869695872701788434507267477458533872048147106542036216487148874891321409457211089141781715736076653519959956275191647044535747634597446914027438713736870616880305722167457717226147881093413244720009481 (-4841104261029281917222341/1286500000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 472 41 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3254783026959441810111167266212273517924474118114993057633722639601318485640278148927991805780764397163508850778718261556202865916968173439313654544048093630736301871017583294698231061524433228168534707275123103669843646775978250128356236152283266 (-4822769967734124634685331/1286500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3242263439157739107471461599187993658410388720337336606082777516747055113132542365885339986309155523359219473587628017573411805516051940613077859573481348389331814857519934634400673265545687798102261864932289945884065788753291722074880928823267599 (-600527380073399785255107/160812500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 472 41 7 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3286571613656284302164847203632938237577375344060073505340523534900095267332608514264820364406958269065679783935983799028550812331308911274078709484338058936390576097824755178146631330287359319381701816849584363147396437489645928722606711231107343 (-4869872544031915033039113/1286500000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 472 41 7 :=
  .split 1 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 472 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3262314601355242694344595988357551918367370885778326064566149353647444321545382465548078863676953993670281376852162918230938468275665173673851889913432079039522038123396199479874119648841061507833156268105914254909522173846921321991579768868389137 (-1208482453399598434118463/321625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2556735997353059868716672041105933883453405156312727592914729628060315570221963830692229028353379760737532916149363560608585975926498123830896083742553430850358575283786349038728355535384900772835710857098230114525432269456252862264399920302969104 (-1208440292406247257593901/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280870669691623316306729499378102497783264595691672953407603260959405262681952120232876234169300886205919231566070889610593347940638586235449621016456962136954855813936358859775934800815606376705569630904017200344892520761749813816415091131568404 (-2430712610533562133181917/643250000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 472 41 7 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3256877148148405144406023268394749097184472868232928425815601367662176616454361345425414989093994374843864612023014044275412044940369280073338256001477588479810267711958063696661887901049002708180181967793353639851590624227192401286059815732138261 (-4825872883249435184410269/1286500000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 472 41 7 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 472 41 7 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3273170780025255039731921210840479909084320133019558489050111302243070566838778002783963598965909503588957101252594957808170574501614200178683614949866771881989510253688884846736372806497977146781962753152520761618376487427143783539475847155962127 (-4850015903969564310033969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3235395722901980941520321854227853499217744689051929377931103667754333804955691889196509920541341213977275007220861046118898044892517534770366179898161243346440312412707723607746801099303608182517403301340496020154754222404557693548950467456684303 (-4794042784107368068730709/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2691162334818114020395417846223101671261781781329204535033903802372429111791115907588121200290832679866923040795545376745058199914700962199836848983470984239987279683492131307730249844985435619571648346248016033144487147176643615425943127167492369 (-4876651730659775422972173/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2593119262745058675454314494623909060829006492668470704082912620202138179874031779713183318022737282938697989672879233865274246668989423017952487794679794977566064668581259376186463707263909319840934874330478774683506036191949060789352353851265297 (-4877552510113981591160529/1286500000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3266573873715038563476139186384831386700734944143482258221845011449247448301400760400311010191767179346186547651895339158122534039121919522438127532464524716661830402473709415192365947515192064562267104707967934244308441902441244143213476753330447 (-242012049243574437781857/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290106078056612626477009856510678561322743568138072291740454547534920506206166232241936464200894810465787805571222216363925871610169091191965000910468320851890665582621873277036095858114767263393441597523526743349940818449328160071485866905587983 (-2437554905370609262820403/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3005961692512058414669270385002168750380658143879353607504559918449723703480645812429019545744754423681775031039274170961396533565366787243367031193270164492076362470328184622727477752285422629401683408191753685297436080591574281079285860207055119 (-2425701065455550085296979/643250000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 472 41 7 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3194287075313168740991787151749396847998463661218062193817040923608667035653874950652567955948955175917033578777304832919181794339888956661799866088421127157744501451426153927277901248049491196440846697765682980075973871050890607501895601932357907 (-4854238115921124436569867/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146519139013488346245230038992000033502795791989069135795494019319656610274654800541905324316073125899569453901850231250042702041087716259054771461443317078102265017016298565987416136277248063941940128010790752205180219512853050100336522828058755 (-2420450474853621231550527/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283034492468955462446033568671220788622092597533034373270637554371731119842097082757757679630560728892801626191074177281022938471181423208099562205401706750155765152924412659132683866058427828175821351001801485800893820579692783390837169238987027 (-4864631388030251065716039/1286500000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3174673605750548654271171947847500168434991215562259670037768319778666349876462528344476619581257858307351290495081970845174327336453586685202734564066867560655625953336111650435716304417068038543548340443328276108606974133893352916281319468454164 (-4878039937954180218480279/1286500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3048702128257867103286564181807595881425865805359461270333960313340978903690437611503484722284815045236815980590640244947673635477603429879412538626311225964682829334015104706598809037538850685637394983991484114952484372803997980795720967378587924 (-96530288072565744833373/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394954286958704729006364982211842399977292703169574280635472116181983123606875169485476703877912405778377341276494987972696891135408025454642457330541987894446729278384988293906884181744352877147608861105931266174623691246723970806295117908824340 (-968463810848621322557151/257300000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3126189639307275308580840215953259390049063066923540836873347972382905648665847999170710325455970746099521395745261928455662156307031464683566011539331203468349013255606185567230562010563694874674853125950749258214401237020079065006158232088891668 (-971571776696127973554807/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558383648091266189715266831116837754737221481081828995294966640058771351865579291866955218917422011960053730034905801792881100635373772360567190655888324580599701133249796586208776246167530746911027145848133356916436444825330621790667850130284674 (-2417190820334997623798829/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3057094996533558380159043781133141082394754070627600796565851027180664078847258752875095443218148404680488220855428219003511952811804363646869795603214301306042838436437749019035669865057155463089778539936158057126634112505777989337506943858528532 (-4864306950742357156054167/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477086590999241802241643048210915488261897572956264055780266695083908309364994273887276571380172216825823469215387074068839324023290688641743751101718109322372056623005582918830342707473922851910400421340983406950317751856078533812743371971514644 (-2435488716684865964583633/643250000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 472 41 7 :=
  .split 2 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 472 41 7 :=
  .leaf (decodeClippedLeaf 16 3221620542773181034286670963260595508039259208863602532585222521793941520157538337749254042066873994673364971965260813125152992955323151688168470565542729761582304197454468617256313777032300453400129470788217238640016563331440852077983751205859459 (-304598185596554402975589/80406250000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3192916173220858811976927844731237789295465048946197598589211713028803829536086754221732510319031634487609632288387820650079090007250288599832282510226310712600420893382905631915425557263527020300862121856335475846259634759947508632353719791276308 (-4874070702849029406159501/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2712853880659967957869699287437251093204576772308911344987633775119584487877984616786815457221973430243891825468764474182170962811472998205651795139622075058853211034723296075290155094282952234023579002771317406113101355326273728287102000345010452 (-601565245810104094404519/160812500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250482600448067556007672829581385961334455213976494202782706275302391663408477260869740753897356752712737022363008140986541105313204348670710685577456760716454108221985181401753940649185734521997707871191212618410901130669203499704578399826497812 (-150512432250549719849619/40203125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2790150493749303711849227339844407132144078027739142535766758457261679994377072778220813262483403342316386437663388553216205637872666002244728617689299188908230271187594886350165561693689454528229817127681105035686413389776964175499279710635839764 (-2435006331366714409031727/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2549440694671793164762924320737213369757957688092929138711843979439069020192982208449500695053766567359673924022797539588915131894072065482826069568678017230193892020083454599877675857697788696206235816464744874188014814343124042075145326573801748 (-2409099782367928021871031/643250000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 472 41 7 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 472 41 7 :=
  .split 1 true packedTree27 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 472 41 7 :=
  .split 0 false packedTree22 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 472 41 7 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3284575194506921730114886068626930281188034056330380360168679932115787016131259050453927662240892253664460404412577104241782523866777149533326580427161235728740488799946502967279389112984074901778878024582498724174851413347860927833102222408700171 (-4866914453365610671437543/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019513192943562230009323755802380960933408618699331487097698338847589769745927713839371864384081859770018917468293328724702562707165009722762906372711579257587828643929908432678487085806259788304287173843247941943512220523324591405374194330259723 (-1207529061962601234903021/321625000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 472 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3274887715600928013201778156967181744450340934469470826965790359910688066208805408540487381895719244984851765171465136412468789996231543363099479106336842768052833480643068155785663402762580463208383168798883658440509483162351215926401644965548299 (-4852560019896324673081143/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271941443004987356806249548561108973666356639843036733525170719916720241373716782263495468602233055528396951062780550736492075929492331003997686065693230433991020153287783407489526139900657952968320412071452348259518187571713454111759142043406603 (-969638850075833140450311/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2352618438197997670267689420495188685492351715070904961351601149952157767012113203516859978818322182283817823394399715198428776799758419376121628150992248973617106096885640747064473316049686414067523764733473748710184604068156381037097723199037707 (-1213436145541960541846853/321625000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 472 41 7 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2903977823909171443045355575061392830570323958270062794002578744041372489994414763479162769644878431925773019850221357002443564923241159700121763757612291531863979633384328914292609242077053889298255262115992762286341096644599156050670216897572994 (-4873127156212104394255263/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2966753402989685717278623173270462321906654544393663237972166810198564157779945992941689274265066698314243548230343412765770361476217981790127471623795282535846335026408961407111594240013257252052115253079697757212010445184891408701371067961430146 (-4869499543635272534836593/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584862593873545749325976153514620513611879207348430450117580325975815949103499759044409960120068269417331173053309353697603331928377960825608148854356282482556249442273069295110085425223206667224812292767756391649707441805475867723854376687485058 (-4834611760012938200145771/1286500000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3290591358435124330062908598601365217548891543903469355304965819516616403330038861178581802793868938687572126465962444389743750510770390318980694807843439862526968326487165327167852878655579052635785010897026072454491354892709132128837532110442768 (-4875828817815031437101739/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3291738673668481809457406162316407203880254445937869477721097103419615251917825367056834742291076958885583764347803345091082310129065471379582454744558559355251329187137276747168716706139204601663030661095466110176087982836785746901458965023838483 (-4877528762045476718787513/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2805823062594366028391857022645324839311196703303662540043463674165612483471236163172642194298334797081845530904552580480638305040144100011651456327307730689430063783409427916680908362433592631396792003600312005748519391695075533927001296136884496 (-4841563318112571822236313/1286500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2819228141875210025640215487211066670459892681408614794705230075996979099424628078493896243987340634543357153988148969446174396339308838459453426469441183578950586746397057331521135615879931982818668370967526489357688798202938059396410873175490836 (-304521963551207201496243/80406250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258281468453673579325814904112119536314571263602121789609834301372675253194703397072582262533646188443162152564797203115026143605817897872562421396705749474976614623886652952064349773376728644993579206919931048931566647976263367716757248937971988 (-1206988416148479516998313/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2953225225911147583667594159237286081034768958613118299122491650569088952687535682522151445115906350366895647263001775629975910237307077769912573633117106463471755817328146036950296050100260103192886478961661873458515999120535902972414277441736980 (-973710849217736521120551/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1666174274643454531506954751356125105885602795229003220110722374241041900922113633255077196337794503725124643436775624407092448736202574517259519250474793682181786667382598674954093793105426957274488431744687298105481173670563621624591743567618324 (-1212368902158419098559433/321625000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 472 41 7 :=
  .split 0 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 472 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2917404365861471581863916129922820046828432477554721314818442423654008703173170170629965575925130628712904279466508375622355717981362705682779521219078437065580558626057980134788622450270021056616874530746091875346730024581539033267658466353107211 (-58241839532092486659549/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3022538845236962384219921509013029371736146547403155036169486526145286491530210637867843211361845681732122733999789398092038849071637388824660329930650863782160545794646479274389025889485204819701816698614856624433391404834814720598193720208019723 (-4845297539986245442198119/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935557525565740357442266718474849425948643401760353148274331796932584372144149455047832474434732793238040025403208000333310983276108805306783739016979986799827362547083311461470445731798292081462641318894700681829142752062498080897379495492460811 (-29373472619166353045541/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2249082432954269609890723954842106369783199480298005313393611095947916592090684417160665908686541419857922444438165328696320577574154026735160593838365995855479040743490571183556849109469981760100953319109613288265430633216781306100792437303197825 (-4822541842527725264273493/1286500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2710617621366472836453525600616052439478725238109032916761542751440330048444567048261133651186041068519797102338657498593383213022526329686197524607059899070913195106017404315355623701939805526958582777116042701261053947548734689254515825533411458 (-4803577355623051749125619/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2496109316158198388494745035233225373739004551723244803838958829340946186708675989329963122481898118243413222359044884216103045098517749028228256574200489681842005946424035101489540748971833776885741834494788477396745438824191389570735070624510082 (-486596914782526805853189/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1833293470122015892459932109383698937100207193176783319200795347799035478906241544370419227608529910787546618422495050222168070571494949245146725330139317862824521683977813069328197113874863757404566376319472111718273441651910948193394750631219330 (-4760712146937441777158907/1286500000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3014080234506472029215109446871722005403487571253795556437404169967952428485220430333434887770026808695800902871286367917494357682942416795363150106963320883279957663035895346989855809987812237812727950882430855313331318665569556618846884417392915 (-4842879668889511516837761/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3183089160903470783389600162180031125232774910180276516811719470323041646439876849868525858193117992781119123445460287276562448560250516844259335816426439247995576585128190694368825967288906485820019002302435571832814301965903178091870327865606416 (-2411867327824428740164137/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2888284104955830210547362562582502663678795983436263026328882877693392397854214441315600297343887457990360470913088330290038554590085781542798500311219395314825987453311177417839721024103104554291318815990776487437354420801848943279645714876715280 (-1214700927649870644587409/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1798771831009496444357743155060041786901943233947779827451165344119824906392955243282725785434870401728419379966748618195970665647449909004755832550669851653432519204876995567875512368925109588249305983766971071472600217159504460738687440532869395 (-4868722039084500921179763/1286500000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 472 41 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3246708973123822659616298741791142969267579244733429822770096218684789121919926292487987152711290617052497453521869258900889001421884061091654085474667562148390832670606887980518252202753909225437696412993965870495333084783575577493988969921007892 (-4838623806781658234497389/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2753868785342749126391807890064842510123646812191850604905855846909554741820191602735774273902254090613520003832142764255796139653864447982278415648991007614881111904166259931287522071408003077104599567737987062025231498127785337411558287614038292 (-4864409828956498812469863/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1632753691414164072988096542526101119789332500998260521818650562477369380761293966640852820887867539652372835327820604070608977702386470139213800862587223294037510908822277183229853573684788725150938162929598953531686945942746153929645926061818132 (-2428833310349988913659861/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1629639520298558334891651542243078062602613472430194927101373311344158126720312502495640254886661325268539222972968123004865937335258388773852549953891886866359378265011077786119477139555129251828059671109366833390041835840050175269365342930260097 (-4859007100232868591781683/1286500000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 472 41 7 :=
  .split 0 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 472 41 7 :=
  .split 0 false packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 472 41 7 :=
  .split 1 true packedTree43 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 472 41 7 :=
  .split 2 true packedTree34 packedTree51

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 472 41 7 :=
  .split 1 false packedTree21 packedTree52

private theorem packedTree53OK : packedTree53.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 472 41 7 :=
  .split 2 false packedTree20 packedTree53

private theorem packedTree54OK : packedTree54.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree53OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree54 from rfl]
  exact packedTree54OK

private theorem numeric310Clipped390B1S1Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![0,2,1]
  invFun := ![0,2,1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped390B1S1Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (-1:ℝ)*P 0 1<0)
    (hReceiver : 0≤(-1:ℝ)*P 2 1)
    (hOrder : (-1:ℝ)*P 2 1≤(-1:ℝ)*P 1 1)
    (hActive : 0<(-1:ℝ)*P 2 1+(-1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient8 (291254637/257300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (4001/20000 : ℝ) t a b) :
      (receiver310Rule a b 2 1 0).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 2 1 0).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(-1:ℝ)|=1)
      (show (-1:ℝ)*P 0 1= -(-((-1:ℝ)*P 0 1)) by ring)
      (show (-1:ℝ)*P 2 1=(-1:ℝ)*P 2 1 from rfl)
      (show (-1:ℝ)*P 1 1=(-1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped390B1S1Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-35109/500000:ℚ),(-2148431/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-35109/500000:ℚ),(-2148431/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (2148431/2500000:ℚ) (35109/500000:ℚ) 2 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1529921/10000000:ℚ),(-1911923/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1529921/10000000:ℚ),(-1911923/2500000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1911923/2500000:ℚ) (1529921/10000000:ℚ) 2 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-310279/1000000:ℚ),(-6312193/10000000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-310279/1000000:ℚ),(-6312193/10000000:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6312193/10000000:ℚ) (310279/1000000:ℚ) 2 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (-1:ℚ)*coordForm 1 1 k)-(fun k => (-1:ℚ)*coordForm 2 1 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (-1:ℝ)) P 2 1 1 hOrder (-1) (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩

private theorem physical310Clipped390B1S1Grouped4Support16Ordered (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])
    (hMinority : (-1:ℝ)*P 0 1<0)
    (hReceiver : 0≤(-1:ℝ)*P 2 1)
    (hOrder : (-1:ℝ)*P 2 1≤(-1:ℝ)*P 1 1)
    (hActive : 0<(-1:ℝ)*P 2 1+(-1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped390B1S1Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])
    (hMinority : (-1:ℝ)*P 0 1<0)
    (hReceiver : 0≤(-1:ℝ)*P 2 1)
    (hOrder : (-1:ℝ)*P 2 1≤(-1:ℝ)*P 1 1)
    (hActive : 0<(-1:ℝ)*P 2 1+(-1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped390B1S1Grouped4Support16Ordered

#print axioms solution
