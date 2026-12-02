-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G1S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:38:15.976802+00:00
-- url     : https://prove2.me/submissions/0c89f939-9b4f-44d0-8cf5-da43a1fd7159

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

private def supportWords : Array ℕ := #[851510985434806770496610283140824963148142241131325828075534716240382607279219912361838866643443947200119343476481498659678343512899991129206374620591788040263389982757837872889859599616837165733741366984968060892391514837102752648271045826660835390398003140941963151648150236023156995970892017469790702366407863606696819477765414231579725830131207279432686116232587737718729339704787785235084484987427873774577401,
  1004687969932946204429115255270537501671388491328653678455967040447679582597325796690828118075713567491427069853374667890095800860512029874243041633048623446463429467538442702535357805966219035211978084354979922649535003281184404409884648156166651743647056656347095508754544705381297832496713871441941757626788677405952956877530626838918455165500412195486333897682056452986682630165797479871744406168132884499030308,
  1004058414704511379554231211588703328029527084625218459217894219769268769008606587107707044672620449262494364754161506536861541077742735431320868463308920686250276361271933500181433125512589180130560030938583810140912457485671673952746852200882150884184287924251037694536904714181206089101943590730432829635881434371149378619697726618684704985615906342546132769322374653790739169007408690945005069030772800594158648,
  959684471926122816682658722667167403894773938106911669723458220815176665209462746110656920364099220205873569922978282077175183873790531140399592725716333226779207661193569982730480583501173334200554300890261915544491686753707562770428529040525084532491562975946258623633269958704508307865990069649579738589992979641597571568269464271718262112912510303051251414838305185216540047127724437962994863027213670400911526,
  1053672922059552855871411925085081825374725864628336884122765297759829896663436713669224848211224674817918261650262263422280688422891638426977775553504276983785240297588098631571761999997350047966697813821394856529777817512977573574399884770739424689597211443659409335913453004424420944660177697640714021515459310250730298867681349875781627399220680463102734608479064890146528587897020478976613491635672090592605438,
  979734979037162453159071014062370584578557445046520310742288401697317685648744763522887585931825162627219793002331052811049310166540546347278431615280874247395465583389561821403102529854300391213453013954314100083272957069845542510241652187680808012126931845864172370744566598077555581120030518923716558104711150849016976293290592511710805107380977601750585956692476831288365743559630168377532680333454264463912102,
  1085690242300429641726482601012489171824733704777864946738461870959291093523871661083484522936459260335544155692750776918894799161133290524837684091347562333836031974775464553540244986369494561351778406895147534166254377746678789343050074563074004689651133259631232501769989162885849678112759695940842538502873044536550234013181453381648786723824324446714924497587081928035453890607733691644577365731944070059224638,
  1128072931301529236651307560461777484146304989463067081970102223071882710023252465785608793842827129071416576704556992024126149214221039334175892815307687391790179670379903425244081714211578923086502386347097579965088363194009782321111890845831061763551299994540864333619341298988478047113932075839316112940552462574970507999689127639671405380593730426918651784993032684821567243295879568539620368988942208986992156,
  723209887459678472926421836453094588028476589747009692177980695748921630958607806542252195758188971154466236086805489011788624508777073055833079740798342420031162822130360465396687048133023888197194410286757992735733270178771841082170485026332204850669722528102894815804590375695456081907325261410801523433931164020087123419421907036959958873888760257465485005621138422704185831999699774622925143001168599628028216,
  1089679096201604179570781199681922760902476543414708832969753386076169637853498026213015880750099578094759328183021566213156485209661742782887940470508651210268845442530741541909937131672077573149453397583115727909795612990543632777258752914870149309780512055855161334069679344561947789006681559614705162029018750589290067293762589021444385945838249367916197577324152908879561974857049021621741041937429843592716962,
  1031374291027923032331249484484448337291345343449305696745948973148335843896778894397829319588089849894054925853226237685599790378771010783936684399820876715050616995705982010830168952615394460094822042875627267218663596566665098228098243231291835157449560626969328196443474856553257026533636191502897952258157311679824043193866418379520043558481148173515292161965108601703492702910918722476949146923881132596308203,
  1112430583739008337147708711833726414296807204098239968334297499222240024308961374940981609084124061430366497966262185067170791130553485011908501495932842481918113997405876215118876120684524558549064374843169746680100388358062582054737670120730261864818304161620410470864936854961029418471603344421633839671121864085302347076375252398413991907883724252421262357469978239094891075876847935111360174023833073421316840,
  1142106068804087812860370906641281908353180497493596002566759847065050626956301043743204382597021120724496241758432978708238134216649470190716860797568247312239802213455314907358975372322181335370573352520896146990054715429682063821776775060402328815564054044320692038989582496026699930832948131172280196240385622748681604229338384087999197723678940750826931908073531842971695831949549579049520208202292369874464935,
  1042667103376714838900990224564910629684105044744539856886168998531802399394821499688256920486870292969053939030819948068144327645993117131715628423448690911826005853148703879604389045748298639288934252199294934298789478828928501341362679113950641903432115373083730192734131121305626921384929458746781597762359094383790001982061068581427858680646249311815938911211223672985738476061620181091217117242361826749259848,
  832915934719328517516196305561663591779707552370724423636136037078565136658239442801256115788099381658324603296667981107318466931357995339859158028778350497945064086193450915005263727644123139590830820619527642440528872150656911276022751518590064535777349978794160769273839572278088587758488459375785854416102210988085420711137626450601340583470939644150465662544630313690613458240855039761603827785279579750892168,
  707043945500736704318865911577513088177098205774783330494064406549972085933285120362131600571200934336384097549373683254647845055077303946753366462156878261534989626141389646120364678131739051653945004991176471563265868782551938641286910253069336031857785956860031108154513266738987177046579531819596222582930558624466565340363599013018832647804128645401946854660319413434744212692669286636155529868439780088516296,
  1145334207563785124532690327871544533744043944720065374862577642228933725462756082738569748077339278246721283519231149514621417222501573673526885917634540711602174916496936436301740711576298405023408373277069477643860253116884116061410731907424291937995575012049812212424689819535806896777780946684987531806898532018840240200976173665582949573271242054950831138447652811039732970586442722244723253092628935428506420,
  1141397723983605844502156035598064969557530633247032778518657904363983910525560799723370537580106261292469852576483028332164079325171434921759154016284994505844399280251606051456727277277195678771269884748334249270755173836105257229485006320078184892881741460830466962896267600529132771936551874827752210012878686997663911015227700548084796573673937538542416188817564763912218551562285660428345452352553515896810354,
  1208119638140884684024128771089756732531509364034411924008655781803247034467864475382164215351066345164991743465474549271033891851092729010180157085382146502900129307377130645913493399039793927167968216467280956715288153086514402583472817092141314301135477973678826897282806043464092014124226586105642699486701216021717693319875030217214295724379334603706932430240499185858287139417913272194192591895757208674893681,
  613820841578126710136750991923559203951363913283164752430214285074619754132379586267640486880285967377310267251580091331443066689107747128555026974459029141165996072297218524752904097531019780945830618623559553947265812032795803190563659683440707143687061522824328145443240950000845219415076562015692120399131674932814254016070801404863020168759072535794010124441302065631638060128844640771350358569826398972872456,
  1030916728719543742976355850665538139902859889231656663810385333946477629603360282452686825817834561468879062001457153945269581238704896482101456913934924172207973778982071597411297593177301697601697406884285813111513417117707577443559312072229954170398775268653898521372842029192802160121643913398546804061407042873515717081037881195578322358436812996513638764429033532270057678197934533778507260619972955881130672,
  680802839182632930549715766150691134584441073001730692603053262756434353597972456629979648390337523526183695942436681156440444375303180178208211317456467307965935467638363765511247243708057560867284400938923066417326560391415867619828211688100885569899721964871112741230274052039223869246070327121502484666907502322866743535508444743971462609078970272696480095288158407807522469430489012359599442480731410887457777,
  1079885998699896154784555047289817001496220232245540537602046421702495008874444596693409497256816470858526611449785082028658351527749266989889802192899412006006239810619892553923732047968736860891999289451124392063669343055214630564866012234019998887636631205765548695371311007819464633106613378112122168886678884028939382113429001672542331182788718083178120541013133202798851276043094867143600316600680233047954368,
  619255585739128923205112671340375066360805116798165239948666417778726695841889955327598913164288469629668984789900942204983307114424734839156924501162128875715051063083826298496586612495817158543072207413418131226204233379864926705563537689354529003381313829403977800072744108382135468892064273260934107539382184839852214095652528193476598905549961650286625949785182288994806140680479075927315875709681787225826656,
  1221790754530562567443101665806124047536977753969477475620989146014341967376812362671950504786474680205946359599630714361800984687552352326313503136556471991030892995375895090310599443769938924465846126556169326309777135452812543239993667273344907943341038154495206056837531966286752361214575552794782623507648747215943922492151934184978192886538314526952262287653445182683957924659272670412030132021793921187495402,
  667306567662322624285573096866738534185110902831874604237968668443859823859803324774083038343949386167425744377874824093521539906137550452570951481622089456427841045512461687082512194697988308824792945037191277335509381641590955751692179517630705714151775931028170553396252887295313244520121864822891753492327883259170784810458205840552001807438577352455916570873875272405598389629195344466277586136158394947410385,
  806418867890237009913461511996818090257628492725428158943981205885343602436658658342533720742387529031869637369518942092389552761124170951224283951771175806655363253356976188244606564643019351805960565760447624212158956622220784695871622454216354699463189160383372704063736341332753135323756539909885753769022272394957270243104588856883985161766347057757551376192915081543291324051488932488278337667407136937204315,
  1063670501211035347179304041652636824535784544323146481507598906564227969834831338854416165047279253674315817601339488953584385050000373127400018138901438473823926872294381684918239820130377120312510271109038377817006379265340453349972646608422982638293928686112294097877643215044248854417882056605475504638926492667668498044137039137385310714711821627684521388840706644615760301748774373104340146591017183691520741,
  1197010124437707345177056001795055776943769283314618821757318495256660629045499131771196197441587191886989638739832654384833765925150302983985484083576703615507761707178852906994995098313533517644986182694616747603916151808976404397797839262974426928287692681480464286658297683426719158710767613482479962619477648595707108489134023891677353311180170531784109916696136666700321320633604926857458066610952207668354509,
  798085879207829417060917682131975045550444600421942919200625552956567057272104084351601725218329305208224757707006516893231968578749269974313369753297050254823452347310120356741787584214452537475625479168236917829323922400543785493221058805015633778798422984569021105701677022283758747364140194159947776547465376060459902373249931908569285025609650956103504183392442011835624859352436078676228776547883494351021127,
  777098872938150842372829434495392496238784055130454293945515821555999271880721440184202760677457495356069447991548529632559703632766711338228440281021708148920193376559580411314139897488340634833793769654133452543447159839045176323585974852556374905718251074211209697964114198886128930502038097383254818282273745141169456930265406525089691614386428681474298817641198400060413595760116645753772345997237895576954693,
  1186592736863362368039446314340374041171259914033800756725163256007903563392301144359886675465021382631873635304327441911122470566591831880065165268125647112175006250410987052738168423230115623010088431597810078716714646757352692797697702027191884289942181669425623363571010767803937612907002850795903968670857164846789405092110021019742492952254189559410155234216507028534934653659573468975619777751934069736828269,
  839381399465773596392364659251639342860974617221594426205223469755906242624923789044212946581709103740584608051986593227814159449842644840248505229941423449197580182596498787707662502128145687628797619166618841511491343986521627734101737592761565433117041348584182369410120784522955833265026688328380896923217409452275578435270746777961260891014063204303522011252737870757740039306644995937928175731430482225872515,
  779239346178849953838339120973719650672440418380256911686820632326182722744294848439649539498146853891621858429453612220340347584264747701964657569635269712731830465575671357932832782584048128889480464763538837530013436463667609416513788126780279853706326697435773707821382634090392712881878100422367502664049028720017054620286996267661477262370105340883936464890340411214162031710081890243508098509189884915860030,
  810357687248295191490956631054531308630431642661608786252799585193565206187567489300574963250332200506668482431328625797561995034349342507508151437247941925230055059608127744530319466197099792292370163936785641924972499798648325782614846210433861691927933808634652218487772256519866489556025812797371868377196824591032971497816250651367159724626789540932324803641344083688469800473900248141046810097749106244884426,
  683751640888860631367489938145260570399921829882271367201780032437636056405812143121580652689264042070840504308998198694860453322526638309063221869938076617886771493975678611183941213204711142467191375010201728161335488641318043296246917288175839734616593194040340115093706512401771790344995482423005170540666381999062193258545947123646752372241477943215999982496768116645638556109047520573348135599036157257890712,
  1053206689278987201702596511915709407214431732073677813607725839590935945469562212957997585458101053869841024867896785650360876985717319302330472983305055385774394995386441016278746642075013738236423008891501406300738624749143215315503330762444221005907576692636253643815421060639390179751614316921162847561135766166542199321256260067542767964980958675234982286417689156970662405209317751598002146447636139651138423,
  707574889124114482074159640193726143808327689440745537863304361422875975908423504557570661974337700629234457452992804842093701879380730199903277325240558141385590569593220201834464204081126268227054465002146662098702365017827131151026166970556604315042917290611766718402761191924820305967150571272451586223611535400871815493818888026502808115484502591276351339839159758801448350604603091444041645373505544285482434,
  2682371157028450686989363607611968570988449120901726]

private def model : ClippedChartReplay 64 610 42 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 610 42 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265508215611552477933832902115781923171641651256824137198621975672448515681755263126544403680121983120358704878627797678990145820009895606465016301871890651494855964772505035552918043104270134670886250765497810324599780156316954392473980239835265 (-1880552576412490593/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269225946221059674582656152713808342414419371508593832607820125147778927526297927685661516600421748332588106543750719749128171697290946009607683435833701998719775651722729423227794103081628620804622060107066523349710710795586394131720524061901058 (-941346787171503123/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256536271957455882273379413947726076247886866736658958119427311413327048865084326442312991762122500955630137621515413329240486366630896142967392688923962241597060362083590115847080692742471759860210190979418964755358213606038083566070683441987841 (-1875385830382604667/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265508215611552477933832902115781923171641651256824137198621975672448515681755263126544403680121983120358704878627797678990145820009895606465016301871890652192910633482253363813122106653991057561843842707554883583192631387397806265963647660421249 (-1880552587084595373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269225946221059674582656152713808342414419371508593832607820125147778927526297927685661516600421748332588106543750719749128171697290946009607683435833701998719775651722729586096871124565918805433444565790385121724530304001525806467334701456457986 (-1882693577968683573/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256536271957455882273379413947726076247886866736658958119427311413327048865084326442312991762122500955630137621515413329240486366630896142967392688923962242328408968350681026205797788288537109063000244301525042881401894674501840524957313916633345 (-937692918075246879/250000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264441724006262139123297557477527505200466463054432523386784358678858086531701264840682030472564361392831610407721645393290244059073569145879643383753077598551614008673097230186932692854695767826422323594919690222086340618897230086390552046960768 (-939969231951110967/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247654919530693379858756725864148771449635902065544950626901122832131373594645803113919308719949464438536123492565204407311059187376905170567110896981030489464493296996801379377669960568803864760704961107476570605096771844459645829782317715501184 (-116891947518698151/31250000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264441724006262139123297557477527505200466463054432523386784358678858086531701264840682030472564361392831610407721645393290244059073569145879643383753077599310670931700499810005539188128106056344223934115920150093766076783469932504526997221638272 (-939969231445608171/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248570573356370627635866668105362719813844194171721126869014466387854883925826601754382033542648663589924635533515261474529369142916598313601680946965455651269349158851917611202899343658936491265782240432540920647229185252700611053377264713367811 (-116924904977093817/31250000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3232670927363551255683421252322029974286607928513112668414936903571498989771377757169443422685380383804903740656807927900408666524778929294543098576264886911417780363549778917875711819739115351959655685222901314398556425390559904178920363000467716 (-930821063419893693/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265935255051501916691128725351859565324880159043627465994128696000919851557708741734496543985070089668746777501691950610079730815237285790708527221294659266043399423963502955864800560290557524945016987254758331101454820726662733609916576937959554 (-1880798539116216717/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260425990454854954992357801967677447590429463063637978836524679602326658479063504882714433066761673785627630662457344613057135833556133645017980444633696610127980648111955988293416582389462292307425996160306846311081023276869118399842580939522178 (-469406463639293871/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3214651217438115410345277827728846234360643772673075329610019740432213597045339725045353460114287886417731891780315951264662462742168605250911103740503523742496726084134158542131128415210569302321784430472595297535146841439064124369213578220044550 (-1851264879693941571/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269051249452304128897410935373565553190704693658232925259305232763736264181405581834990893189079924275706796131873383179529841653744044691433696986309449184801416479793045920040664919430716111735193139313947299861564417098687504344774569879306503 (-470648243151412083/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3205207095011990009795793663864950975499179622604353967761607010289236933450978156951655841980787909178233243018757587275056937441540823495409449219844218517811723482282670479062308494319890824800400424415907682000571479642300999437422885076320386 (-23072827290297159/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264742722345271814918805238904210087867065679697390112145833654766844529294559379976746133946828177061188447001640574196302435883619870586393906887425236140783781339804093829143064427786419667333408231052990432944101388139466568512704469366898953 (-1880111785171777629/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241737265096963244160206684722003915893953524147631089744723289676200537133280516620523672559396959271705927444833712493176964022793919539054584893467733273512852487568720026066607874193418702331362898948797546972389896527478166525815673208078603 (-233357911649909241/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262549336300824974524308828575943048517674158183088531251222209474135071989410669479439184796506221987507327210513406036787135043913613301666777725547254760483187397410111212189346007515864790815330865535182298672023300737274363346658959990620429 (-1878848637611419989/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243461363578765188444442472013174091954316005695900020632046526602279237072028844401944826382110771402421469241095731628141069753070718322262785587100824013772689258490540958203986305231004813771770852578666570323993334399954021347771792603644167 (-1867856176402374189/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219121339707419574970118817476195737940052448109152274044579705745296846425046782685013393953732761750430832960944015951140125067383756997782270212195384673328971129603632080263436284425549239959340870174843884205211511427843363261799285339750530 (-1853839162677010131/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3213417686861895084638211523818512788110727578129814101501968485020126211139502834834751459072539337695045333274269072563914007653264617139047896705221367069916463062079004628422816973257696699435742999440163920104488421290642280234996798910881921 (-1850554509769878771/500000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3244320990455047622995873288916429439887256378766285895695925957203705866169207973298686181098200203116372915506051740647075465981523091492931715563667135500783256670478721337133175278044934583394987935038253032312348592474528189505744262653706509 (-23354390186861721/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2749338911412862926929337901606481723341994359731019039385769349504728805212378974786112089455458804820308727876987565761987065625978833928951807102981613737676167452623074328138366044861205879696059108090949509313035602509396685398821853335306509 (-188067174510454742019/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3191078327789727447467907843129374854074660880206733022527188227545654465470463109884836873296687471383887236326150492171713087371910422094135341109524799985859768912192225055201943996407975208548919050463307151815755694303413832528897340101001485 (-46602863598016497/12500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2552334560841800632112157399503394796240881402916778687299166906194929867318795411142537311356860310571577032005490433533961822729763784063872546724810387204900096399943364462278000686802683729263978641828254187851663155219422969763406522813644930 (-1881626751891264829281/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3179794588741137906373784488432250804065196308174192561373282610077724702310246804296311803408621936932924916258599991503621080878110967813697084817446122596632695048311462599244786176963821201752156783240435279481436944303471605147878010212221193 (-1831191582260561079/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3210823308308877459610865325801992775519428955901058261708656423225809462080554782908464655141374779344987862403430613587645015942483956017448404144883852558096520712743642311867001369928142396560958994522503438705964427264377212538656347404534023 (-924530234524665723/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3156148064417743628797255752436227278700853290632216585114978291615557780794699892399892880164569120580579657600566786969575753415987650442388062825733237275238666281567117439928819888862826067392786059667607910533494877123896381012672011015999617 (-36351477410206728957/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134617827221916077803015414236511558681302770498540706005534443920299993104579406564462069337145178397802343264699268533361178208730365246759422233469909008843688857131066402030450348496763176456396874828986812419181109543650437047860892678844545 (-188268648372621604917/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2550523231186812404115197921723766283411934104463542387400450716536795743953177933128780483229173003648806871767089897220686068988290732119334616577859636253475923859464173049717883292669360401288010960235610689394538733718232492567968056705851522 (-14621404706068930611/3906250000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3264592744114394359016652207522753538195782010146018602551876194171974195959528558112264963138861693214709432768354166620492360248389688295897376834371982194736466474054200396769992776045993383113172610148280629385184956250916786897298904229773577 (-470006348836566189/125000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269365844289493109163300126184966390949625856337317870719767919226899799057525535658879128197317828099820835699883145418054466622138968264798911148339403561980435136274980627970196955826262576532351497658976535110383520920937734465634593742422282 (-1882774124701137297/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3244178513740407803583965809395015816374364592153807298957704249384050873565620021913744086942726550804989483566489577150065954672128944338076041779663501136991234259778171118795037627814118683337148616838679227411689174642634747313038991632363786 (-93413458142593617099/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3230790391011890635651236531912936372785370041404948890383921453175583162541718849826670297631312491242997852911168765020947627222852228438041876036013959431758265348851122537446100771414676353030784460670001468670029272957754786204728563825803540 (-930279568885878051/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230721653159983536418329762062379739733251129753494280104630244581856020933103932609374769428739068188408073836041402773388284286779501194773418157832884572501950612029630313414382979813289495572059699195848039450274436197634843352666658670133526 (-18605195824820071137/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358078578282065479761883725501313256681777565177317398454353039606614405799357433516753064111989610460699752962067832240782555450873302519301144770973823354245822874514597808104428048189965438335211338300160891861213574405705429139974118049906967 (-940314497904319620927/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2616650164740064350879778363540209832403369471424541820460678061486985436832813079759940599041781423653559594395875930993019231446627952520195035326586172937384269797758515784986245759882731867705175588001535334843168105114243015778245588048572692 (-936209428004430172053/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3219136681350001888817172461529628177170370021508263945329634244120033684982561281223567240880591223460737774947465594769724072936424298997459874552938189653542627865486535945783933362539521070205794747401862780817627534845818059973212876609728786 (-463462005797028117837/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087501038159765174281941536122093697286159771012587978531227758722998618435273930984627434593639634901686901331580258049894512411905505087256708411478354589775916485749923682957052790850610475489230774263212646736954160169428568125067228488622356 (-117016129376729548569/31250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269831537375608406223964130774498447487480379545066681976057125022173156768194944009457199272701544371081741710045546052843908335677998893624732761517089988769286946558645789792236028900774460105875574848920954591509240495061444957414439215784207 (-94152115358867261247/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249816372037269812907740989229607001851185228939607906574234189024641459873523359744314438309450678524967111405583024699220389549258821597149396663079828957728065149527601382847315791325607212703885443950361658827169630229855817479831485411131664 (-37430317710585399/10000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235808488623535210801402678895642989987028070970406893637478428113328561360124703537217566778106602063945973559067030500311145762620264863041673870881258843814037841522823242438194895894320697493115186318785838288679972333506950946380269445849361 (-931724504712581587959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1957621542526306691126528865621806775515049740172600880170313054332796802998548838753980536701285782236229579306163304729175822767676810869979964909615228087617181441952573349269500944388367024912226209871129676014864387057718221485121163195371802 (-117689302486504305039/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3129294147011339894225569226253194867716149825316062423396924902404314470832358855602910183251928106441787730477998712286918755323194518220061527317432581951454703603283777807893470639895713459219605981610083696194734745010637946507844656453681281 (-463740950302702305819/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2954624935909561652544601371400148133809777393119631985149636760075867029245006173509542907716153297526206703805798538285075222670721032229400932722016009260386028181168630004650567143995404526929542300057309659081409690710351090053330327039803665 (-1875762808846668999849/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3094283997700818189106898538246134322467457811581268192301245275190815570582295975691206311604880675172288900140961481893811562789922343589763155821971346915988011982648594132233597473177346932750373107450373797902776099068875276948064591216570499 (-11767392481055468673/3125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2287024294626091631879327359235676810031149769583439175310965530821827488995323250731471805610796948845534023169245242711309442545079252970560187293632252910952561488357330859912497779667262548591176436149409086799616952041800138791031024192761987 (-932150115828903477/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1422513827085531557661005050726508143242211669551763746680642383932604729933739882971428201089912220604505037615298854160148900617820975636843542617816690645333922012203127645918479294266551092907472500841148566702841801631531857814346627107934497 (-14932656985678474641/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2873829542715886315903863252587626521538659939122384193284897595944585932639579537112356836260206904920320676604177946012195842206629414567488813520935997110274831124268634952516564393971779456441048083075996311754784628816877685046676822447247491 (-234362415995078949/62500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3024042326209988524458858643633268222725752146797604489733058895873499276489227659932015311140639072714178275839997655887964109400143791657810396003324569581531746368683924606891854314743380592753879279290476948744897876968509559288543359854776605 (-233553209258645200959/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1851088733639764008078429767845029356470604980755372890414013969855442223613594010728587103981429365307290356522327523230735711910922946437996801735200878739902799451840075308372337315606202610637494070385711395231339835207663574111412049169838364 (-940041942223030312149/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2185360308387463252607602428703348642746533538685255495187889502351243888253183103405300281194803862911400448407191082834012871636020003047384116265667233580864730602017282296051390270504570217521188957464184954858572786685527997451104365628698911 (-46784015191168189533/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313451001613407313963702768674544367238455167605377333185636502850830462250609782873288927313597900508127512435815341393535905492975766545787869521179585216997732423310342048682699732688586426561681122828129593837221324189659987876767511329607966 (-1871843063948404184103/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2871861306346274331848318940879547773225230485616894069167869461599747625385798267328114782027594006039612498719004240659395817443898998913099055813343838031376041143889383364429348574966718327351891350894526517978671480443435612531018380527034499 (-1876927138345544709/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2433912890596884168754102945448373641477343468789241854450836957374055234742599589889350342219120237125247472041925594273415672246876669584379565849279532555981099235888283458045431535314106264437531926490785658086232633993822262169341480333951107 (-466689739120308498843/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1629036611977942049916325325860382706438437944189351856320071789975597886460282165971702907658831902240161653066542515189725700791022271645992463484184274099297771178291323221792336372980212085893772115252365354176559581720327388320890069132411167 (-1860925107351101132553/500000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3222115121906194638327105604707256284131884707855387196985596273072354919867898831272206472255367840988498085181543372988858753313815168881670667511059633538727981059841833808859183389176815699736591736620208009607725266207528325664841378992763011 (-231945407000360669397/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066321783364261802703858090458711099626476161971151011981172601493002989700000074002842606945578352457241491009639739277796813908024856575069323243282359532921137666290639037745620252130490970869811950477106165180277121298730601375779210697068833 (-468482440300006930239/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2757619856024421203698846538606523683552963912860716133252390037630744302401397504004486605342413564743667258030495559624923162588415707786807735289843332201560062798879192653851405565341310683778052860580663359445119092771496998045824955315896451 (-1850728477434053559/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3239714460406114324112428918622766960064286325088481913514631395490238915164852359358553398208997544887834736702166535757347272996603578647613045789929723760778309392187880726933706591237969894288297388642102123977804285412712656982104617935778072 (-186569838493913156973/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3132252505383439837929372913326904189182744109448002357503592886816233670511938871313363359054056611175149538437342517746711147678191446702774168094373277736002492731871234468862639433195374804961994131951507211834660749934041431581661329641333021 (-465090925902990096027/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2822640993152932908357663400532974837611436861418417998233000794243817189448007182766864734104302728382157660085875031757685412702640268306919901355307200850680605667826894336677152161953247064010764560186141487054124188344234174384804759561199903 (-18704334802815757857/5000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3257375061288635444233844484350247460706123703071764296507045391630011752380319733459694950615207291500652640234195982546801658810494731512605793095529016814575486554239629340894484457171544597047173718096941462817736916702036780434394508890480771 (-937934446273386615873/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3150365124713103192311614927258203867762340542576370742705871976332700626660708284855886959516060368278587633911838105051512123168862564741816124549363103201704049985014175282437858774990408976757679555647815100422699376449526247207611363506708769 (-926455867324008718989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743266263039881029621877514654238416431941996606085853358310750885382450352414373923719289632808628708914563916118058462525760904106823199398219810371355221423836128973289213754165126891630470437743795881740091219543532369378174120679035307426081 (-116372812140684335409/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2662746513171602413882916994333195801895952064181949532870356079281357982592696634483791499220086620492345544559862009358779767420090642158758222813545672679996330538957456704927032904093118554653154765051004589959197616587845970500093355200237699 (-1858665745472196489/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269812939866604113282175673750951546823145223522649932400052452457899796021405024894721760603158828248101125928625903931281600040401140104022666401953273388138550894973098208952220509110053406948080862612391078612072323883524238327036246022795544 (-941515804866076107831/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3007806622708524520919868522836804238896093758942383714601042975373495005897937502905314118438124820438425303060819604511227668566510286514778265820958304095879525220006948232225358979305989172980066470082947966249240825789861801068528889002590492 (-234733583718522642759/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751764282777546989866982973791793472174914218432198581738463217603595751569862564473572289090918238616325211883391497614181238138901813449096417958498334340668404461043435448912884265568009909920242932490876115324365582437811932084497833484140830 (-937222628378214365019/250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219260794978019625194209360684093644571345301160107262162773436454350730892324407778215393382416297799306060297432573857705469944434886199854476115185909904652619294282320307178806844093548175669531755113869200932840243396741211315587513112834326 (-231739929707203131/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3200403858537286806074142374437313925142017813388115582532062328100912783843981725531839697321920044437244436747055003721334263003633611053333777281629726461302236027917962474083599042780285163059987177664162895447233361723924111587898673909010710 (-936692556318551013321/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231820312725525741868051371315638993869750300813907129500401770209033083419873484166366226923674727476212741964338857716932239499816232545730466255946381809147204136374195120543387734798246693457316415111537049217417312352447050420802067777323299 (-9305761558467827259/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1738475971890072680529823716110281790516876979065037470428227999803350768666583768214681196577013172448299373953345587781393812721307510510806203297912562384904885224736350357399832377510323715402740674417313374251339570587408415321826461082333476 (-1869894460873014775221/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2022514450611642339457664481363349357928650806051513299950124709438974248317700236487369561473638235618049431537811018235893458136747680205620315799528473023627267134822679956784569821718919664002595085112887664396852439546317157219832919913955621 (-74941291990059852543/20000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3173406396492056259485022784213979686431240891767657725378262478367190881558967932779848617333475005114631679764304380591549915256650094119963772115945959608780204491167595510127836554730483557168046906776542625233395634588669516455296277437800577 (-94066298433315126507/25000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1537120325150654176744787718205902996770517155336881657557890627365667336388304856358644493138905085558502592296590653288985229174430757312528444868597689143078642617729520500648870114664035953762536362242944434966148457708047590877881677084496164 (-187874281420860007257/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1418516456620745779934896105462554102177353891359058694086367268838060525144381735774172714682695104730744880010001953347220356352274424802748641609923392245055775357062870986344867623046989751347271728744660409586898685380479010452520840021090597 (-186950232003126834003/50000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2543667236050174350209942143789170144716560609044653790166824230154297717328715658623066962696536336626604984006705027083153498212618010195038996748037163779671182862716554368140163568715248855782581219306609980035383489175274311328067909015867686 (-940512835470331991031/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1946898177159392529417080136191673176686612802861757988694692373994382194807622694547793973816922055498098270896402016601343129057436272667704699186294377642461046556044356405698430729352886317954133776547007754768772058044053409673358098326794532 (-375251280657012850011/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315049568583515364884907633110530317080805574424892155193956940895136269007119372815123043411530126776779603806247036122124107034099631909040485893956378689941622087370454777045949506571434467426530461870434579094200631087795016057009637719322915 (-117465427930896380139/31250000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2161495745201500154057370796993785526550845018189634922536590935731796515217225510339444266829583129833041422885106353847350969362943335481059443670327649733417640606975969913929566041838564448540191815848415390063048920538277700693748454976471334 (-469987615237532913939/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458670432080675767386840618990482599830929042636896626356897711207845886159839228413827134193453104749720209418151527330072744297893217262678886988153621935684475646121039879694475867585636889577885142186441150495638152907326114339058996645871910 (-46920885755333856081/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1014545116789545500749969110170531582284805974373320031278700769731883314066016114478088768795675768594425271928342954677855741554076113088643347768209753617858873294098202411945727602304074993219817516110769894877864911413296738931626530436743460 (-941127402461688571041/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 853036378236036371777136808112761806581920154196230404816485870166768622840350995040743822409922302221420752968605468611994728726936508743102821946454485404542938222260772426119784343961642745614638189741700540280913141010012186558805073939607682 (-1876902777099118298757/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1163932967919962047985431191662932209923329243291767542172387686734006283680271597344349920656461050062383331870355365763780188234766130004472531474721022075291002131764046273563656851002665500710813659538998708785022618451958291783532904349278503 (-75065894179944546699/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 707884148851724878400248533559110579768583895757990569571522834838182250874364757000415529698922981942628796570408501252935254341713956272187334007443047713371042009546775660829300868730713020446652394826038523083700818597420122461170297556971815 (-932683679337411924171/250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221426779650656381676711030040601521725905408506615462442184975746286153443514339371688964347771668642666054507481694285654260994022435449156288362469111680165659786603654323705417681231558515071785887561471657773408888810783287220955182443548968 (-463791703323879603/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242539953381253068745654664985635763255456642821150482135899939283732059120894170393677248771654161764723953467114232458681999076451301094393099742345883827464499334073695974681378098574697602859713816783430347255449993513889727548426238615953538 (-93366279484210373199/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2837150748840467509624062368907193471496447672376914925012844069041437988914743454507186169079736528906863642687955097938355954365453811597548782570154083150775356927844600969931218991443208524215522419205533611407381288772716283527130776582348930 (-23119047280684334097/6250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226075870385462798015228666891983237967076084570516246179630016126298895886457837760347213696241674744019228829063231223892703670949212449912415225196840490808411118515992873099038898648888964067539526839464286965402793423659393515409854011343144 (-29028814825927652391/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959961196787993685928778283556225130043541840372765854806566082319677089630022882348362088470565111259792513635663664409839193790076259196233145598654729344913527684441635437050474386962354300899211201355217179829930147179593142749780323589796136 (-117355908990473006331/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2873952327950403779563787062226056116617880394213071162499720438865787857675273318253590043691987013009572560312187036995537817974770351066350169812953966492780037186719676786338418723243429539982909738700405258327193507181365247376502822412775719 (-14649215924014651329/3906250000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2237474748220126527316308710636702141087381383918615714206456240180848998383017059041890939961348081542437803020714709858605491593971884009067836525058386125447449775380631990519177265446008514960917504032353959071306160601626285356953598068998440 (-469997107940745574599/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747536787674032769762231658682583590715509764991510574427872315176820061804249342923886311219934354630377394257881759899153763031117315386973906893221991768096348468491905357295636299191963465940269670869287458024395807806952129272294069083648130 (-1880826416911164547677/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3118799656030447848776574760984482856481945189369284384727263314122910217202956996015523012900107413933207648532803283944630239113275520096925314342953929519129431345168626737012486607364116590352768690646640463733396644866681746802001955683361064 (-469165507419009454371/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2540498991505026682043600239072934407652488754696634708975356437246783990820334752041173330247952084854303327412659290433217250504149055357041906472223893776800115555813427887785255875603914049082145272808358281506014175227691264409270739486462246 (-1872151290925530650439/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383468617400519073188467483995488897798472170904384455512140927727672901639601727368598157050781368222189185226655383239737765579282322208881487360310471764955524855494927779874206265483316232950493312381112295232611907399192034625115690320458020 (-116702578948598354079/31250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1174418342474871061519809676904611602834098167673574012601294839071588022852742724022248033985737638032295343672955295876038946411416499269587742738981090517040944872089565756156417310186196162248299686858270084072132117561310323693485414270722178 (-94097307991687521351/25000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3244736985996092487450784432994307092647149466570439172532415198289243504200915908718996030412875827536328687362430149503416820066546568593294487469084787752832297768190651016651430647957558858112778404399953680710539801008660596058884009987145859 (-23357384820282716013/6250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202096883029953582943129301276082101476002459059629838645995719403179622853585184046684844674227301762326713605022619589855583819565966139773501608481495015662554690915114775883666880145271072692962839261187074397500274708121277851268902292881539 (-230504384118517833/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2988403742586099684752257831444403196831568294846067917269363996556634335725378387393778764617969981051344684754049787288504683013179499927491775814160750377972808712452164548124166988997085692186538496992312189743679725160920192938891045897142557 (-185297189636619969/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2907216030512002038658349217211956621283152991514778146960354601557287871600628765726420739419803268303178460091918478206167123961683219126238296503329387685475583481294831280190031836519533118724960808596624250596807421406227016073653389394608415 (-187233643379646509247/50000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2468963126134797277109769573637002932074091684940495588925955276810588192415086429426171508253014115927454492176121514487930205262040689545853517538497759467692726414756077542129631547837561041226740139944766784562114423284995492945149605969821970 (-1862978741580205779/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2589531271900748061160771936791728451767454532840740090150294547606924184792759854850561099144912735009666568881962434874732297805838332502642051730241640087385447626490250217799523009350685063114638888248393617759849401077805130857740131932819587 (-1865328619375426047/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2904098890046218587253221693130531161136000752021404418403364426833973573290033728252593186824099546370021288477358061322348996229522701809698768863083712167298588066147936572440893917692240419171318066067350642346620083245820626305286197343060246 (-9330495174872049/2500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2707829245268547998345059272087933538504353626556778781510188929674454131320659132641592164049768093317242983960187731806150930256085750585264347925041055026590706049328453201988019235712168627633960100131901277123444249557145075157722247703986455 (-1866901634575174671/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1213042164904043266382234020450723925244407645637536181659862893475189306992950095024935418904096680816458186912789831825913589733835817132512217829675966646804151331044032765037300085109834920826817787153856887728056646473775398743716102016672041 (-935635154974369953387/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2379448027770493821244949008978666050550774713942618551324519886335054636174465403985603575410983096777713796400096352841345410977551614214012222131724439059550580378461416434854107745107871846774443939814031890729283514906076220118812630571712788 (-1880239924981815329679/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2227833919368231088006818890174250988777349419741490267114686277865978225002509174237774670371525675735712507365668110177690609694498109171228401559016020472283921523502616037152950064318069407990232674559134071400363256010054554593242036934967574 (-932325013430669757/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1738127021150395918756200763628164308172245252151941365004693731621863578389943756656316312080710149653766002401554679834240774356856567829939991084413861960541526966756902554537837430067995269616883507942526164182469189842856301381783976580743447 (-467571265744508435331/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188980165978231669139324556091362612812470438158409012392379355102648014016782132775043764233150762122772514746578437792532547120569703758231689974345387930704592737093890791440841526352804389352801544760917257454627942847816214074283902668812585 (-928047221380197963009/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1843073545869060040670191679802852692597718137573875031134189014519821926435743977895315205850416034369144058731927715002471472142277859647045927502442363473661810835665125468501472672448267569402508689921688718620544797664754072059530045846094100 (-914707182767678109/250000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438668773750341447265542913473294863665955744346229181279425822764693947973800557387640926418037048597452024672076814651160340800664843067068441263893146378869153085732041931471871310246641061348103931496602892391658142463503740025289479917830422 (-58005178332719949/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2504123436004716002536389651352578077142540835706367275722196873282930206572998416841875688973806006205513583152491323883241252327739997870292289824148582158466726078866707991536547144258622014337172370107757099544252218347205091400096464173166871 (-47052776040024623409/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858067852621027698020479303459401358539831613264587329759236695451487021760471610154479839150291224152417580934413562261211402267848658199122796632682731141566506433679283342199906153049881050443795941788011238984238814565154710797718139418083604 (-457427582808682293/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2573707656900621902736072912751695613707934586321481793796759110388350748324253068797878677449015162084532472818251505269028394652749116710947397080556161336118042315214802576675614802328942418533922371307543239355334769321663853816866224846352662 (-467922248529931194933/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2148445815830001569159353570295944662024070892140638962859097748501674128479518649285024174356518218422590352191874589835847714518333340494516362402939684838579028033072530488426286909360918640498612789052223832121477957675440544835216752844226689 (-233966746038874469433/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 550664324065920853803002119729849270539821624883363675693654021161425123892716786129014473671916401411891177566606709126296717446213623999245919328967870442030609261570112104059355115544351601900394534691191087085396247241932447599450547812598057 (-116288396666868675891/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1561758586386282574359399669758778177905595809372523399076195268234146602179132927435368962498302333896396023897751117589610996448439879534455590509031787867428727263405434583864579150590930810947978428701026882351944200255429043870890989925073172 (-462470837441146261389/125000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤610) (j : Fin n) :
    Fin 610 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough610 : ∀ j : Fin 34,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h610 : j.val<610
  · let offset : Fin 34 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough610 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 610 42 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265508215611552477933832902115781923171641651256824137198621975672448515681755263126544403680121983120358704878627797678990145820009895606465016301871890651494855964772505035552918043104270134670886250765497810324599780156316954392473980239835265 (-1880552576412490593/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269225946221059674582656152713808342414419371508593832607820125147778927526297927685661516600421748332588106543750719749128171697290946009607683435833701998719775651722729423227794103081628620804622060107066523349710710795586394131720524061901058 (-941346787171503123/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256536271957455882273379413947726076247886866736658958119427311413327048865084326442312991762122500955630137621515413329240486366630896142967392688923962241597060362083590115847080692742471759860210190979418964755358213606038083566070683441987841 (-1875385830382604667/500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 610 42 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265508215611552477933832902115781923171641651256824137198621975672448515681755263126544403680121983120358704878627797678990145820009895606465016301871890652192910633482253363813122106653991057561843842707554883583192631387397806265963647660421249 (-1880552587084595373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269225946221059674582656152713808342414419371508593832607820125147778927526297927685661516600421748332588106543750719749128171697290946009607683435833701998719775651722729586096871124565918805433444565790385121724530304001525806467334701456457986 (-1882693577968683573/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256536271957455882273379413947726076247886866736658958119427311413327048865084326442312991762122500955630137621515413329240486366630896142967392688923962242328408968350681026205797788288537109063000244301525042881401894674501840524957313916633345 (-937692918075246879/250000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 610 42 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264441724006262139123297557477527505200466463054432523386784358678858086531701264840682030472564361392831610407721645393290244059073569145879643383753077598551614008673097230186932692854695767826422323594919690222086340618897230086390552046960768 (-939969231951110967/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247654919530693379858756725864148771449635902065544950626901122832131373594645803113919308719949464438536123492565204407311059187376905170567110896981030489464493296996801379377669960568803864760704961107476570605096771844459645829782317715501184 (-116891947518698151/31250000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264441724006262139123297557477527505200466463054432523386784358678858086531701264840682030472564361392831610407721645393290244059073569145879643383753077599310670931700499810005539188128106056344223934115920150093766076783469932504526997221638272 (-939969231445608171/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248570573356370627635866668105362719813844194171721126869014466387854883925826601754382033542648663589924635533515261474529369142916598313601680946965455651269349158851917611202899343658936491265782240432540920647229185252700611053377264713367811 (-116924904977093817/31250000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 610 42 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3232670927363551255683421252322029974286607928513112668414936903571498989771377757169443422685380383804903740656807927900408666524778929294543098576264886911417780363549778917875711819739115351959655685222901314398556425390559904178920363000467716 (-930821063419893693/250000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 610 42 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265935255051501916691128725351859565324880159043627465994128696000919851557708741734496543985070089668746777501691950610079730815237285790708527221294659266043399423963502955864800560290557524945016987254758331101454820726662733609916576937959554 (-1880798539116216717/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260425990454854954992357801967677447590429463063637978836524679602326658479063504882714433066761673785627630662457344613057135833556133645017980444633696610127980648111955988293416582389462292307425996160306846311081023276869118399842580939522178 (-469406463639293871/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3214651217438115410345277827728846234360643772673075329610019740432213597045339725045353460114287886417731891780315951264662462742168605250911103740503523742496726084134158542131128415210569302321784430472595297535146841439064124369213578220044550 (-1851264879693941571/500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3269051249452304128897410935373565553190704693658232925259305232763736264181405581834990893189079924275706796131873383179529841653744044691433696986309449184801416479793045920040664919430716111735193139313947299861564417098687504344774569879306503 (-470648243151412083/125000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3205207095011990009795793663864950975499179622604353967761607010289236933450978156951655841980787909178233243018757587275056937441540823495409449219844218517811723482282670479062308494319890824800400424415907682000571479642300999437422885076320386 (-23072827290297159/6250000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3264742722345271814918805238904210087867065679697390112145833654766844529294559379976746133946828177061188447001640574196302435883619870586393906887425236140783781339804093829143064427786419667333408231052990432944101388139466568512704469366898953 (-1880111785171777629/500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241737265096963244160206684722003915893953524147631089744723289676200537133280516620523672559396959271705927444833712493176964022793919539054584893467733273512852487568720026066607874193418702331362898948797546972389896527478166525815673208078603 (-233357911649909241/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262549336300824974524308828575943048517674158183088531251222209474135071989410669479439184796506221987507327210513406036787135043913613301666777725547254760483187397410111212189346007515864790815330865535182298672023300737274363346658959990620429 (-1878848637611419989/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243461363578765188444442472013174091954316005695900020632046526602279237072028844401944826382110771402421469241095731628141069753070718322262785587100824013772689258490540958203986305231004813771770852578666570323993334399954021347771792603644167 (-1867856176402374189/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219121339707419574970118817476195737940052448109152274044579705745296846425046782685013393953732761750430832960944015951140125067383756997782270212195384673328971129603632080263436284425549239959340870174843884205211511427843363261799285339750530 (-1853839162677010131/500000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 610 42 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3213417686861895084638211523818512788110727578129814101501968485020126211139502834834751459072539337695045333274269072563914007653264617139047896705221367069916463062079004628422816973257696699435742999440163920104488421290642280234996798910881921 (-1850554509769878771/500000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3244320990455047622995873288916429439887256378766285895695925957203705866169207973298686181098200203116372915506051740647075465981523091492931715563667135500783256670478721337133175278044934583394987935038253032312348592474528189505744262653706509 (-23354390186861721/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2749338911412862926929337901606481723341994359731019039385769349504728805212378974786112089455458804820308727876987565761987065625978833928951807102981613737676167452623074328138366044861205879696059108090949509313035602509396685398821853335306509 (-188067174510454742019/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3191078327789727447467907843129374854074660880206733022527188227545654465470463109884836873296687471383887236326150492171713087371910422094135341109524799985859768912192225055201943996407975208548919050463307151815755694303413832528897340101001485 (-46602863598016497/12500000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 2552334560841800632112157399503394796240881402916778687299166906194929867318795411142537311356860310571577032005490433533961822729763784063872546724810387204900096399943364462278000686802683729263978641828254187851663155219422969763406522813644930 (-1881626751891264829281/500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 610 42 4 :=
  .split 1 false packedTree14 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3179794588741137906373784488432250804065196308174192561373282610077724702310246804296311803408621936932924916258599991503621080878110967813697084817446122596632695048311462599244786176963821201752156783240435279481436944303471605147878010212221193 (-1831191582260561079/500000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3210823308308877459610865325801992775519428955901058261708656423225809462080554782908464655141374779344987862403430613587645015942483956017448404144883852558096520712743642311867001369928142396560958994522503438705964427264377212538656347404534023 (-924530234524665723/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3156148064417743628797255752436227278700853290632216585114978291615557780794699892399892880164569120580579657600566786969575753415987650442388062825733237275238666281567117439928819888862826067392786059667607910533494877123896381012672011015999617 (-36351477410206728957/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134617827221916077803015414236511558681302770498540706005534443920299993104579406564462069337145178397802343264699268533361178208730365246759422233469909008843688857131066402030450348496763176456396874828986812419181109543650437047860892678844545 (-188268648372621604917/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2550523231186812404115197921723766283411934104463542387400450716536795743953177933128780483229173003648806871767089897220686068988290732119334616577859636253475923859464173049717883292669360401288010960235610689394538733718232492567968056705851522 (-14621404706068930611/3906250000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 610 42 4 :=
  .split 1 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 3264592744114394359016652207522753538195782010146018602551876194171974195959528558112264963138861693214709432768354166620492360248389688295897376834371982194736466474054200396769992776045993383113172610148280629385184956250916786897298904229773577 (-470006348836566189/125000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 610 42 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269365844289493109163300126184966390949625856337317870719767919226899799057525535658879128197317828099820835699883145418054466622138968264798911148339403561980435136274980627970196955826262576532351497658976535110383520920937734465634593742422282 (-1882774124701137297/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3244178513740407803583965809395015816374364592153807298957704249384050873565620021913744086942726550804989483566489577150065954672128944338076041779663501136991234259778171118795037627814118683337148616838679227411689174642634747313038991632363786 (-93413458142593617099/25000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 610 42 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3230790391011890635651236531912936372785370041404948890383921453175583162541718849826670297631312491242997852911168765020947627222852228438041876036013959431758265348851122537446100771414676353030784460670001468670029272957754786204728563825803540 (-930279568885878051/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230721653159983536418329762062379739733251129753494280104630244581856020933103932609374769428739068188408073836041402773388284286779501194773418157832884572501950612029630313414382979813289495572059699195848039450274436197634843352666658670133526 (-18605195824820071137/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358078578282065479761883725501313256681777565177317398454353039606614405799357433516753064111989610460699752962067832240782555450873302519301144770973823354245822874514597808104428048189965438335211338300160891861213574405705429139974118049906967 (-940314497904319620927/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2616650164740064350879778363540209832403369471424541820460678061486985436832813079759940599041781423653559594395875930993019231446627952520195035326586172937384269797758515784986245759882731867705175588001535334843168105114243015778245588048572692 (-936209428004430172053/250000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3219136681350001888817172461529628177170370021508263945329634244120033684982561281223567240880591223460737774947465594769724072936424298997459874552938189653542627865486535945783933362539521070205794747401862780817627534845818059973212876609728786 (-463462005797028117837/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087501038159765174281941536122093697286159771012587978531227758722998618435273930984627434593639634901686901331580258049894512411905505087256708411478354589775916485749923682957052790850610475489230774263212646736954160169428568125067228488622356 (-117016129376729548569/31250000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269831537375608406223964130774498447487480379545066681976057125022173156768194944009457199272701544371081741710045546052843908335677998893624732761517089988769286946558645789792236028900774460105875574848920954591509240495061444957414439215784207 (-94152115358867261247/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249816372037269812907740989229607001851185228939607906574234189024641459873523359744314438309450678524967111405583024699220389549258821597149396663079828957728065149527601382847315791325607212703885443950361658827169630229855817479831485411131664 (-37430317710585399/10000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235808488623535210801402678895642989987028070970406893637478428113328561360124703537217566778106602063945973559067030500311145762620264863041673870881258843814037841522823242438194895894320697493115186318785838288679972333506950946380269445849361 (-931724504712581587959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1957621542526306691126528865621806775515049740172600880170313054332796802998548838753980536701285782236229579306163304729175822767676810869979964909615228087617181441952573349269500944388367024912226209871129676014864387057718221485121163195371802 (-117689302486504305039/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3129294147011339894225569226253194867716149825316062423396924902404314470832358855602910183251928106441787730477998712286918755323194518220061527317432581951454703603283777807893470639895713459219605981610083696194734745010637946507844656453681281 (-463740950302702305819/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2954624935909561652544601371400148133809777393119631985149636760075867029245006173509542907716153297526206703805798538285075222670721032229400932722016009260386028181168630004650567143995404526929542300057309659081409690710351090053330327039803665 (-1875762808846668999849/500000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 610 42 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3094283997700818189106898538246134322467457811581268192301245275190815570582295975691206311604880675172288900140961481893811562789922343589763155821971346915988011982648594132233597473177346932750373107450373797902776099068875276948064591216570499 (-11767392481055468673/3125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2287024294626091631879327359235676810031149769583439175310965530821827488995323250731471805610796948845534023169245242711309442545079252970560187293632252910952561488357330859912497779667262548591176436149409086799616952041800138791031024192761987 (-932150115828903477/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1422513827085531557661005050726508143242211669551763746680642383932604729933739882971428201089912220604505037615298854160148900617820975636843542617816690645333922012203127645918479294266551092907472500841148566702841801631531857814346627107934497 (-14932656985678474641/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2873829542715886315903863252587626521538659939122384193284897595944585932639579537112356836260206904920320676604177946012195842206629414567488813520935997110274831124268634952516564393971779456441048083075996311754784628816877685046676822447247491 (-234362415995078949/62500000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 610 42 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3024042326209988524458858643633268222725752146797604489733058895873499276489227659932015311140639072714178275839997655887964109400143791657810396003324569581531746368683924606891854314743380592753879279290476948744897876968509559288543359854776605 (-233553209258645200959/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1851088733639764008078429767845029356470604980755372890414013969855442223613594010728587103981429365307290356522327523230735711910922946437996801735200878739902799451840075308372337315606202610637494070385711395231339835207663574111412049169838364 (-940041942223030312149/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2185360308387463252607602428703348642746533538685255495187889502351243888253183103405300281194803862911400448407191082834012871636020003047384116265667233580864730602017282296051390270504570217521188957464184954858572786685527997451104365628698911 (-46784015191168189533/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313451001613407313963702768674544367238455167605377333185636502850830462250609782873288927313597900508127512435815341393535905492975766545787869521179585216997732423310342048682699732688586426561681122828129593837221324189659987876767511329607966 (-1871843063948404184103/500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2871861306346274331848318940879547773225230485616894069167869461599747625385798267328114782027594006039612498719004240659395817443898998913099055813343838031376041143889383364429348574966718327351891350894526517978671480443435612531018380527034499 (-1876927138345544709/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2433912890596884168754102945448373641477343468789241854450836957374055234742599589889350342219120237125247472041925594273415672246876669584379565849279532555981099235888283458045431535314106264437531926490785658086232633993822262169341480333951107 (-466689739120308498843/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1629036611977942049916325325860382706438437944189351856320071789975597886460282165971702907658831902240161653066542515189725700791022271645992463484184274099297771178291323221792336372980212085893772115252365354176559581720327388320890069132411167 (-1860925107351101132553/500000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3222115121906194638327105604707256284131884707855387196985596273072354919867898831272206472255367840988498085181543372988858753313815168881670667511059633538727981059841833808859183389176815699736591736620208009607725266207528325664841378992763011 (-231945407000360669397/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066321783364261802703858090458711099626476161971151011981172601493002989700000074002842606945578352457241491009639739277796813908024856575069323243282359532921137666290639037745620252130490970869811950477106165180277121298730601375779210697068833 (-468482440300006930239/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2757619856024421203698846538606523683552963912860716133252390037630744302401397504004486605342413564743667258030495559624923162588415707786807735289843332201560062798879192653851405565341310683778052860580663359445119092771496998045824955315896451 (-1850728477434053559/500000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3239714460406114324112428918622766960064286325088481913514631395490238915164852359358553398208997544887834736702166535757347272996603578647613045789929723760778309392187880726933706591237969894288297388642102123977804285412712656982104617935778072 (-186569838493913156973/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3132252505383439837929372913326904189182744109448002357503592886816233670511938871313363359054056611175149538437342517746711147678191446702774168094373277736002492731871234468862639433195374804961994131951507211834660749934041431581661329641333021 (-465090925902990096027/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2822640993152932908357663400532974837611436861418417998233000794243817189448007182766864734104302728382157660085875031757685412702640268306919901355307200850680605667826894336677152161953247064010764560186141487054124188344234174384804759561199903 (-18704334802815757857/5000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3257375061288635444233844484350247460706123703071764296507045391630011752380319733459694950615207291500652640234195982546801658810494731512605793095529016814575486554239629340894484457171544597047173718096941462817736916702036780434394508890480771 (-937934446273386615873/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3150365124713103192311614927258203867762340542576370742705871976332700626660708284855886959516060368278587633911838105051512123168862564741816124549363103201704049985014175282437858774990408976757679555647815100422699376449526247207611363506708769 (-926455867324008718989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743266263039881029621877514654238416431941996606085853358310750885382450352414373923719289632808628708914563916118058462525760904106823199398219810371355221423836128973289213754165126891630470437743795881740091219543532369378174120679035307426081 (-116372812140684335409/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2662746513171602413882916994333195801895952064181949532870356079281357982592696634483791499220086620492345544559862009358779767420090642158758222813545672679996330538957456704927032904093118554653154765051004589959197616587845970500093355200237699 (-1858665745472196489/500000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269812939866604113282175673750951546823145223522649932400052452457899796021405024894721760603158828248101125928625903931281600040401140104022666401953273388138550894973098208952220509110053406948080862612391078612072323883524238327036246022795544 (-941515804866076107831/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3007806622708524520919868522836804238896093758942383714601042975373495005897937502905314118438124820438425303060819604511227668566510286514778265820958304095879525220006948232225358979305989172980066470082947966249240825789861801068528889002590492 (-234733583718522642759/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751764282777546989866982973791793472174914218432198581738463217603595751569862564473572289090918238616325211883391497614181238138901813449096417958498334340668404461043435448912884265568009909920242932490876115324365582437811932084497833484140830 (-937222628378214365019/250000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree40 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3219260794978019625194209360684093644571345301160107262162773436454350730892324407778215393382416297799306060297432573857705469944434886199854476115185909904652619294282320307178806844093548175669531755113869200932840243396741211315587513112834326 (-231739929707203131/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3200403858537286806074142374437313925142017813388115582532062328100912783843981725531839697321920044437244436747055003721334263003633611053333777281629726461302236027917962474083599042780285163059987177664162895447233361723924111587898673909010710 (-936692556318551013321/250000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231820312725525741868051371315638993869750300813907129500401770209033083419873484166366226923674727476212741964338857716932239499816232545730466255946381809147204136374195120543387734798246693457316415111537049217417312352447050420802067777323299 (-9305761558467827259/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1738475971890072680529823716110281790516876979065037470428227999803350768666583768214681196577013172448299373953345587781393812721307510510806203297912562384904885224736350357399832377510323715402740674417313374251339570587408415321826461082333476 (-1869894460873014775221/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2022514450611642339457664481363349357928650806051513299950124709438974248317700236487369561473638235618049431537811018235893458136747680205620315799528473023627267134822679956784569821718919664002595085112887664396852439546317157219832919913955621 (-74941291990059852543/20000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3173406396492056259485022784213979686431240891767657725378262478367190881558967932779848617333475005114631679764304380591549915256650094119963772115945959608780204491167595510127836554730483557168046906776542625233395634588669516455296277437800577 (-94066298433315126507/25000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1537120325150654176744787718205902996770517155336881657557890627365667336388304856358644493138905085558502592296590653288985229174430757312528444868597689143078642617729520500648870114664035953762536362242944434966148457708047590877881677084496164 (-187874281420860007257/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1418516456620745779934896105462554102177353891359058694086367268838060525144381735774172714682695104730744880010001953347220356352274424802748641609923392245055775357062870986344867623046989751347271728744660409586898685380479010452520840021090597 (-186950232003126834003/50000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 610 42 4 :=
  .split 0 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 610 42 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2543667236050174350209942143789170144716560609044653790166824230154297717328715658623066962696536336626604984006705027083153498212618010195038996748037163779671182862716554368140163568715248855782581219306609980035383489175274311328067909015867686 (-940512835470331991031/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1946898177159392529417080136191673176686612802861757988694692373994382194807622694547793973816922055498098270896402016601343129057436272667704699186294377642461046556044356405698430729352886317954133776547007754768772058044053409673358098326794532 (-375251280657012850011/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315049568583515364884907633110530317080805574424892155193956940895136269007119372815123043411530126776779603806247036122124107034099631909040485893956378689941622087370454777045949506571434467426530461870434579094200631087795016057009637719322915 (-117465427930896380139/31250000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 610 42 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2161495745201500154057370796993785526550845018189634922536590935731796515217225510339444266829583129833041422885106353847350969362943335481059443670327649733417640606975969913929566041838564448540191815848415390063048920538277700693748454976471334 (-469987615237532913939/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458670432080675767386840618990482599830929042636896626356897711207845886159839228413827134193453104749720209418151527330072744297893217262678886988153621935684475646121039879694475867585636889577885142186441150495638152907326114339058996645871910 (-46920885755333856081/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1014545116789545500749969110170531582284805974373320031278700769731883314066016114478088768795675768594425271928342954677855741554076113088643347768209753617858873294098202411945727602304074993219817516110769894877864911413296738931626530436743460 (-941127402461688571041/250000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 610 42 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 853036378236036371777136808112761806581920154196230404816485870166768622840350995040743822409922302221420752968605468611994728726936508743102821946454485404542938222260772426119784343961642745614638189741700540280913141010012186558805073939607682 (-1876902777099118298757/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1163932967919962047985431191662932209923329243291767542172387686734006283680271597344349920656461050062383331870355365763780188234766130004472531474721022075291002131764046273563656851002665500710813659538998708785022618451958291783532904349278503 (-75065894179944546699/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 707884148851724878400248533559110579768583895757990569571522834838182250874364757000415529698922981942628796570408501252935254341713956272187334007443047713371042009546775660829300868730713020446652394826038523083700818597420122461170297556971815 (-932683679337411924171/250000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221426779650656381676711030040601521725905408506615462442184975746286153443514339371688964347771668642666054507481694285654260994022435449156288362469111680165659786603654323705417681231558515071785887561471657773408888810783287220955182443548968 (-463791703323879603/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242539953381253068745654664985635763255456642821150482135899939283732059120894170393677248771654161764723953467114232458681999076451301094393099742345883827464499334073695974681378098574697602859713816783430347255449993513889727548426238615953538 (-93366279484210373199/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2837150748840467509624062368907193471496447672376914925012844069041437988914743454507186169079736528906863642687955097938355954365453811597548782570154083150775356927844600969931218991443208524215522419205533611407381288772716283527130776582348930 (-23119047280684334097/6250000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226075870385462798015228666891983237967076084570516246179630016126298895886457837760347213696241674744019228829063231223892703670949212449912415225196840490808411118515992873099038898648888964067539526839464286965402793423659393515409854011343144 (-29028814825927652391/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959961196787993685928778283556225130043541840372765854806566082319677089630022882348362088470565111259792513635663664409839193790076259196233145598654729344913527684441635437050474386962354300899211201355217179829930147179593142749780323589796136 (-117355908990473006331/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2873952327950403779563787062226056116617880394213071162499720438865787857675273318253590043691987013009572560312187036995537817974770351066350169812953966492780037186719676786338418723243429539982909738700405258327193507181365247376502822412775719 (-14649215924014651329/3906250000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2237474748220126527316308710636702141087381383918615714206456240180848998383017059041890939961348081542437803020714709858605491593971884009067836525058386125447449775380631990519177265446008514960917504032353959071306160601626285356953598068998440 (-469997107940745574599/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747536787674032769762231658682583590715509764991510574427872315176820061804249342923886311219934354630377394257881759899153763031117315386973906893221991768096348468491905357295636299191963465940269670869287458024395807806952129272294069083648130 (-1880826416911164547677/500000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 610 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3118799656030447848776574760984482856481945189369284384727263314122910217202956996015523012900107413933207648532803283944630239113275520096925314342953929519129431345168626737012486607364116590352768690646640463733396644866681746802001955683361064 (-469165507419009454371/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2540498991505026682043600239072934407652488754696634708975356437246783990820334752041173330247952084854303327412659290433217250504149055357041906472223893776800115555813427887785255875603914049082145272808358281506014175227691264409270739486462246 (-1872151290925530650439/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383468617400519073188467483995488897798472170904384455512140927727672901639601727368598157050781368222189185226655383239737765579282322208881487360310471764955524855494927779874206265483316232950493312381112295232611907399192034625115690320458020 (-116702578948598354079/31250000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 1174418342474871061519809676904611602834098167673574012601294839071588022852742724022248033985737638032295343672955295876038946411416499269587742738981090517040944872089565756156417310186196162248299686858270084072132117561310323693485414270722178 (-94097307991687521351/25000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree62 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree59 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree48 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 610 42 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3244736985996092487450784432994307092647149466570439172532415198289243504200915908718996030412875827536328687362430149503416820066546568593294487469084787752832297768190651016651430647957558858112778404399953680710539801008660596058884009987145859 (-23357384820282716013/6250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202096883029953582943129301276082101476002459059629838645995719403179622853585184046684844674227301762326713605022619589855583819565966139773501608481495015662554690915114775883666880145271072692962839261187074397500274708121277851268902292881539 (-230504384118517833/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2988403742586099684752257831444403196831568294846067917269363996556634335725378387393778764617969981051344684754049787288504683013179499927491775814160750377972808712452164548124166988997085692186538496992312189743679725160920192938891045897142557 (-185297189636619969/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2907216030512002038658349217211956621283152991514778146960354601557287871600628765726420739419803268303178460091918478206167123961683219126238296503329387685475583481294831280190031836519533118724960808596624250596807421406227016073653389394608415 (-187233643379646509247/50000000000000000000:ℚ) true))))

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 2468963126134797277109769573637002932074091684940495588925955276810588192415086429426171508253014115927454492176121514487930205262040689545853517538497759467692726414756077542129631547837561041226740139944766784562114423284995492945149605969821970 (-1862978741580205779/500000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 610 42 4 :=
  .leaf (decodeClippedLeaf 16 2589531271900748061160771936791728451767454532840740090150294547606924184792759854850561099144912735009666568881962434874732297805838332502642051730241640087385447626490250217799523009350685063114638888248393617759849401077805130857740131932819587 (-1865328619375426047/500000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2904098890046218587253221693130531161136000752021404418403364426833973573290033728252593186824099546370021288477358061322348996229522701809698768863083712167298588066147936572440893917692240419171318066067350642346620083245820626305286197343060246 (-9330495174872049/2500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2707829245268547998345059272087933538504353626556778781510188929674454131320659132641592164049768093317242983960187731806150930256085750585264347925041055026590706049328453201988019235712168627633960100131901277123444249557145075157722247703986455 (-1866901634575174671/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1213042164904043266382234020450723925244407645637536181659862893475189306992950095024935418904096680816458186912789831825913589733835817132512217829675966646804151331044032765037300085109834920826817787153856887728056646473775398743716102016672041 (-935635154974369953387/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2379448027770493821244949008978666050550774713942618551324519886335054636174465403985603575410983096777713796400096352841345410977551614214012222131724439059550580378461416434854107745107871846774443939814031890729283514906076220118812630571712788 (-1880239924981815329679/500000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2227833919368231088006818890174250988777349419741490267114686277865978225002509174237774670371525675735712507365668110177690609694498109171228401559016020472283921523502616037152950064318069407990232674559134071400363256010054554593242036934967574 (-932325013430669757/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1738127021150395918756200763628164308172245252151941365004693731621863578389943756656316312080710149653766002401554679834240774356856567829939991084413861960541526966756902554537837430067995269616883507942526164182469189842856301381783976580743447 (-467571265744508435331/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188980165978231669139324556091362612812470438158409012392379355102648014016782132775043764233150762122772514746578437792532547120569703758231689974345387930704592737093890791440841526352804389352801544760917257454627942847816214074283902668812585 (-928047221380197963009/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1843073545869060040670191679802852692597718137573875031134189014519821926435743977895315205850416034369144058731927715002471472142277859647045927502442363473661810835665125468501472672448267569402508689921688718620544797664754072059530045846094100 (-914707182767678109/250000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438668773750341447265542913473294863665955744346229181279425822764693947973800557387640926418037048597452024672076814651160340800664843067068441263893146378869153085732041931471871310246641061348103931496602892391658142463503740025289479917830422 (-58005178332719949/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2504123436004716002536389651352578077142540835706367275722196873282930206572998416841875688973806006205513583152491323883241252327739997870292289824148582158466726078866707991536547144258622014337172370107757099544252218347205091400096464173166871 (-47052776040024623409/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858067852621027698020479303459401358539831613264587329759236695451487021760471610154479839150291224152417580934413562261211402267848658199122796632682731141566506433679283342199906153049881050443795941788011238984238814565154710797718139418083604 (-457427582808682293/125000000000000000:ℚ) true))

private theorem packedTree79OK : packedTree79.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 610 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2573707656900621902736072912751695613707934586321481793796759110388350748324253068797878677449015162084532472818251505269028394652749116710947397080556161336118042315214802576675614802328942418533922371307543239355334769321663853816866224846352662 (-467922248529931194933/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2148445815830001569159353570295944662024070892140638962859097748501674128479518649285024174356518218422590352191874589835847714518333340494516362402939684838579028033072530488426286909360918640498612789052223832121477957675440544835216752844226689 (-233966746038874469433/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 550664324065920853803002119729849270539821624883363675693654021161425123892716786129014473671916401411891177566606709126296717446213623999245919328967870442030609261570112104059355115544351601900394534691191087085396247241932447599450547812598057 (-116288396666868675891/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1561758586386282574359399669758778177905595809372523399076195268234146602179132927435368962498302333896396023897751117589610996448439879534455590509031787867428727263405434583864579150590930810947978428701026882351944200255429043870890989925073172 (-462470837441146261389/125000000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 610 42 4 :=
  .split 2 false packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 610 42 4 :=
  .split 2 true packedTree78 packedTree81

private theorem packedTree82OK : packedTree82.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 610 42 4 :=
  .split 0 true packedTree75 packedTree82

private theorem packedTree83OK : packedTree83.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 610 42 4 :=
  .split 1 true packedTree70 packedTree83

private theorem packedTree84OK : packedTree84.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 610 42 4 :=
  .split 1 false packedTree31 packedTree84

private theorem packedTree85OK : packedTree85.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 610 42 4 :=
  .split 0 false packedTree26 packedTree85

private theorem packedTree86OK : packedTree86.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree85OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree86 from rfl]
  exact packedTree86OK

private theorem numeric310Signed323TailsG1S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG1S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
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
  apply numeric310Signed323TailsG1S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 1≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG1S0Grouped4Support16

#print axioms solution
