-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G2S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:23:04.577133+00:00
-- url     : https://prove2.me/submissions/166de471-4a06-4258-a6ae-c9e9f1846b56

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

private def supportWords : Array ℕ := #[432112036422095712150340046664515099190406049194841507760976201636127463660199110843873498247311595278246135505611119030627728811066652510896750992448034430619989653173038660871270959421616736114633827755164751806594732028821281620861163431119256371755805659991292560324494256206690172991664673597367636238982137738685951522398200153021845225417892239519033392963372131686485077639592618821960966199663379960499513,
  1002185293276927451801899102460371517596975499807082137712722376040016697746973984851643845702523190908012940620548610944079507267680846555784968744247851043259260914040012705199033250458931369403050922855530884985820792363694462925717855012424528616124661177853860874904215185894528566263981520184848139162140172646639207369884600293153450391195224643244984279199619336836101881611154021398287820953969616399391551,
  471639033103230453496862544565471143234758753321683536634953684273423195295816632396100487343114856173723170703199579381106370387768235085559255650820296683443252988389829719558242753243787350610714452138389060733401684944004918580343453216423021073315738770236470274694573320693450904535632364645604683994130278080241226953715854916410116964849793067635314529788783350307984301462659304317757983816949654806881790,
  794024172493017191256965469716837531936448766406709869222378752589814838571199100438084007827199867480915470051579354364321272637257366222811594931012609013191348081149591702296309720579804167924626244835167401802235087908270175316707114047716125094014023005586595295974345264251914003470495107619644666640444918942746606488437039145254712399698897692792515445006554391747546822111296453317375523331048855751249671,
  1137181538220003929893361276470864651432253079170249434909381840332198089130175833051878722638549691107925882325289984881283728659923392732032942801914520783053543038779636619268971190420922615428092474977231760747609815525712327630776277660880967701634673038776046825653762530559825696913160089397836886705763546751917362346742469885426118125465559887020370224086484060401350443240975124349618508081455623281913059,
  1004158662490003087456590854537168526159128142634220481222246530024804619663478628422830474681752843855141426294614962374027737575531089523086009357620753532315346884037235198294379286311247002172856807157286717896184937907824492574544145268226784095364064366742125652030531230157410768757028347346543110980180213910319203651926468108542110888641632653119957497128123851635547867673051955081183540574536830227794034,
  551038286403554116247510485810805228831316923315038445691690500012246163134424157962004248302399401111141244416786939134106032670371903099054591010719947046348447611435913104642987207675985934400417683361364566960602992426620442766972800556423817814057524330099578149275909999913201710304009016262096540087958414864954493509965066347351713051527404341251962839982923984231086138675534090861097157139034966590637288,
  708189607649468227049845637053740602089756530028372668124068919159638614165044393123827563580639890225006406428386759649073267286392194396929805086183545180166471492112637638255214227303101209714863145487879204511630644401190595349054174247013453267253530578793073693741338769621582023686721227214381853838553938939846648951395026183430525189690739518910738603006500023695049459859742348003934016676695607794631898,
  696376677152793466161324245025503602369743896833143239811065120077985073956670440594025666382928955996461968464014175884958459135369427713219162924007249309490325266417285760079217954884388281975743621779238226933163843741527034096008427553259643402176307041387751474279918504000115644547514589559534516306269978816326621616185509777690398875731543629132424349363776366440928774709864553784765694044912856696463268,
  1157287695385845591078676353489973470696978976153462367595530962678398213571912438227912172600357000726709762370025584111873498787371228339545875722081441644487298512652353468239247026683025639600869240902845115420039545722681806418029198529261075883275649511579823791982791669105065972961189899410278209202873380451094559540743695871943164169397824526470830825151502134067854003445334067093301345031345470620256314,
  904896213465778567811828220838292103626561007237912245417013310679473277771023537484384077928649936650941366604392813129001813384397210133222692529307559126938442403767468552395718516661969095864163708338416961855458608591084180519216726656765203977089087309626782296240912879784705066097888625752200227696556657333506295112622663219990411793886395311904279826446228724208209038371726850564578955765800096002355553,
  911714143588032595415625858859487733227444246012096968525208582689056147395051525096469048039977474988219105463806558623448395251988836659442349730805011455507501202077224088582900546338667590983356352007108288946394199809699097802690073911695535820137165991457432763778272475345099479895461618499292539825889673244688385832575761344398142083894868303650510995841410698250329383984389044650745512623236824823188094,
  1160125270259920391000559801943899936530222130103628794136514059506324320558922121979332549407033369431128691652151950982132497379002854273800753151571625003364754934002395859109820011545420046196817026381216044173275247833150389615233545770221051427248301806736384979806106080536139278104239641934706624807507380416422293269954276504853116999336136856527464461253335272762804226516417826957418790191908889029614087,
  1134690054371247134341785169261162433211050564042742606217503906999371324007341395363841786789398639113985886002299500881174983644136284435875899571278354403634596209639627182372479679606090485812767077759138776407075604205968498321684489009163966250933680830926271382304767641836705366914018945814889844267599432581072244382411012319219951338217330184629791516746378475610588175260486284867128864887181645135131869,
  1089609806766192530111045592153964462113260722067904916981881196387797940140879485863081955265122212554202893185272382257559049857726617845288203169230324947476292730472473115395620234427103578746417164675099880009468053862646199397668897913398691407008113432666778976523121580653590253271342688621149270303313391455899364134647401369511466097228664824840116874567605100755774076519680471734159076644177250704185408,
  1167396396458452262768338349248844036552180044389645432394724729821527425046390035795919563021766727963681706529175648492804243449960295620248874688969162674479212009219994081940158214697833733582119600019541849445940750366231982224635130801776233657031805218493791458160179927586238475242250544116746646498724961258246680272819641441978288275642345940973032326805227073240360419795519397681205608010296322986827943,
  613565924594376356618954891413414330999387532786947270981172844066375210836035916732921491467034345381923918370454310034186991971963897246002337690311905287747562019117349282470322523209332301588575642331885288877218630477857941353703878571259647145819825985621661990014189932753953292861708892591320811679604033295709603600037030942157748549327190267987264712187317334947036168225852331797835641612222903308653445,
  675637105364100948739489587869868010719194812908856267368066221874860353022109755629216322059112771576979502494843528875254360053136871992188407266831414788426674449839643654170661918505271648749511507154908605003689287336347801781848053674023130768876349091005442118391169936616021123547583942850644203028756237573479436535363292925264177740824303566367632044859818877133470520734754526335506761179151722420824660,
  813873784798055270772525533478216236595057694589926077093037246318375398356981023570332557980292066239725312835664947841248233220493709336936990842271427197670998531205011369325204042118524359665795726097081281994253315229268433129198451518782212785866841799915167742280237894460390662217099845903468833500131499708796702928002067660582409513553251682867373366224119790364756206383596349556031484262499611571441287,
  719374057107549478876551367916128310249888645758720455146437040483393200217123607511155952512342779767369912977314089438173942260964955792749421904321353875144961913766023055825738363105056638808531777183498631391713592188230283352907419222270187716443623415069756822982075581854913960828206756247077808837419541896955482055436174675089794355830629651551871379323394709241257422410860519524423543715525702457800087,
  905721178844397065610281809689705187932216895840904600111092989297571350636309531273936379054697373332486890780068890269938899234302933166577375017177750361049796620965896239950278300191798746462133648131529471091817919710161194317449895341554895715040698262370347451934422511629945698711423609344459161624983059619993625321802888681009977223911644368026399396757574883531011785220482795787315773764721550686300047,
  547258732117181539159992103666058356964398336174816770105077035133713167750021097602528227227297124138349471315918466175740197518976775178979238388844274415408523171561725835796635234134813601571831570558402443761093986575367351980638167226059166359516208478583504707632795332256128459956149700553080347308720583378315171683527232826102632897245022815314712011085047438349292085153071184269198048126851798405594750,
  935948785291360091088544802849965249931915961686826018862396706763289337067177523553975323489387043825895986372553850624204185515014157919424699692939659403269093886870849280565427761053821439229175022189597116785950632324363656999772492791674155113701241275394402569331999668028388515692597270336254809295049480872074356874205379661887694667506964569614947122453145337847560924354798806571970168228885325503955956,
  682245356902017440901064257831431801661845250384742008022314322444538894923879840808775806710357019733514078535234685140789173893046457264025610376832161291980195928507056659679066652262501832166529942204231527181845691352820160863580616668480312358035372516784549761274326910122022550523815455681758342570254946766934522460398185049845723179354172537404489569812097775585462639512396410491866618392545471519912604,
  938765047488400526604684146216168043957201798731249800143414679287109953111553237308764260696083129591754839252352162874048652008659080230804866043229066931688872143090589043714170080485208209938042848087973290580957839926547920791680020557665296636839508768431458729006805037879099100884334964970768133714568300263444020019787465224938223770890794126195558555546185645235898811222907200448141074703157952110512572,
  1007384234300020712889803103582210093558453389945143607847339133658877679059856745661652902469197449229535004483130423131343520494256913690625603472765760193546342588750953884857905098683847084245446715176306854079713033423591610738485958270645224686055393617711879422281584234125741422720961501963054077964924779884733044061998745740726832199364510855871672955469594043809306414034260188863226241059435790687237266,
  428642956892240200393468478959455534034264402074693677182110830982166179539128917550562765658707324321116662734426368248800823243810309959227758448724616907620934594114919446474199659932810467665352767220068092949284936975322648101448679762445941642632632133988273955366402187608950912354393141099753405595971860641488568503793257979978602813092421795054549327801641810724289157594287547546158565139641375982763181,
  1064556657445030206918871099716715430991875765903730971862025990975345939737963473446063762323680106124004156886127831683225880765770949225892273796871112523167093451396000716471282431652796493215213350074833323607400152510453995586689085826786240998222025386237770484211554342618061224696669527507914560377454471374430080392185437162950756714794662710811026957442711978611858563773059410924359661712949865465449373,
  921685262979473971518735679330761646270444146363339227153771371377558776461224608018785990420321048852607000066133436337726498963807823247051608217319212911485419672644565682068741242785278582003180732565925552201768625685605260513154438053287832486138824163217117243245711091996457123084920548522518065526739917634452203725019680363037359569181419149110771472163184854018599224728854380930533655248005873176724789,
  608059728365663322540868495397211916534941637576465699633248534833761125198872491521052790659011102707063722976066944008047313989440068301325973609360325236980521255622739913598200720675345533041536234928461772328568122933635832136519288118765243274193735966381085075093164679802252865033953809581480578288738097223395404140322870926118200233595579182917071824022993691885288993900638411571309849023924702862379947,
  854132264040772111091058455265390702725571193908455420089562412257251185530683728444557796659435113774364397846430470968169187781992589549241336434402623590936674634852425989706941966574067642487125928685546094093109456294966864172245657218047789200746277001297179406834864223704301387966196901921635675268842637031826151200211049821267176305044007132788037654602889353314168286992249139882142378759360049408720930,
  605789523482142949170327364516617381854538653688281714656847670034722518372618665184794797171459983899953973573213316668992592164454115771553978619977240645919609713566419278892819434787152166044688378223159990952796013606859951097202611132374828064146709386584118884588079991891803988839479068111350310762316674109549792385054058215292871612859531690676387262471517182322007468582169881470411236452987065022699677,
  831135836181874047411151201828060638734360875718344499475475947381596544772061141988852024253317489222869909049282737008641341996322536952772097100250614892810067910067292485584135182121365437385089792810133871468887549446517332293136575222405332736477252707349896869882267308171577387947104892308786977745690932395404719303765501050760750185482128207854929040065221839464400579628330259942234692412593976133180639,
  877083005804693882216753091070483071388982232151520558874219347941816421274013644645093227121677959497784188579468577511196098783007673515714329342270558529750878140060316499485837864588932461465857834642409495265466067829709564727177444745346221757589082488562570346302768680208106412246187528855236905107234846890584274931029894425756452855016816316428350522807506333399141256062451625930219896145974615719313104,
  787960933959669745466172732401179726331305303859338777490889570402909353564033599171040182832012118469064343745196432415869216001527102985364130800212455461398667977807646499569750204291747663641290597180650896180455847429392614496940042876646393045028088752452462017671682090844449233747250789559337770728332258398226435707948148462003136025212781694912735239755332822233355015585474807301021871723511061535921224,
  785772840592875242859360007355543814295605571398149040888690176372761682113286306862757878316992251109149194120768602545132528571482852706888323861992228682812312938829575321349699308882887634992790967307155812957717399399828851530871583082541542146001525264235897724819420444194521778761746424372159766013016803370552534198370061411683593833629556518620294805439348225828796727994125291067658195478402242561133761,
  457408373514388586407750623115377834111052143603034210970347246181119291422954354237280162195551023269145158907355909615928508548427345584994609058035639863282696622125125178034491520232306775714135925122184699944488635985516387865785781115585339653723473879492343254450986115742595709102031590635515008462260800703260257283875892764245888078144125565184281732125893304810428568790621551889938253704025906859821145,
  1063025792748200558324522442905342100625231167916041357245832332994026427744148208362418377487180610278975394302999884349760855341993940275752762538412664251761809412256757842165471993922947662565424641723050398510221375302845055084262258228302279161803082026790611344249098348805203284801846473183236789587846528068499857877580110034342479641496782873496685040580603223083126160907137166210302698266778291615499158,
  736702276535467568445462226392242153184531695119734014731775976854626611075960614609923879231089059109240896590849702954766705708454801262173203071899332632784865010485214432824148698146314379335330114140869011618615675721920105454533887009483804158766469474919253354476779216643794834490596850013946720522556743016500407405273768524567603122145711344148949774593462845946597090539538664092881816406392817709872682,
  737770934116742963156148369367301072516654641539869698174460909929144521429230498185195465365289498947678046217550100799744565031663231739201723233643301000358392435331374622700586384524580991813499183810542983256625791161129028797949215953058915375352981032837980200102555663682802724005290366698956382725340906073317854390990162848808257698250553102032850884378114393276548184477692120378716351783443232113997234,
  799868976015469385921865975097751917090159615482559391004372483528791768009730134477291078245252969228093929805810453291393850928793464944631231553976209871435953387855104042142524035723025576667808349182154324935639522667281663945765117598948098422291531278157519160648130246595927276037175980498948924681163739749847157117351449868703470305937666363363934677100281981939643679884373202691650605390395893420375594,
  1064562574136247279634826701238313769137423295029506596672847028495385429630801744869594609508107248161486141315405799265620741081052800338759894990569155865603442009189678204260046652125509257276645107131634807457576688961914669895995415556744471788399882671531884328721713988008243807726209828191667627985693053272636170129951312932186991604465257075019966457314235878340262296973697477196482365858346526379188888,
  4480953746680199547427559840631998959683782620792861967450263870040740911218768303090272479730413014543873843030191165119306537215700818005642837468940128031009176860591139694385137]

private def model : ClippedChartReplay 128 679 39 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313461762344235927839911306200427677498598932311096330584599719967580931772162792171490741112721538933767187175229644390650226966444396285791170611060794797366320151425740033972767241519416582071265358986013977060911250442524693262996379212992768 (-59153217597904326117009/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313461762344235927839911306200427677498598932311096330584599719967580931772162792171490741112721538933767187175229644390650226966444396285791170611060794797255856264532142264795142599860186846082014496458516214102276565003115038286652304599306496 (-3697076103196428575709/968750000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3300637685914718922486644305156904654125158706491827116313885884241553749837807898303705094613334262420019806000234795108308164560334266397384261436157980326356384863008468796372684936505291747281778075221943342369800735036695173760046458378670336 (-11784854984944599412767/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300637685914718922486644305156904654125158706491827116313885884241553749837807898303705094613334262420019806000234795108308164560334266397384261436157980327102372648011530707344751067311423154474697251217729709671318871239700622115167017265287424 (-2946213750672694111053/775000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3297591914040912985322871180574037921710238198642950287682474999042504469985836765079349766623981618094206321819352865413310206580453363822973386968716619649740042043898663843598855836461257638940949096950274176315431622915787336090169762693013632 (-58869902437322481342789/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3297591914040912985322871180574037921710238198642950287682474999042504469985836765079349766623981618094206321819352865413310206580453363822973386968716619650471313747792698567802132661822752356039283275280998561004149860845378764867508264265080960 (-58869902366337773217009/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313190744023243131075945343235529365631893372691769983706164057602068229054229152786160078858986016472878861956524164814721217671622958334477091085453583491143770980408872765215794861889711943180289501470501012953230879191084078127222734201573633 (-29574188931032616982491/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3287238389052641545546617279159136978845826722884893562754809602558907871484382612196808001107130174452026472395620122143264303656713613917894505160634162343948131652779717949044326411029934803684253039153372161132002559408389975592874942115143938 (-58685066477915005163049/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310406665668995851564483717773497688559027466381980163313438104555277132375960288377148702874327233411490110663361627567565825205995379382524906553638397699256181175870288720105862662682755060741943970776879717806813469912593909141206868858814594 (-59098674508301749624041/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304449081289463135161377675695243036727166961155932857089273226172549782052613318444301203498165736702789470753076369069753400243006953819420343514224542162476263858632764170075930172205577330717730528424223418984300563195798709738524502132945026 (-58992318503719273613763/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253304811509852483813062521600466179742006910118088986168901971465129050463067318730545210606138464501731105937839450427002145528985894582165971425403601562798998113924799669291199250527267349058836442801946110606780873423196819127084363735912708 (-580792700964831647127/155000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313544357163636621227355407608550830782418281134901676811392933227927635144068277032977132224572292526684472086804771272074973853854691403352390516736201991240653484304132638542670682749106914350269250412804540705212310501391786478560826970624261 (-59154690537160607843373/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247578445740166387181086071479391217309289381782477448748199442441728910552291740069893631798841777820754652738133785706693199227087440758162986533267575699954849179761828350358715561967494438492963444900499153133872561630945943927957731681558658 (-28988520528236831641161/7750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313595565430726355913646258226082996620404741991968812983673805808030113269956164637393348302158009316317683510232630654698963749436970280591496523343063407725855091269068412992095016274733769545049400587489800100504307143989668171311442217685253 (-14788901228081614262979/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281930936080313681390684390252650086761161387372767430483007160672268931679133400003068929151303286773040853133660690324004230887081728012983319801081827909633191869502988878892673110960059781197248822135604907629832119601521437573990479198441733 (-58590316078397651614521/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3238062954722063958295578783470867796087122966406496486701418808325781538212150884840384102337815409067464782267801090691136607463614316807259237885581981967372361109969951022314189875274666738968986049485281039999845615957609127170712954637029506 (-3612947979620313265287/968750000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314163961567266709983989101822360901676380280450333625842280438532225203062431320045593894540383841632970103207739071922183001129542152691070568408905093879836405601294250405208486092211047335449074151600210558377450257138701497375364703748378890 (-59165750738028471876363/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255687480604627079307121597924435258343487246339399482588972145040102708253272059160947469972364723256304283633601898437164121890326904262431026115716662212191112723846663895138188102833380588323749982323355226779212082744498637741080625845174401 (-58121806845271435900317/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283396075970350935495504496436316932883301594275328294769730906813451633994749086919706332006060817569785923366349447931239384650692596909568607765013826215946129079575645025423831758546549512901325516370006129984719771519094015326359944465764620 (-7327058832012516159003/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756680577631983010168857357098945764865070556669279592021971046739098491943711211923200641262868408014659110972960114950216056529821265373364881728970487947503773211604028671819748566526502088242987822661283295771225933422522033714743214388826380 (-3691587050751326717271/968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2634371454972698020489330875453544043176864399628740663463098800135986478454600055807841442992678743062105682735573848436085261233031921924659866331200742437886100766845756216545322748295681610914750257658641794071474727020025120044431742958252162 (-738036129113421427353/193750000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3229380574804101906454276467782768123628776244544301671614221592204062888158670115226105752151763640095115422124086293753925465146498316100540151003709708779906164273951493463139498577004042571520519123490564562762322701039133688928602760927531274 (-57652165233780181475721/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252379364037977174841567564735370175668153640218827370758996840333050582990439729033897667077738308856048803643252020602841542573691418537852809228010099208580620646920728982497430684887598908251842211239778707663037828366420215507682167051800837 (-3628921847288586700263/968750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3215631363465885882102647755332200129649282587379781415302208194775629997731676949162778079638067430685065684868648344319532730269632337979363975137468679556909561045485764836482557497451986355659755652688912353645770066750672595705390991076270209 (-3587919432409128844329/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102036241699256610532883744867322899450828893168471245699445901152351952568945444568394974238718404062711573990810968142753317208239445392031311273873344547794982937276188277424073557999595040705733946727895637661210889597277795288287596316938369 (-59087531095490852123253/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2532149465323149554184218080332352675527891686542467493113791675679795103738076512207857847132769055459131086763064418854613308415201425554414494716935987877586306212021081369598436704798456481305552102182448887925385258136117397457972541924020354 (-14707502433896680212651/3875000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3312560746893992772423706572640372493031963739173627152395562550589516758925602042725583879292949874562747962486339452991190022778795178086992587689758991649416987103717350041577864650078227998301755725009657970794695970013235779267435036523970689 (-14784282480223750003119/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314017421531331806899034886532556700366393523605070262365782122794153672267219069395240910907295627191813500109467993488336367272068821777478631119949241776850288621142881423015341293210511289922588863777855627846527114330799044668918217583382793 (-59163137569177313676363/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272402551831179710417928682485428732521251045412572003486825836062229714817481790951947615453832048074061750317353939466182537461109079170337014624456797580724985945470205396610803179814673971799237483730633290456031279581793489812842377793523985 (-58420211062538118112629/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313967098859908982912262609118500408052861087312948180169908750290103934973633309533052938177572049756308669644756042345925854958130682342371974590870557863771747628798328217245566888735784896691393030378272435993023222465304009090264040833831187 (-59162237822357185322397/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274504539193419315313865235079027982676949614115468763036070163363543320642872304260038601010428246584885946492850403201104603587685522981634725886853618382783049518955160616358995213907736181885736287972649414829486999149863996044080486577361166 (-2922886859580104364291/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052727718898717046667126051897520216202475286781631375510549550696100759781750674130726827650426085984993624771635129957425396865366432436473237775194701942272034762349422899751878926992974807722570260575539535856968091356159800666923741059346709 (-58967680207876410420507/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266323093859726898394313403553617510888000993402168167558679350099456020991537910366143835441880935428163819356507598566149191169594227810098950890853706567604685706761484459634207568511282148590820109336476020850652258048024325407363341089829134 (-29155838539412245056141/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816439568751215893134726406063045550872264570139828545565104143886447490935187769170601181928484000165010654911738344107132284476300435856720118472321725916578471391570348011712979813811271068194021910337755916612013924515978996903627148854804757 (-58858039476249095598747/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2837874410734954292596487101261977971774385758555137431376464704827696251327911098848007849513970874240692067886919281291473678684691135230553952820494604281353839259809848641047564268972662915231176817517533437849213994293014825876701422134251790 (-29387362201542346967151/7750000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277435392005984103514300247779352734647844759025118067102969867378638126535957939103590960828718880076357658626606685797957611935216281680001920365879966016263953597128214795632751619942796759588186499090408799569058932411285292786071364182024475 (-14627514760387895064651/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2499762189908573408121681581709690544470173460909814233391382732680719710633228464212976461647766001801967452109144506159562244560316247433106606590833328381638407036393161859679232094112144950798834757492133698085516086252840870753334062698107164 (-1180350838453361250279/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954113958559161157965330677404946766329146562427575661826147343563271649625832390160837837138124036310656460883396901453575826131032698841748479012253567161928235037372089824184332939655913584007171105281098863118423031348209026601561087328211230 (-58667725891916245646307/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2194176178828740631589714282175703869722632919799603983229407915709338028527101434539266266210055194719295068902594943611804896358300785306992394329212160039575066435642188716678056221371966246166687571751184767200534383212277665373219711676866847 (-14719870510833020724309/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2985484116000959094791254225224048893482078383116093804383401038891208299262781017966893905486476556769690073374175681460226555999503168461878464300009559970637200140086150914234823300241549866173248598741214266934723615853903274092671671535399185 (-58900419975138179511303/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229785344117722893596623104379408282085420503853834137601522445238320151344700577887920997506189373001625101817607137352911764669255474816651292108311985613838653827537707061138239983513209827552384258243652539838131633351554069542121623349981449 (-11531878558808135726961/3100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312886099113841123523844841062627851589290588439604030478049861251935054166316859345567913776524828095076099420646323294412420137062499614657817285792387044474370210573214229033472313895247225189735110435487756745869759690346778243852454840299650 (-14785734985689227226171/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3055442084315213910537267002762643219876571914244660426675701266689071886238870635292157050486041963308686059783066334013237648955263346231698949052763076634705151891984219556571164578067295416298801649511394010628609031849111247871682253254697224 (-294657017367901330881/77500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3166879139676345692734811222825488976868974883086367160329849361656929526033601221269987988291311095986310424809646795800399093387696563238208217268395194564372960945870839710138409443751643375754079215772894511222687295039227993440312754748616969 (-29359386605586721283607/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2644062658589878481718767325295014721837157565161322393326789480986581996912759175605406121724121995196394221665181357312684347702732570321703649688909815589018164305702041434879466180276890118959646201806621339976845813591253345603023546318823697 (-58835000016583042110717/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3288020708636592808320994064649128213482664216539741785314926875843265385704631006624916484591406802067194481035690947791908975277968078555320790889051660218394465844688287557208718459660291233089479832598384042007568922091506539914328797324517507 (-11739806474931832469817/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278227974080898336701329591483337378999463059157889069899040045140854662311861789059868436502345873937093090982060366771470787033449095271652818617107564334304926828007436752310355228769850335129317917204654313637497015210739413897710208840913184 (-3657763026594704796177/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309959179387914471885317159277776323193430391639342330950242001289037037972028915911163211466333634960145489583547957404965244854158981490824239469903469780544262213832977766847561331574596196879906185582842848481785803680495107751842081154109728 (-59090687082089201471037/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2941967117043033417220684964692694956587872934940788520120052026869959502250303030444713449093733232053838476245852461899784398486092615384075757117152265520688289390026450863007129153312652588584808169631605889476702385617948212850433296836350223 (-29528026482778391023347/7750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3097901864375420287152990614085699275116966484521989139124578181557752036917731147139429469312440318062202756023246894349537667420549047287880256747578581625421331225432114571772425856388010952170562812080169867465632319300289220404648562231365763 (-58598767554465431766609/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2198922997650078091916690999503699805408816945607213657262720537731036551348105652790047244283014741675984009661287076334064805798797313138720314121182137722692291518427496065936685375379317395519582582026014935622274082507367280948484558239260951 (-29559767560088810422917/7750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2121862968838453182372898785233058072225011777985573305223866727605147854312836244099114360660357545902112304207393140239154908087646960871217524063386290431175121981169900923632514510999510820146345964593170464123154940978702531683002338944106786 (-29564462927814516306927/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1244148139670251463576560884445218476885840537738853271265566469476104743524743535351471190233874098079274033467646896591933894243430764019740304837089753131943711681115640633582067493219162809058346667961040241377837375030508168943066664711794966 (-7372421370128077835541/1937500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2659220201460794902346464647823118277080437353659636549924722892823410646217554667586195301905400499398606411467611016246120742189411998835313342474581964189665406816940480195809277856878944556387618819083419256044434606355936876443125354776576280 (-5904560266994737292583/1550000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1934802086414972037714645254113460886791666293076848903808739931274211427148990530343828370982987690196468321582632197414484918149843625672438675696186362169974054110285651758046635343902547450089035497449960711214523161697722904708845599066857763 (-11831488237397859649413/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112864821971389381585848292099908329349328322714952221885678664955170767186097316104444053907280594456114213520276350950067157789625597534925402751213005734066407923267011887180561907651512303617632088877098629143462691661470939018667036184404248 (-29511360951119831874477/7750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1995308743350041350251445765804924682526985669884192273730854926412045645062052504420663974198062217551607024164887580030324528623234216489073507457920028675809098363451720323545791539012335790311587579657224985975437954397716714725965678464553242 (-368546154884776525617/96875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1139523659211149825964861668188265932343551369710516720566783328468455343820152171410352610123012150179305736417684731595631778452332512999681816702639525831922974139450775851155089693597856214877744569022312011786305434739131295449550112589771033 (-58861709790972772206669/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2199733968858545826883995867452536180470233086160739393849106094861136051047682093047598412994818881368389217725359866307012700469445402413260794742311495245467828422105686966409345468480526921879995140433052512572520962632382987323969811225600281 (-7337115311484432518529/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1212589859940656670901740901752655830655290098861430175159194905563089611230309128483385163746043601796283715620847582344555885128248156134924709701570461640083197792179915367723876915090045113612446904721754790162830360982268613325224241588715801 (-1172149031273744122887/310000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2182560940484497131851555366531688624214175277859521599622417301806480893393969560024378702450362173537226181256011719668847391550802439586837361257203117626088621855542672984930324873636336078995074993661055158007322925003138366008594197081121049 (-29459428380096978009411/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1118676841400829731061199362938755345071755847764986073403193055486340753241155315072034620675908881980202166314319363198934504525111318404333859172449571100336130740160736676459150729616217156238870882806158175458758180826031203058591901078102297 (-11752346690502142348887/3100000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2462380415402181709152161305411222623228484870134473263648086100984321499668732672219911272824059952353461482040609472758120228235360147879504853629913291269419150688320827480490779560525610800835509687111620898612052914777238987725234667882217603 (-59166627589202096262051/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2542683625780530376931811589862621709872887265597226365679264212608113679055708810623334791585401322445100044016613249924852176262041795784667846962834786732070005474615147876167016745759147222292029948847749791890197197783492905261679801149182232 (-58440684466395921750759/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915181271617703115926542414942834053482886801236591685248164943167961163769993076214900453472002069986513444193481008311972164655190789266743367791812587844746613065914108284801368468630709612647084346715178841127087620535029934829546675225776410 (-11823499373098373470587/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1613325155064331141000844077131485632195718964162868575552199133252343444218932100729869232785617931946677131027566175609344872641866847212635747808745723184574612563744084925465849459902064228190802993218291685944457539254399861311651545491198216 (-11466208773967477076919/3100000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290603392117421329010662965520284300771658687050635278281078738309557066383142624317925881571988515256084439161853733152763287052660518598485457185404728814998317116598351836197806021419557940742711860130291429181092499707554162832147762951115046 (-58745139965381399658453/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2960444575740514295660614241688164291145341743223301397763059438590646545694171655816961061250562663571949474464696140490902218118673429365401161613288354347346913799251779393844317460963374874456579872325552630276815453462242801233999749984616732 (-58839207719859982941327/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2326617531747306699594508485486033724425438060381008357280577597800191126089682981928337374389756795103477791748261019596766401789186521247409637462442541073028974010409631148048648081578323200410616736153512192714214626704788539846378732775010597 (-58704065040993250177521/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300958011076810779060419697687242437175256465036945926506936878081730484268839082728792670179555279205469395441404043910849998652955947090358908840042923142361388784268150555224054522466593734016261269684273755783263409877497777700493028439908635 (-29464997127669910130961/7750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293147578233672692206615923546223937522249586050135927172237347514730472123937149240071711367099047641870153288396325620539202098173980034850659646334864833932057692847214196645649398722370973603602486623309002308977172492670445287059402047627551 (-58790560835947682829021/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2161061464714627753373089720928644000416886974425331966268720060874726131109845510787955311729388411569085971098771883359569873930217829898642340347235156748675769230945817859236794443494883248076269174952865685798608162212732598024525507932905759 (-29516635708784517041769/7750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2679113519254145317949881962750985194355282430086871687881282408521396106649943215370984679848481009618337258806455469904413766756044185641511031774960763351006122597094098409800316845698240754119069617777458355154760772200355743066400237202399526 (-29403688247777071122957/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1723107006077157162032686992332042581869534269650853778408061474520307593049438066164446613254409125171238850173065719343036635006180323795487104184121288097305581386683279116012820675496787415865324056787774300193275620886269166100220659834491174 (-58860844431706411260207/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1818817523351410031552987199762703910064531927297167569969029395695571184474552857874438988399112129730114425952094407016721602200334379417560468820690391915105238870292329832172921269950606402730279081002818368156029497514787531832749514653708572 (-29487243322823041285149/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 985238620324548618631655316626231592145155856195217471840936292723767020438173732820839673597987553426929685492139232338740140687942201882307769605483254846347676633143522361036173936554923592427576881614283051056611532753938839139247792238428444 (-58772038495662425674767/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2085827091370248107445872933540387813137286885036021871043595415558150678517932125496192358677421985621216919695031357292299852015381356362551178487289738001964729808097371917971719766188837811825902120404492375992162310224704186063724006935609638 (-29583534362677664652717/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1497742183588762880425723490786282903400043345555839882660548891623697934424184175422904122283866999192144253763063575591273712503702300628224038445976069873436015998217565170765080339794582564950181774408325508634297969552908415761709391136317724 (-294084969618802898661/77500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2695160043893007933949637787096339747557294498244866728860299577618062609323089896494147057345260215215468129940348126381362894601174333317169965960102037603918891541024178799950372880256146348233165811139822121536077566016802687187518349573542182 (-29421750954251151309327/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1785567417287992137553392996830270838689837052845705929043450933056524100050773953419380992287688024788180464309933554293820871531395614683997715655326340916002095247497143694093167960750793189453092443234978015580880449683431345716187283369365798 (-117850789225736421507/31000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1924198771354780850219403026943004166394146420324074834108232075055909806084705776418412554313745296840250269325769389103215776812174019465105720561689316163004917205905156261485420653183582496669691489032909387008540188670807224802038310796513564 (-59125467304546051639461/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1790861273762140067291821463144328479846038470865899952193030896936944639742701232650208280969451633822145274918162838693562162476734544227766743866828249644733777662891045976533995441100262324100668377281199878123302758604007975418590840010821916 (-3686798029192219307073/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1068377351746616400354468204250906123386230864240630655183229252136307985992563005558553401652755621004173845330944559178633284798954378172571829777554609265924745731711278907504928315899086258822802319732758341132679257896242973204646515802734876 (-59036131491791203261377/15500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1063122513575673861972173776683300018890543899309177654910587652941359850625127664612306056122591371841661539884236179101291978323059276085273744171281220297268512935162456244597333644635644195603167287911397821904865965849414988558015745840406658 (-29395967340989512555227/7750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1323668717901472065254953945608689582148765230230100905570498736166197689016504484654602703784828401247018133786748477122527116278770280880960843447845766867696271522712668962780778029467572037329660315383557520546684743385661355978249820335411493 (-58894674185053770350211/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 876518051530736673745252232541091141385090373592696196375357063082684093150859718551648402311895283623413482556804031148313536547794475382631690843916056736152994629854714427449338975361649270752432561001649436517664014952170176833235801795305602 (-58548717815658029972067/15500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2843177956667574949043588769142770334395519953351093033697960754757509588103724942737357564749512584825492452143119492547342899086796483948678960422440125990596344616795125219973125316379102133912358734010530506066112869763540322245688500993675547 (-5859795454419842296023/1550000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2940203635600987791104848631059774582126200278665141987217978145505265451183643466808124534539129126608976200390378329680916494839560254495225384247259066164361911994321155490173140957272540551875026587900918489228351129277024552400442812849668225 (-58798616671696048246371/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571919103613039911318253044458512023578653217075016728328412764815903516571827625045086141678967552276340031069383843574725391680780954595267650258916783284047967614465118048055957330714492109861562753651018736223772718473978855267136774710911263 (-59089979460727629010587/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1766914532507678038360052270304782167602677703345707806446154286660882268736807297726524907577796866056478296409055543964738003061655602832876300355566505393955687151126227784192354133678050102965214463174177504629377274393555599646143554040717441 (-58078218509041824926181/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2236111608113367142358786054209683656913983425988918888621935941609356640554109652609678270909769310500668341586367954302307087515785252612756335412303930108944556543239974462996262027668899200116013309776793646910872219565118823178726003678158977 (-58567371253287556313997/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2067995622617884280412075228707080514237040740328494044012630302477716597192631799037700536998037311504852913219868451495773099333477748069876870699966824142910222078455714682962370449502649772141200447015376974511068628178442636491769055459078273 (-2944106009549741342139/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883919744577303382026226637786818496243280798364020398435274105061672727558684482650631219926060962403101491964503852864116081578785884542315991733625294254560993068376689611042298845673365087937475659034486960223038138596932858932054231612363039 (-1905374986673491435623/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1226133066098600639922123547188653215555913336003928481689669611893296078946549154039850117012725072203156924159949211020149243141117954203328991573882977562648581294427212408831126818433610465013860065614403843122290312845053876592449628215570719 (-14700540366461850639777/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1211762218696106977273926608299932560957717811582001864485963954257090880859451587178675676743160910088770360106407287219539640582704942653648018039248693618286900637695710295800526251319111200454279831178633330124610079528943008428717055209394463 (-56645461968576516602097/15500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3278773006119992548448679511421307235345391391287053552844842024308043737028374375755773219714711330884802247258201449921215415797207209604146976177927489907707998306452533967099233668996504279772931924193883864515069903820874615783404829959229711 (-59142811800125465269299/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438486184761378737434449755835497145743017573602399714977555673927501877104069797677649911435146200885532683355153203334631249213640401996565833740923777698719131234302292228606444374985687139017157331247737809873567493415208815513705251035402516 (-29552067543213328421943/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835123293098282384148892646736131021062991046466752323459545158238878096388963354912997012467130504240538801759060018472838571909279708610325379291406113303877187270118381571721721578089367391941564724674166688934537803747846156541731298268614934 (-59166011149922491099239/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104703146258613029302431755515775883065916213535368555084934469782826674672057631970729916260621107025598169513260746242944435606331180501451413286606789228258834107351576409398568923723411393751683710364354598217821480780280006983343234742956295 (-14754526126140428771523/3875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2645159208353979426930967553891476115770038080126840293287680954765733459625982908372655291214719169984063062528459827162664493809351395379919292337568686781814597558431080318305908598768605867678633064330206761969271016997093760378178432234987811 (-58963985613887275794429/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934438575440654198879066437793498042440869892104996648393560199349762760133033623857126828374888102386431212859568304633943010524294211467600069846775372509971248171515512412078252262145691216452272770055590629463428811220866392475750731452907801 (-58615172419242697777929/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2578691268375121072762743000351786677860033253170043719478039117171751900968135265941866470718828332798813494560741275085704143754632816681895974835507502718357313769193928931289630931442540084595755733660548417560141569433961498313346402318475544 (-59126809095530065456983/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1843253425977159504186382465954928814054164037551879266254526522661918106136577890317500730537681351585451896662903711725927265846636800090258720122204275482598450961739812533953975048848203461979170594959883112097296256992214390719500025390809369 (-59067763742498044065531/15500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2847008678865401586287471797690505110592801448315454137189995431076346596700577776386827921885464814460171670334316261607976781343600728431420702035715033385579137048205076480767952310209709427023472294196460486123907852036314088497384675140448527 (-58901395336213544855907/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2723809115810013020256403152681026964504573751784100375579436277787921852877250788973229722254497220839696713053330476723378596436611136581540719923693810585776572342780081627459349359118266080602728579949525430520482209984345461174768456215273601 (-7292827245871889044797/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090744309216663641843568352886220532936946765177863709259732793939201402438902237000511707374885312676257256975917665603425123828936756622154345654823176056253238941134950211379914897542510393162673311153341500878540506229777781351783501376753794 (-59096477419335292492647/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1451120260175871478750437527852397415063176626354473494267486840698707388801694072387407883836292772135179378340390001928886933389475167141671732805399218079113835567493351584940286171372081654589529420937915722751367134592682286035181514919530785 (-7231203637012860350379/1937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2668449879500881570065991734122436477713158725959168072043810188023028010673207524168162302054645906146683853323280674873446512047709063233677938339650866705713881300434405656955342015351562584736226235483998994277222171656005946070082855394652440 (-58652457777843506556789/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954249194226877536560711844558415721896981633870737521585837876335464905571953654948098134016216545327191788023492524727322521642810506930164569622753117857273178203937828735259927691394076763980463239894267536402275121206947957117738040356733209 (-11818434082250188354653/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528905539744797307349886262440095277496033059195061217914540888250734940746196591851569547272488505513108940896197436907883332365053663175358676673675880339625468537794437442117425982837558369191783646497877402759246827516436785669753692983152928 (-29012579275185060472353/7750000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2931828218769320656199567575432001513546484664256815397606387473409506550738240115875132598145432140755730586034081890496472674373700614143076845501798305319536025117863842627693401885471129198313268677962378864018585995673517731587905991751987473 (-58954577724796904955453/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135575755217220943617520431277639472565033240358846330265867583163396688306792821489167414506406958152950986200925356751337490050338059174521974185608262692297789268841063047816835776878447325341567225674273674355926122166317718240279128606228772 (-3692009260510272854553/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269459728779562725451006024136396265495953009364756479192132409640911971297046819324308222280741307951535547756573432147588236852122514567260869177012469670070443379212239349794607999034844831866224069182801438586049907768567836261042978405605669 (-29321388146199129082299/7750000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2299444799900830707138769097539417811749445200371793370992928401990092194930280542740096051925696573847516817083566498559948614347424513904910446186824009254647558691063170822001279377112960109479029923923195172048884584686080673684660550914076802 (-29582597610905884230657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1242551957668449566509362091040018133552941754830634211641749429524515344652136998586452897157079748481936362077177655493531739760013801717450225056438199029662649408676676325032397684257896659369432885010256438670485390345368292105438428287709477 (-57952594538105099207151/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2315273129395536404327932927114494286544252549338584838130875728672069791676403377682210231755327496669370988068030846937703117556882207674746258953032269119265860042516959986060776542121455209821378861110404933871175756071853377965092269440528678 (-29552150994600461266413/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1562936194200833363618140974722333410098491016452066006554833780190097955708827093190637664535202109999714385944456946241531412025004874881350422223934008698237571189558894799874073809634412612943292087408042934747486913843906080456314937990381852 (-14752656190190564920773/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1237144171916452206046479322027693334415178290088673940607562681724168310972647534690708755598498324866762231132642234124555730455372523795140587652616455980930156857056605793015913229168064096083309223635801080270759174327100413906002859851764005 (-58859816297250186799419/15500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2566633258244375982733216226764562475831965975170473664596748828605112191603220786215807821331007725512492618829333790707713034769803681092366229207024918707360310987459945334890620812256945409874582659885202566169075011559633030836855440033898625 (-29126458424946424146489/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527622196086400750679708926672334394303672277253373027963282240845412671832760088684711155937789205202417400850932238090611143331204643891386916926641350773094965070702880881898707664088006393622987431272481461024208880466858362681158119571882271 (-14761759442659425919803/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1477621085380508364145098389441138652853282827429249661109850192124861059090633676402880892076477644053695362461610550814504697721904370843419782738314262156266269137953925923858467943563912008062387854063361954046907097844793491615643550989439249 (-3576127514906343175233/968750000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2493059428869234791813577610425844422397398681146214369043463107271895588530334020399745276595820153318651552415785763748110476896979997196298255585791344676660645755488278042138262369772864128016617752536571563644628680365291252018304199271395622 (-11760546887698869384561/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1618276780907097693067205278172318030829775808909344232122802635070220875380109900973055175494886848164850690828387731808482196342291396865752920029010170358035942335195278886085116961178114785151480668957358924695293362991924256108955604193120540 (-59121994482735502672173/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1355427012017121480693119331127610416376433907287514613634220498688428028532253101796427202356629289171066396525798289677355246612326415375732781627627778919362519992121701162890892182040101207880497824641097647880742157123242237906991817864483109 (-14747707649500502234103/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1395380035401466768843461119269927416167884237153522887787690036575969124284541682733004158363081839673543432562499677725052672246329637325988235103409047130426359666628059991758921452019259479947694403608078381888050466536823720317019296952242449 (-14433750722382955890177/3875000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤679) (j : Fin n) :
    Fin 679 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough679 : ∀ j : Fin 39,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h679 : j.val<679
  · let offset : Fin 39 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough679 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313461762344235927839911306200427677498598932311096330584599719967580931772162792171490741112721538933767187175229644390650226966444396285791170611060794797366320151425740033972767241519416582071265358986013977060911250442524693262996379212992768 (-59153217597904326117009/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313461762344235927839911306200427677498598932311096330584599719967580931772162792171490741112721538933767187175229644390650226966444396285791170611060794797255856264532142264795142599860186846082014496458516214102276565003115038286652304599306496 (-3697076103196428575709/968750000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3300637685914718922486644305156904654125158706491827116313885884241553749837807898303705094613334262420019806000234795108308164560334266397384261436157980326356384863008468796372684936505291747281778075221943342369800735036695173760046458378670336 (-11784854984944599412767/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300637685914718922486644305156904654125158706491827116313885884241553749837807898303705094613334262420019806000234795108308164560334266397384261436157980327102372648011530707344751067311423154474697251217729709671318871239700622115167017265287424 (-2946213750672694111053/775000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3297591914040912985322871180574037921710238198642950287682474999042504469985836765079349766623981618094206321819352865413310206580453363822973386968716619649740042043898663843598855836461257638940949096950274176315431622915787336090169762693013632 (-58869902437322481342789/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3297591914040912985322871180574037921710238198642950287682474999042504469985836765079349766623981618094206321819352865413310206580453363822973386968716619650471313747792698567802132661822752356039283275280998561004149860845378764867508264265080960 (-58869902366337773217009/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313190744023243131075945343235529365631893372691769983706164057602068229054229152786160078858986016472878861956524164814721217671622958334477091085453583491143770980408872765215794861889711943180289501470501012953230879191084078127222734201573633 (-29574188931032616982491/7750000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3287238389052641545546617279159136978845826722884893562754809602558907871484382612196808001107130174452026472395620122143264303656713613917894505160634162343948131652779717949044326411029934803684253039153372161132002559408389975592874942115143938 (-58685066477915005163049/15500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 679 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310406665668995851564483717773497688559027466381980163313438104555277132375960288377148702874327233411490110663361627567565825205995379382524906553638397699256181175870288720105862662682755060741943970776879717806813469912593909141206868858814594 (-59098674508301749624041/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304449081289463135161377675695243036727166961155932857089273226172549782052613318444301203498165736702789470753076369069753400243006953819420343514224542162476263858632764170075930172205577330717730528424223418984300563195798709738524502132945026 (-58992318503719273613763/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253304811509852483813062521600466179742006910118088986168901971465129050463067318730545210606138464501731105937839450427002145528985894582165971425403601562798998113924799669291199250527267349058836442801946110606780873423196819127084363735912708 (-580792700964831647127/155000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3313544357163636621227355407608550830782418281134901676811392933227927635144068277032977132224572292526684472086804771272074973853854691403352390516736201991240653484304132638542670682749106914350269250412804540705212310501391786478560826970624261 (-59154690537160607843373/15500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3247578445740166387181086071479391217309289381782477448748199442441728910552291740069893631798841777820754652738133785706693199227087440758162986533267575699954849179761828350358715561967494438492963444900499153133872561630945943927957731681558658 (-28988520528236831641161/7750000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313595565430726355913646258226082996620404741991968812983673805808030113269956164637393348302158009316317683510232630654698963749436970280591496523343063407725855091269068412992095016274733769545049400587489800100504307143989668171311442217685253 (-14788901228081614262979/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281930936080313681390684390252650086761161387372767430483007160672268931679133400003068929151303286773040853133660690324004230887081728012983319801081827909633191869502988878892673110960059781197248822135604907629832119601521437573990479198441733 (-58590316078397651614521/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3238062954722063958295578783470867796087122966406496486701418808325781538212150884840384102337815409067464782267801090691136607463614316807259237885581981967372361109969951022314189875274666738968986049485281039999845615957609127170712954637029506 (-3612947979620313265287/968750000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3314163961567266709983989101822360901676380280450333625842280438532225203062431320045593894540383841632970103207739071922183001129542152691070568408905093879836405601294250405208486092211047335449074151600210558377450257138701497375364703748378890 (-59165750738028471876363/15500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255687480604627079307121597924435258343487246339399482588972145040102708253272059160947469972364723256304283633601898437164121890326904262431026115716662212191112723846663895138188102833380588323749982323355226779212082744498637741080625845174401 (-58121806845271435900317/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283396075970350935495504496436316932883301594275328294769730906813451633994749086919706332006060817569785923366349447931239384650692596909568607765013826215946129079575645025423831758546549512901325516370006129984719771519094015326359944465764620 (-7327058832012516159003/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756680577631983010168857357098945764865070556669279592021971046739098491943711211923200641262868408014659110972960114950216056529821265373364881728970487947503773211604028671819748566526502088242987822661283295771225933422522033714743214388826380 (-3691587050751326717271/968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2634371454972698020489330875453544043176864399628740663463098800135986478454600055807841442992678743062105682735573848436085261233031921924659866331200742437886100766845756216545322748295681610914750257658641794071474727020025120044431742958252162 (-738036129113421427353/193750000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 679 39 4 :=
  .split 2 false packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3229380574804101906454276467782768123628776244544301671614221592204062888158670115226105752151763640095115422124086293753925465146498316100540151003709708779906164273951493463139498577004042571520519123490564562762322701039133688928602760927531274 (-57652165233780181475721/15500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252379364037977174841567564735370175668153640218827370758996840333050582990439729033897667077738308856048803643252020602841542573691418537852809228010099208580620646920728982497430684887598908251842211239778707663037828366420215507682167051800837 (-3628921847288586700263/968750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3215631363465885882102647755332200129649282587379781415302208194775629997731676949162778079638067430685065684868648344319532730269632337979363975137468679556909561045485764836482557497451986355659755652688912353645770066750672595705390991076270209 (-3587919432409128844329/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102036241699256610532883744867322899450828893168471245699445901152351952568945444568394974238718404062711573990810968142753317208239445392031311273873344547794982937276188277424073557999595040705733946727895637661210889597277795288287596316938369 (-59087531095490852123253/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2532149465323149554184218080332352675527891686542467493113791675679795103738076512207857847132769055459131086763064418854613308415201425554414494716935987877586306212021081369598436704798456481305552102182448887925385258136117397457972541924020354 (-14707502433896680212651/3875000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 679 39 4 :=
  .split 2 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3312560746893992772423706572640372493031963739173627152395562550589516758925602042725583879292949874562747962486339452991190022778795178086992587689758991649416987103717350041577864650078227998301755725009657970794695970013235779267435036523970689 (-14784282480223750003119/3875000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314017421531331806899034886532556700366393523605070262365782122794153672267219069395240910907295627191813500109467993488336367272068821777478631119949241776850288621142881423015341293210511289922588863777855627846527114330799044668918217583382793 (-59163137569177313676363/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272402551831179710417928682485428732521251045412572003486825836062229714817481790951947615453832048074061750317353939466182537461109079170337014624456797580724985945470205396610803179814673971799237483730633290456031279581793489812842377793523985 (-58420211062538118112629/15500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3313967098859908982912262609118500408052861087312948180169908750290103934973633309533052938177572049756308669644756042345925854958130682342371974590870557863771747628798328217245566888735784896691393030378272435993023222465304009090264040833831187 (-59162237822357185322397/15500000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 679 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274504539193419315313865235079027982676949614115468763036070163363543320642872304260038601010428246584885946492850403201104603587685522981634725886853618382783049518955160616358995213907736181885736287972649414829486999149863996044080486577361166 (-2922886859580104364291/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052727718898717046667126051897520216202475286781631375510549550696100759781750674130726827650426085984993624771635129957425396865366432436473237775194701942272034762349422899751878926992974807722570260575539535856968091356159800666923741059346709 (-58967680207876410420507/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266323093859726898394313403553617510888000993402168167558679350099456020991537910366143835441880935428163819356507598566149191169594227810098950890853706567604685706761484459634207568511282148590820109336476020850652258048024325407363341089829134 (-29155838539412245056141/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816439568751215893134726406063045550872264570139828545565104143886447490935187769170601181928484000165010654911738344107132284476300435856720118472321725916578471391570348011712979813811271068194021910337755916612013924515978996903627148854804757 (-58858039476249095598747/15500000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 2837874410734954292596487101261977971774385758555137431376464704827696251327911098848007849513970874240692067886919281291473678684691135230553952820494604281353839259809848641047564268972662915231176817517533437849213994293014825876701422134251790 (-29387362201542346967151/7750000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3277435392005984103514300247779352734647844759025118067102969867378638126535957939103590960828718880076357658626606685797957611935216281680001920365879966016263953597128214795632751619942796759588186499090408799569058932411285292786071364182024475 (-14627514760387895064651/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2499762189908573408121681581709690544470173460909814233391382732680719710633228464212976461647766001801967452109144506159562244560316247433106606590833328381638407036393161859679232094112144950798834757492133698085516086252840870753334062698107164 (-1180350838453361250279/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954113958559161157965330677404946766329146562427575661826147343563271649625832390160837837138124036310656460883396901453575826131032698841748479012253567161928235037372089824184332939655913584007171105281098863118423031348209026601561087328211230 (-58667725891916245646307/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2194176178828740631589714282175703869722632919799603983229407915709338028527101434539266266210055194719295068902594943611804896358300785306992394329212160039575066435642188716678056221371966246166687571751184767200534383212277665373219711676866847 (-14719870510833020724309/3875000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 2985484116000959094791254225224048893482078383116093804383401038891208299262781017966893905486476556769690073374175681460226555999503168461878464300009559970637200140086150914234823300241549866173248598741214266934723615853903274092671671535399185 (-58900419975138179511303/15500000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree23 packedTree32

private theorem packedTree33OK : packedTree33.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3229785344117722893596623104379408282085420503853834137601522445238320151344700577887920997506189373001625101817607137352911764669255474816651292108311985613838653827537707061138239983513209827552384258243652539838131633351554069542121623349981449 (-11531878558808135726961/3100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312886099113841123523844841062627851589290588439604030478049861251935054166316859345567913776524828095076099420646323294412420137062499614657817285792387044474370210573214229033472313895247225189735110435487756745869759690346778243852454840299650 (-14785734985689227226171/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3055442084315213910537267002762643219876571914244660426675701266689071886238870635292157050486041963308686059783066334013237648955263346231698949052763076634705151891984219556571164578067295416298801649511394010628609031849111247871682253254697224 (-294657017367901330881/77500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3166879139676345692734811222825488976868974883086367160329849361656929526033601221269987988291311095986310424809646795800399093387696563238208217268395194564372960945870839710138409443751643375754079215772894511222687295039227993440312754748616969 (-29359386605586721283607/7750000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 2644062658589878481718767325295014721837157565161322393326789480986581996912759175605406121724121995196394221665181357312684347702732570321703649688909815589018164305702041434879466180276890118959646201806621339976845813591253345603023546318823697 (-58835000016583042110717/15500000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3288020708636592808320994064649128213482664216539741785314926875843265385704631006624916484591406802067194481035690947791908975277968078555320790889051660218394465844688287557208718459660291233089479832598384042007568922091506539914328797324517507 (-11739806474931832469817/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278227974080898336701329591483337378999463059157889069899040045140854662311861789059868436502345873937093090982060366771470787033449095271652818617107564334304926828007436752310355228769850335129317917204654313637497015210739413897710208840913184 (-3657763026594704796177/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309959179387914471885317159277776323193430391639342330950242001289037037972028915911163211466333634960145489583547957404965244854158981490824239469903469780544262213832977766847561331574596196879906185582842848481785803680495107751842081154109728 (-59090687082089201471037/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2941967117043033417220684964692694956587872934940788520120052026869959502250303030444713449093733232053838476245852461899784398486092615384075757117152265520688289390026450863007129153312652588584808169631605889476702385617948212850433296836350223 (-29528026482778391023347/7750000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3097901864375420287152990614085699275116966484521989139124578181557752036917731147139429469312440318062202756023246894349537667420549047287880256747578581625421331225432114571772425856388010952170562812080169867465632319300289220404648562231365763 (-58598767554465431766609/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2198922997650078091916690999503699805408816945607213657262720537731036551348105652790047244283014741675984009661287076334064805798797313138720314121182137722692291518427496065936685375379317395519582582026014935622274082507367280948484558239260951 (-29559767560088810422917/7750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2121862968838453182372898785233058072225011777985573305223866727605147854312836244099114360660357545902112304207393140239154908087646960871217524063386290431175121981169900923632514510999510820146345964593170464123154940978702531683002338944106786 (-29564462927814516306927/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1244148139670251463576560884445218476885840537738853271265566469476104743524743535351471190233874098079274033467646896591933894243430764019740304837089753131943711681115640633582067493219162809058346667961040241377837375030508168943066664711794966 (-7372421370128077835541/1937500000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2659220201460794902346464647823118277080437353659636549924722892823410646217554667586195301905400499398606411467611016246120742189411998835313342474581964189665406816940480195809277856878944556387618819083419256044434606355936876443125354776576280 (-5904560266994737292583/1550000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1934802086414972037714645254113460886791666293076848903808739931274211427148990530343828370982987690196468321582632197414484918149843625672438675696186362169974054110285651758046635343902547450089035497449960711214523161697722904708845599066857763 (-11831488237397859649413/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112864821971389381585848292099908329349328322714952221885678664955170767186097316104444053907280594456114213520276350950067157789625597534925402751213005734066407923267011887180561907651512303617632088877098629143462691661470939018667036184404248 (-29511360951119831874477/7750000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 679 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1995308743350041350251445765804924682526985669884192273730854926412045645062052504420663974198062217551607024164887580030324528623234216489073507457920028675809098363451720323545791539012335790311587579657224985975437954397716714725965678464553242 (-368546154884776525617/96875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1139523659211149825964861668188265932343551369710516720566783328468455343820152171410352610123012150179305736417684731595631778452332512999681816702639525831922974139450775851155089693597856214877744569022312011786305434739131295449550112589771033 (-58861709790972772206669/15500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2199733968858545826883995867452536180470233086160739393849106094861136051047682093047598412994818881368389217725359866307012700469445402413260794742311495245467828422105686966409345468480526921879995140433052512572520962632382987323969811225600281 (-7337115311484432518529/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1212589859940656670901740901752655830655290098861430175159194905563089611230309128483385163746043601796283715620847582344555885128248156134924709701570461640083197792179915367723876915090045113612446904721754790162830360982268613325224241588715801 (-1172149031273744122887/310000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2182560940484497131851555366531688624214175277859521599622417301806480893393969560024378702450362173537226181256011719668847391550802439586837361257203117626088621855542672984930324873636336078995074993661055158007322925003138366008594197081121049 (-29459428380096978009411/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1118676841400829731061199362938755345071755847764986073403193055486340753241155315072034620675908881980202166314319363198934504525111318404333859172449571100336130740160736676459150729616217156238870882806158175458758180826031203058591901078102297 (-11752346690502142348887/3100000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree39 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2462380415402181709152161305411222623228484870134473263648086100984321499668732672219911272824059952353461482040609472758120228235360147879504853629913291269419150688320827480490779560525610800835509687111620898612052914777238987725234667882217603 (-59166627589202096262051/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2542683625780530376931811589862621709872887265597226365679264212608113679055708810623334791585401322445100044016613249924852176262041795784667846962834786732070005474615147876167016745759147222292029948847749791890197197783492905261679801149182232 (-58440684466395921750759/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915181271617703115926542414942834053482886801236591685248164943167961163769993076214900453472002069986513444193481008311972164655190789266743367791812587844746613065914108284801368468630709612647084346715178841127087620535029934829546675225776410 (-11823499373098373470587/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1613325155064331141000844077131485632195718964162868575552199133252343444218932100729869232785617931946677131027566175609344872641866847212635747808745723184574612563744084925465849459902064228190802993218291685944457539254399861311651545491198216 (-11466208773967477076919/3100000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree38 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290603392117421329010662965520284300771658687050635278281078738309557066383142624317925881571988515256084439161853733152763287052660518598485457185404728814998317116598351836197806021419557940742711860130291429181092499707554162832147762951115046 (-58745139965381399658453/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2960444575740514295660614241688164291145341743223301397763059438590646545694171655816961061250562663571949474464696140490902218118673429365401161613288354347346913799251779393844317460963374874456579872325552630276815453462242801233999749984616732 (-58839207719859982941327/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2326617531747306699594508485486033724425438060381008357280577597800191126089682981928337374389756795103477791748261019596766401789186521247409637462442541073028974010409631148048648081578323200410616736153512192714214626704788539846378732775010597 (-58704065040993250177521/15500000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3300958011076810779060419697687242437175256465036945926506936878081730484268839082728792670179555279205469395441404043910849998652955947090358908840042923142361388784268150555224054522466593734016261269684273755783263409877497777700493028439908635 (-29464997127669910130961/7750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293147578233672692206615923546223937522249586050135927172237347514730472123937149240071711367099047641870153288396325620539202098173980034850659646334864833932057692847214196645649398722370973603602486623309002308977172492670445287059402047627551 (-58790560835947682829021/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2161061464714627753373089720928644000416886974425331966268720060874726131109845510787955311729388411569085971098771883359569873930217829898642340347235156748675769230945817859236794443494883248076269174952865685798608162212732598024525507932905759 (-29516635708784517041769/7750000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2679113519254145317949881962750985194355282430086871687881282408521396106649943215370984679848481009618337258806455469904413766756044185641511031774960763351006122597094098409800316845698240754119069617777458355154760772200355743066400237202399526 (-29403688247777071122957/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1723107006077157162032686992332042581869534269650853778408061474520307593049438066164446613254409125171238850173065719343036635006180323795487104184121288097305581386683279116012820675496787415865324056787774300193275620886269166100220659834491174 (-58860844431706411260207/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1818817523351410031552987199762703910064531927297167569969029395695571184474552857874438988399112129730114425952094407016721602200334379417560468820690391915105238870292329832172921269950606402730279081002818368156029497514787531832749514653708572 (-29487243322823041285149/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 985238620324548618631655316626231592145155856195217471840936292723767020438173732820839673597987553426929685492139232338740140687942201882307769605483254846347676633143522361036173936554923592427576881614283051056611532753938839139247792238428444 (-58772038495662425674767/15500000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2085827091370248107445872933540387813137286885036021871043595415558150678517932125496192358677421985621216919695031357292299852015381356362551178487289738001964729808097371917971719766188837811825902120404492375992162310224704186063724006935609638 (-29583534362677664652717/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1497742183588762880425723490786282903400043345555839882660548891623697934424184175422904122283866999192144253763063575591273712503702300628224038445976069873436015998217565170765080339794582564950181774408325508634297969552908415761709391136317724 (-294084969618802898661/77500000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 679 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2695160043893007933949637787096339747557294498244866728860299577618062609323089896494147057345260215215468129940348126381362894601174333317169965960102037603918891541024178799950372880256146348233165811139822121536077566016802687187518349573542182 (-29421750954251151309327/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1785567417287992137553392996830270838689837052845705929043450933056524100050773953419380992287688024788180464309933554293820871531395614683997715655326340916002095247497143694093167960750793189453092443234978015580880449683431345716187283369365798 (-117850789225736421507/31000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 679 39 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1924198771354780850219403026943004166394146420324074834108232075055909806084705776418412554313745296840250269325769389103215776812174019465105720561689316163004917205905156261485420653183582496669691489032909387008540188670807224802038310796513564 (-59125467304546051639461/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1790861273762140067291821463144328479846038470865899952193030896936944639742701232650208280969451633822145274918162838693562162476734544227766743866828249644733777662891045976533995441100262324100668377281199878123302758604007975418590840010821916 (-3686798029192219307073/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1068377351746616400354468204250906123386230864240630655183229252136307985992563005558553401652755621004173845330944559178633284798954378172571829777554609265924745731711278907504928315899086258822802319732758341132679257896242973204646515802734876 (-59036131491791203261377/15500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1063122513575673861972173776683300018890543899309177654910587652941359850625127664612306056122591371841661539884236179101291978323059276085273744171281220297268512935162456244597333644635644195603167287911397821904865965849414988558015745840406658 (-29395967340989512555227/7750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1323668717901472065254953945608689582148765230230100905570498736166197689016504484654602703784828401247018133786748477122527116278770280880960843447845766867696271522712668962780778029467572037329660315383557520546684743385661355978249820335411493 (-58894674185053770350211/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 876518051530736673745252232541091141385090373592696196375357063082684093150859718551648402311895283623413482556804031148313536547794475382631690843916056736152994629854714427449338975361649270752432561001649436517664014952170176833235801795305602 (-58548717815658029972067/15500000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree51 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 679 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2843177956667574949043588769142770334395519953351093033697960754757509588103724942737357564749512584825492452143119492547342899086796483948678960422440125990596344616795125219973125316379102133912358734010530506066112869763540322245688500993675547 (-5859795454419842296023/1550000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2940203635600987791104848631059774582126200278665141987217978145505265451183643466808124534539129126608976200390378329680916494839560254495225384247259066164361911994321155490173140957272540551875026587900918489228351129277024552400442812849668225 (-58798616671696048246371/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571919103613039911318253044458512023578653217075016728328412764815903516571827625045086141678967552276340031069383843574725391680780954595267650258916783284047967614465118048055957330714492109861562753651018736223772718473978855267136774710911263 (-59089979460727629010587/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1766914532507678038360052270304782167602677703345707806446154286660882268736807297726524907577796866056478296409055543964738003061655602832876300355566505393955687151126227784192354133678050102965214463174177504629377274393555599646143554040717441 (-58078218509041824926181/15500000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 2236111608113367142358786054209683656913983425988918888621935941609356640554109652609678270909769310500668341586367954302307087515785252612756335412303930108944556543239974462996262027668899200116013309776793646910872219565118823178726003678158977 (-58567371253287556313997/15500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2067995622617884280412075228707080514237040740328494044012630302477716597192631799037700536998037311504852913219868451495773099333477748069876870699966824142910222078455714682962370449502649772141200447015376974511068628178442636491769055459078273 (-2944106009549741342139/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883919744577303382026226637786818496243280798364020398435274105061672727558684482650631219926060962403101491964503852864116081578785884542315991733625294254560993068376689611042298845673365087937475659034486960223038138596932858932054231612363039 (-1905374986673491435623/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1226133066098600639922123547188653215555913336003928481689669611893296078946549154039850117012725072203156924159949211020149243141117954203328991573882977562648581294427212408831126818433610465013860065614403843122290312845053876592449628215570719 (-14700540366461850639777/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1211762218696106977273926608299932560957717811582001864485963954257090880859451587178675676743160910088770360106407287219539640582704942653648018039248693618286900637695710295800526251319111200454279831178633330124610079528943008428717055209394463 (-56645461968576516602097/15500000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree48 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 3278773006119992548448679511421307235345391391287053552844842024308043737028374375755773219714711330884802247258201449921215415797207209604146976177927489907707998306452533967099233668996504279772931924193883864515069903820874615783404829959229711 (-59142811800125465269299/15500000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 679 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438486184761378737434449755835497145743017573602399714977555673927501877104069797677649911435146200885532683355153203334631249213640401996565833740923777698719131234302292228606444374985687139017157331247737809873567493415208815513705251035402516 (-29552067543213328421943/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835123293098282384148892646736131021062991046466752323459545158238878096388963354912997012467130504240538801759060018472838571909279708610325379291406113303877187270118381571721721578089367391941564724674166688934537803747846156541731298268614934 (-59166011149922491099239/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104703146258613029302431755515775883065916213535368555084934469782826674672057631970729916260621107025598169513260746242944435606331180501451413286606789228258834107351576409398568923723411393751683710364354598217821480780280006983343234742956295 (-14754526126140428771523/3875000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2645159208353979426930967553891476115770038080126840293287680954765733459625982908372655291214719169984063062528459827162664493809351395379919292337568686781814597558431080318305908598768605867678633064330206761969271016997093760378178432234987811 (-58963985613887275794429/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934438575440654198879066437793498042440869892104996648393560199349762760133033623857126828374888102386431212859568304633943010524294211467600069846775372509971248171515512412078252262145691216452272770055590629463428811220866392475750731452907801 (-58615172419242697777929/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2578691268375121072762743000351786677860033253170043719478039117171751900968135265941866470718828332798813494560741275085704143754632816681895974835507502718357313769193928931289630931442540084595755733660548417560141569433961498313346402318475544 (-59126809095530065456983/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1843253425977159504186382465954928814054164037551879266254526522661918106136577890317500730537681351585451896662903711725927265846636800090258720122204275482598450961739812533953975048848203461979170594959883112097296256992214390719500025390809369 (-59067763742498044065531/15500000000000000000000:ℚ) true)))

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 679 39 4 :=
  .leaf (decodeClippedLeaf 16 2847008678865401586287471797690505110592801448315454137189995431076346596700577776386827921885464814460171670334316261607976781343600728431420702035715033385579137048205076480767952310209709427023472294196460486123907852036314088497384675140448527 (-58901395336213544855907/15500000000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2723809115810013020256403152681026964504573751784100375579436277787921852877250788973229722254497220839696713053330476723378596436611136581540719923693810585776572342780081627459349359118266080602728579949525430520482209984345461174768456215273601 (-7292827245871889044797/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090744309216663641843568352886220532936946765177863709259732793939201402438902237000511707374885312676257256975917665603425123828936756622154345654823176056253238941134950211379914897542510393162673311153341500878540506229777781351783501376753794 (-59096477419335292492647/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1451120260175871478750437527852397415063176626354473494267486840698707388801694072387407883836292772135179378340390001928886933389475167141671732805399218079113835567493351584940286171372081654589529420937915722751367134592682286035181514919530785 (-7231203637012860350379/1937500000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2668449879500881570065991734122436477713158725959168072043810188023028010673207524168162302054645906146683853323280674873446512047709063233677938339650866705713881300434405656955342015351562584736226235483998994277222171656005946070082855394652440 (-58652457777843506556789/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954249194226877536560711844558415721896981633870737521585837876335464905571953654948098134016216545327191788023492524727322521642810506930164569622753117857273178203937828735259927691394076763980463239894267536402275121206947957117738040356733209 (-11818434082250188354653/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528905539744797307349886262440095277496033059195061217914540888250734940746196591851569547272488505513108940896197436907883332365053663175358676673675880339625468537794437442117425982837558369191783646497877402759246827516436785669753692983152928 (-29012579275185060472353/7750000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree73 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2931828218769320656199567575432001513546484664256815397606387473409506550738240115875132598145432140755730586034081890496472674373700614143076845501798305319536025117863842627693401885471129198313268677962378864018585995673517731587905991751987473 (-58954577724796904955453/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135575755217220943617520431277639472565033240358846330265867583163396688306792821489167414506406958152950986200925356751337490050338059174521974185608262692297789268841063047816835776878447325341567225674273674355926122166317718240279128606228772 (-3692009260510272854553/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269459728779562725451006024136396265495953009364756479192132409640911971297046819324308222280741307951535547756573432147588236852122514567260869177012469670070443379212239349794607999034844831866224069182801438586049907768567836261042978405605669 (-29321388146199129082299/7750000000000000000000:ℚ) true)))

private theorem packedTree80OK : packedTree80.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2299444799900830707138769097539417811749445200371793370992928401990092194930280542740096051925696573847516817083566498559948614347424513904910446186824009254647558691063170822001279377112960109479029923923195172048884584686080673684660550914076802 (-29582597610905884230657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1242551957668449566509362091040018133552941754830634211641749429524515344652136998586452897157079748481936362077177655493531739760013801717450225056438199029662649408676676325032397684257896659369432885010256438670485390345368292105438428287709477 (-57952594538105099207151/15500000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 679 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2315273129395536404327932927114494286544252549338584838130875728672069791676403377682210231755327496669370988068030846937703117556882207674746258953032269119265860042516959986060776542121455209821378861110404933871175756071853377965092269440528678 (-29552150994600461266413/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1562936194200833363618140974722333410098491016452066006554833780190097955708827093190637664535202109999714385944456946241531412025004874881350422223934008698237571189558894799874073809634412612943292087408042934747486913843906080456314937990381852 (-14752656190190564920773/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1237144171916452206046479322027693334415178290088673940607562681724168310972647534690708755598498324866762231132642234124555730455372523795140587652616455980930156857056605793015913229168064096083309223635801080270759174327100413906002859851764005 (-58859816297250186799419/15500000000000000000000:ℚ) true))

private theorem packedTree82OK : packedTree82.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree80 packedTree83

private theorem packedTree84OK : packedTree84.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2566633258244375982733216226764562475831965975170473664596748828605112191603220786215807821331007725512492618829333790707713034769803681092366229207024918707360310987459945334890620812256945409874582659885202566169075011559633030836855440033898625 (-29126458424946424146489/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527622196086400750679708926672334394303672277253373027963282240845412671832760088684711155937789205202417400850932238090611143331204643891386916926641350773094965070702880881898707664088006393622987431272481461024208880466858362681158119571882271 (-14761759442659425919803/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1477621085380508364145098389441138652853282827429249661109850192124861059090633676402880892076477644053695362461610550814504697721904370843419782738314262156266269137953925923858467943563912008062387854063361954046907097844793491615643550989439249 (-3576127514906343175233/968750000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 679 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2493059428869234791813577610425844422397398681146214369043463107271895588530334020399745276595820153318651552415785763748110476896979997196298255585791344676660645755488278042138262369772864128016617752536571563644628680365291252018304199271395622 (-11760546887698869384561/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1618276780907097693067205278172318030829775808909344232122802635070220875380109900973055175494886848164850690828387731808482196342291396865752920029010170358035942335195278886085116961178114785151480668957358924695293362991924256108955604193120540 (-59121994482735502672173/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1355427012017121480693119331127610416376433907287514613634220498688428028532253101796427202356629289171066396525798289677355246612326415375732781627627778919362519992121701162890892182040101207880497824641097647880742157123242237906991817864483109 (-14747707649500502234103/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1395380035401466768843461119269927416167884237153522887787690036575969124284541682733004158363081839673543432562499677725052672246329637325988235103409047130426359666628059991758921452019259479947694403608078381888050466536823720317019296952242449 (-14433750722382955890177/3875000000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 679 39 4 :=
  .split 1 false packedTree85 packedTree86

private theorem packedTree87OK : packedTree87.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 679 39 4 :=
  .split 2 true packedTree84 packedTree87

private theorem packedTree88OK : packedTree88.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 679 39 4 :=
  .split 0 true packedTree79 packedTree88

private theorem packedTree89OK : packedTree89.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 679 39 4 :=
  .split 1 true packedTree68 packedTree89

private theorem packedTree90OK : packedTree90.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 679 39 4 :=
  .split 2 false packedTree37 packedTree90

private theorem packedTree91OK : packedTree91.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 679 39 4 :=
  .split 0 false packedTree22 packedTree91

private theorem packedTree92OK : packedTree92.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree91OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree92 from rfl]
  exact packedTree92OK

private theorem numeric310Signed330TailsG2S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG2S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG2S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 2≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG2S1Grouped4Support16

#print axioms solution
