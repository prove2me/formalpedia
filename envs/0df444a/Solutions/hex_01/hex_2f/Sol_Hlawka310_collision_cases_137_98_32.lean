-- Prove2me | solution 1 for Hlawka310.collision_cases_137_98_32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:47:05.660159+00:00
-- url     : https://prove2.me/submissions/c2261710-900e-4c54-8359-d2308947d23e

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

private def supportWords_packet0 : Array ℕ := #[586621064136749687379333271595868158964013341019566919796154691818081335475499241047009010225764500514661221163121601901543432830101077935865678748993588855063284557491551516044184413309423267652005855193270806448917333514563204685602886952276222409208731081620216776828116890646801467994903588874497019144328396817648821554415098228768619311660000472091281871430408443599759277964514544384872033694378332581915980,
  455809386083423349210083735787354987855629815256784905713465118239186848928324800286223217428665514490591722571591823522737565996229910176877048578621397167951458738118365211887559129578275933728503854134525780928610415059975278059335423789063747061419833337385022062688481370523513061591307194167826816501380466279168064018627269093485171376528613705775012743235951271942940113588282181344006706900292559290785252,
  1194812852379480780257566151922797735779450895460826242674601462895088015904924132962383379223328014571413993633291946186620816706427502858214622472948940309697893902756347753673188522181921512012544943291404807611066714242577978787268640678554517815320898613943669349845640360153509944698826718979277325896046742082985258077169005235890215937669246205925087273495961118486080890435574989977721578529717121052571117,
  486824093838689790612794379479552574851152383863611913336040476148637230683187890532426129037207224107202422542205810497905971366539004537371668963572367567634263551254590065837645092971475807698983119622130820373654771142324654594541801255932385676206042113139179700282016577124524499569270095037186407076415760566444633693914077773364537478332235660649556355461541390525820170926615649971764906031392117412284576,
  611350994462237977635991580361371884234707687307725542626125123544158326851702857946346659775509941447125235557450776342992951474247535441344220904926444821486217633946762864396559859336457834505259925382609144492683359014062022010127799866205658137302377038678546641560191771848693798899696797344484670797614637936750857966146140651909411065969507469390929208245778180395334064873448280316889767761521167055970527,
  1189328964474993133071330166009087584044473664788940321318907660822884053519783351578368633193190709697038851718207866341529450190543922471624566518242582175723070235938092708479349644611227865609254540317026115843600291648704868246986521182837453219643303743133509064024507646215328475654851594955133590902808144735097811925381872603997977479229465440609853947004697099619266702935643108115459166531686321384861747,
  404719332596659968121065516002897233733284932970002152538598258282401659412908026262379374982840807186691415854868861033650035120992427293226330498499740570547251822133862516382523940721730905199980101242339438836484113460208526465383763800959353377215147867337194232914539616770423129101476025337920059643859581874363902902602489141275862215205131488029138240827245391234730959395523522324546219767398714752989852,
  383070575395398557121386233753301017754120727465568120670907911194735660981611770179793827152051356170456489138406569891779585388260952058359208596140050176458934823210101165560329382107633965416436018791695054153195490521047666922900344839898146608927987320054413471121214988372275725439832243779291601578637570545338767805400045195337402546543779428196084031119343604709461854618661934920182883693885525218256330,
  931308643422714236495726789506059538084078698035954261098262056712824212882628592337719144869228076590511280032558681584202907135081737680232556913993086716404312639626338621639631782082756617837273418781912211512398934250701926485976820319724909190441210496030113240577033717733736581852954127635076980438175065911647830097959026250964509492810107115162766066109210180737224844595368819758764222242223096208472466,
  4590169233082319220209723188433721834862535822423673028824669336953279491446736253761030813585850957022093108312884732930829463176774094276820215973885611566117093602867847795899054709314705992762375065987899285320030593506244678454157095058854533880927766838656650230396233200892394281809678795459629702778255329320897197852572689431716685017407519532042009049152864188534784560888850227]

private def model_packet0 : ClippedChartReplay 64 159 25 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3151404423322033839013143751620625420497020570072932469927242912132312720848558793798319456901952344546264907870060585972416661117247256410380507182610416264826380104428196574174212627903866652025286656297639525662328429205161324535253195275796736 (-181484210108372390427/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2774260016276329479294264164944302789504747850244984500354559715862599356495948634635516203694439965620691081112798325347674805366445984586168463908517978556591964050374668284775343197001962282250947553480058855480723379022996016266400644239081729 (-466896996263190244677/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2677465842469007564623900657940307452833091639047705529419739504727080781744318700517459996795567354878113343109454964008612482459772401904734196076409241269482844435326327969933285168674675896486546512894870719849615375271065978283646330838532226 (-373072241335780793259/100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2791836928368331783520494271872773511913560005521803566608499322965311411531125443838666567006493160619414069934905423936079873028418107526827324875658353680129293123976842495305918999678043126200541752142260865652638602673142194442559867457437826 (-469103073180744353271/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266558896729495665117736196590432483212356926417599054985685677017400970261031986965318504389720161181877811770489719291851531060596862347184369179831309260381230402873871957230873895852052381608590325044790826739501001278356899808347458842292354 (-1881157697478991494903/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2359731021655644558286804286112227101736385662327378748244250263979703173055936189546958448554193555477880493159550014276238381697252721958564942242412033524351485998389808472730472646582422319866031913956837444680593631694452448577063043327115524 (-1880769525140978759973/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215210210632427642149346953248151049527934304757312184338612240097278435956051326903331451460590020066372434734543685246363029892792745253677859633739698550338527235572770375164114155257961818655291259442574645058749689192181810703199250698051846 (-186644211875047626843/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2895418593882766347999619723840758632411617459814526963192256930806297497420040381379807459983231535959172633356203016773543712190802630303611305448283391623836355022085762995122495486240416539286057649242515025742498746054363094743149171203375366 (-1859826734310106896951/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2807209540751640124387106631943719446129723987818028314238444229634738528998470374233046261550544561209954903306143287400531539208591406207020374216506276864143133731729034259489603526955012671927530707957534462762615065557119012451482356375462150 (-1879695654037458865659/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3159654424179114292823142779177334091157956671444715242227232455278897421303258242939409466581870828923965917716550945807005393742677414086531655848668427450931862323798509531463676916161563618218651550351592089029792614249128439810327726835335430 (-29399149565629865643/7812500000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3019102629861794118817359827554520166388460648278988965616244059717099596915500670391889151199689719606286309977897731900179041058718337708980356321018481643493972940144634836801372567899447216129751959964154604700738948828217454533376564975177858 (-1853356393610544946107/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3061625052791964700474192059250063352900675086739270283796739660735076926313899113612038052397244059661997309514873463835576997063716554569175030184125346632280609658187746875811352365843666101345678017372851542091784001591834970716295434524381453 (-93948558940593156939/25000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2528356615363546528431159296324594832069603781555516638583854455598199715611100905294869057270420004686006839233926762298125658507838100432749143626870568265430509385514220147915001009919744750221409888437441319699058167464870570333451449993851010 (-941470887807806215503/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2272382845653507174519878904867458758299466539593432177969434010897609577833849041898740058362602555003371205797547984500756169341140363939223459642214330598738251841343197128555468817792280318905672044113676387948760725413771700779076961248731266 (-1880229629307946893339/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2588135416848177393353364128443776632625188748606387588876524299588245216879542312527875817900174277961008514719117858746275935665005608733789230423104534144417864709518359637117852086522690600582386207795412253266322771492552306980426451688706178 (-1877731643155959058941/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897827231768124545345256748783013732679115111020662178004963618574318789749474547628282477019700876177833616397495468213673989812564874263683877447675936529077287017193051381514897464250075516076339945568811298051101869832149998084328033321332866 (-93207081324704992203/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2444041734755085174011541049412848631577902381711899370773487769803957791380300360290558257109555072912295832438581859311326781542032051646172919362608176524785264518560869291311641342809361990234112250261276038499013133818602016842004662535950466 (-37614994559207889771/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2774639337737993458999112134800764816660654751103581169702614877339671174153477867871988072079722466127690337652529261857254729538064723444617157522148979731728315663460241745326806397229937207659667400304422275075154727824197140367204642780229762 (-934589454892090074747/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2954892854645720708084139026665392781095864918193187756799774001055547558906947280675502631339772943599080287465361785604868832498933580248238269366241403391811300385194283263993728078489762643110347201516219836567140495708512758270047454952100109 (-75018250596732109869/20000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2514331853538278298994325605511014885558018563149291411461341756791704836921960891726135926258465420449767374408141151003936983489493779108301487877473552109436954776720426298900858896522867765286729561931592865522399676930361808103997762657214594 (-939960781089495318273/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3258909199499894386018351820945339888553687055259746792221453135428340157819728338693888962883605019974492939075248220488389125686842341903914386680872491082613281688778943707141637530374489762933461775802344722245429231302626169328108751059992705 (-117297020477917018773/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069896148315292995786804872911923470726102921855103432502632495738730230378603664595122637738348340512797007109496040458345278042603797339770274103423895428078495809209403078843713933630278113142973595293745304278447194628666047373166483711627393 (-183923047029407155329/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3205891217664644997064120999494608942284222268718704985731725232208952965699198082938445086332217562483972440137761321112163510169912054641148034212470542255813467526421997685669806832640508781050361717367861713909973146490731382751916948047306882 (-1876139895159128315397/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2424342961492200946650281345357908151234109065795737291612268943067606457750053351616356500885004892196075399366650312517055105293578759639135220714355127472448824955044888905794737268605592716144771643731853291195285549920519343476051694894489730 (-374518296210302211081/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1974750160882355016921744046440465538783641658353833144867891984440345980042531799728276256230129079441953658260858408877302329584992796644076129909618428459977444306985885300876987520146570766330331208069197527921853870737300385268269996171448582 (-375811524971326188963/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2530260593953447612283480630000455510120825792333584244953951415023469325487075956766060311894608613344333186842451279607963212158816497654598094824427054848465406515135286521646482364395831753989080715881186134576357064682256842491474498949918850 (-1866421182633183328461/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1558739877274178965485233930244930859333989766696447732152647585263409966872034361700040647321014622978014056326669451600973753975977395815793142537609831582149540197678974044479956050069056165106269803320554544425370144977659567384978191896129798 (-2350222080229556127/625000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2348044180297041818300785603368362165084697624829666511754776427955466787151642050454095484821913944130765433875180298357063332287915021333968626213598116168291075406419592224195721470678202661746431302826334013454614066912156471037557472016662658 (-933764763107790565293/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072249462518403330466843200802006613756064506879648666480981429347735509078607634542454293479888937428039567574287435866912825527623154682386049037125615686350866007741023083523030284985093893726744107393783877626780369404089274986824505231130754 (-117291171062982123/31250000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2742023031655806679256614053971873144430083420136079806482392434902386011892933343598187962119776854445391571472923100642332046267390637747101792356796790606402768371033739153216372513648788800528685333324592322921831509583250905364832145615388802 (-939818924668179636093/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2803079695593863989073343404340591755254026151914854281357028553656298651082919687358558534801205573145072860545006289023208461208411349419214702799419810712609133499940215779689172219633134410414648284073264693394185743380321716329150938863292545 (-935374728627243867/250000000000000000:ℚ) true)))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤159) (j : Fin n) :
    Fin 159 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough159 : ∀ j : Fin 31,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h159 : j.val<159
  · let offset : Fin 31 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough159 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3151404423322033839013143751620625420497020570072932469927242912132312720848558793798319456901952344546264907870060585972416661117247256410380507182610416264826380104428196574174212627903866652025286656297639525662328429205161324535253195275796736 (-181484210108372390427/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2774260016276329479294264164944302789504747850244984500354559715862599356495948634635516203694439965620691081112798325347674805366445984586168463908517978556591964050374668284775343197001962282250947553480058855480723379022996016266400644239081729 (-466896996263190244677/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2677465842469007564623900657940307452833091639047705529419739504727080781744318700517459996795567354878113343109454964008612482459772401904734196076409241269482844435326327969933285168674675896486546512894870719849615375271065978283646330838532226 (-373072241335780793259/100000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2791836928368331783520494271872773511913560005521803566608499322965311411531125443838666567006493160619414069934905423936079873028418107526827324875658353680129293123976842495305918999678043126200541752142260865652638602673142194442559867457437826 (-469103073180744353271/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266558896729495665117736196590432483212356926417599054985685677017400970261031986965318504389720161181877811770489719291851531060596862347184369179831309260381230402873871957230873895852052381608590325044790826739501001278356899808347458842292354 (-1881157697478991494903/500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 2359731021655644558286804286112227101736385662327378748244250263979703173055936189546958448554193555477880493159550014276238381697252721958564942242412033524351485998389808472730472646582422319866031913956837444680593631694452448577063043327115524 (-1880769525140978759973/500000000000000000000:ℚ) true)

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215210210632427642149346953248151049527934304757312184338612240097278435956051326903331451460590020066372434734543685246363029892792745253677859633739698550338527235572770375164114155257961818655291259442574645058749689192181810703199250698051846 (-186644211875047626843/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2895418593882766347999619723840758632411617459814526963192256930806297497420040381379807459983231535959172633356203016773543712190802630303611305448283391623836355022085762995122495486240416539286057649242515025742498746054363094743149171203375366 (-1859826734310106896951/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2807209540751640124387106631943719446129723987818028314238444229634738528998470374233046261550544561209954903306143287400531539208591406207020374216506276864143133731729034259489603526955012671927530707957534462762615065557119012451482356375462150 (-1879695654037458865659/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3159654424179114292823142779177334091157956671444715242227232455278897421303258242939409466581870828923965917716550945807005393742677414086531655848668427450931862323798509531463676916161563618218651550351592089029792614249128439810327726835335430 (-29399149565629865643/7812500000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 true packedTree1_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3019102629861794118817359827554520166388460648278988965616244059717099596915500670391889151199689719606286309977897731900179041058718337708980356321018481643493972940144634836801372567899447216129751959964154604700738948828217454533376564975177858 (-1853356393610544946107/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3061625052791964700474192059250063352900675086739270283796739660735076926313899113612038052397244059661997309514873463835576997063716554569175030184125346632280609658187746875811352365843666101345678017372851542091784001591834970716295434524381453 (-93948558940593156939/25000000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 2528356615363546528431159296324594832069603781555516638583854455598199715611100905294869057270420004686006839233926762298125658507838100432749143626870568265430509385514220147915001009919744750221409888437441319699058167464870570333451449993851010 (-941470887807806215503/250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 2272382845653507174519878904867458758299466539593432177969434010897609577833849041898740058362602555003371205797547984500756169341140363939223459642214330598738251841343197128555468817792280318905672044113676387948760725413771700779076961248731266 (-1880229629307946893339/500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2588135416848177393353364128443776632625188748606387588876524299588245216879542312527875817900174277961008514719117858746275935665005608733789230423104534144417864709518359637117852086522690600582386207795412253266322771492552306980426451688706178 (-1877731643155959058941/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897827231768124545345256748783013732679115111020662178004963618574318789749474547628282477019700876177833616397495468213673989812564874263683877447675936529077287017193051381514897464250075516076339945568811298051101869832149998084328033321332866 (-93207081324704992203/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2444041734755085174011541049412848631577902381711899370773487769803957791380300360290558257109555072912295832438581859311326781542032051646172919362608176524785264518560869291311641342809361990234112250261276038499013133818602016842004662535950466 (-37614994559207889771/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2774639337737993458999112134800764816660654751103581169702614877339671174153477867871988072079722466127690337652529261857254729538064723444617157522148979731728315663460241745326806397229937207659667400304422275075154727824197140367204642780229762 (-934589454892090074747/250000000000000000000:ℚ) true))))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 2954892854645720708084139026665392781095864918193187756799774001055547558906947280675502631339772943599080287465361785604868832498933580248238269366241403391811300385194283263993728078489762643110347201516219836567140495708512758270047454952100109 (-75018250596732109869/20000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 true packedTree8_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 2514331853538278298994325605511014885558018563149291411461341756791704836921960891726135926258465420449767374408141151003936983489493779108301487877473552109436954776720426298900858896522867765286729561931592865522399676930361808103997762657214594 (-939960781089495318273/250000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3258909199499894386018351820945339888553687055259746792221453135428340157819728338693888962883605019974492939075248220488389125686842341903914386680872491082613281688778943707141637530374489762933461775802344722245429231302626169328108751059992705 (-117297020477917018773/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069896148315292995786804872911923470726102921855103432502632495738730230378603664595122637738348340512797007109496040458345278042603797339770274103423895428078495809209403078843713933630278113142973595293745304278447194628666047373166483711627393 (-183923047029407155329/50000000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 159 25 4 :=
  .leaf (decodeClippedLeaf 16 3205891217664644997064120999494608942284222268718704985731725232208952965699198082938445086332217562483972440137761321112163510169912054641148034212470542255813467526421997685669806832640508781050361717367861713909973146490731382751916948047306882 (-1876139895159128315397/500000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2424342961492200946650281345357908151234109065795737291612268943067606457750053351616356500885004892196075399366650312517055105293578759639135220714355127472448824955044888905794737268605592716144771643731853291195285549920519343476051694894489730 (-374518296210302211081/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1974750160882355016921744046440465538783641658353833144867891984440345980042531799728276256230129079441953658260858408877302329584992796644076129909618428459977444306985885300876987520146570766330331208069197527921853870737300385268269996171448582 (-375811524971326188963/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2530260593953447612283480630000455510120825792333584244953951415023469325487075956766060311894608613344333186842451279607963212158816497654598094824427054848465406515135286521646482364395831753989080715881186134576357064682256842491474498949918850 (-1866421182633183328461/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1558739877274178965485233930244930859333989766696447732152647585263409966872034361700040647321014622978014056326669451600973753975977395815793142537609831582149540197678974044479956050069056165106269803320554544425370144977659567384978191896129798 (-2350222080229556127/625000000000000000:ℚ) true)))

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2348044180297041818300785603368362165084697624829666511754776427955466787151642050454095484821913944130765433875180298357063332287915021333968626213598116168291075406419592224195721470678202661746431302826334013454614066912156471037557472016662658 (-933764763107790565293/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072249462518403330466843200802006613756064506879648666480981429347735509078607634542454293479888937428039567574287435866912825527623154682386049037125615686350866007741023083523030284985093893726744107393783877626780369404089274986824505231130754 (-117291171062982123/31250000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 false packedTree17_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 false packedTree16_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2742023031655806679256614053971873144430083420136079806482392434902386011892933343598187962119776854445391571472923100642332046267390637747101792356796790606402768371033739153216372513648788800528685333324592322921831509583250905364832145615388802 (-939818924668179636093/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2803079695593863989073343404340591755254026151914854281357028553656298651082919687358558534801205573145072860545006289023208461208411349419214702799419810712609133499940215779689172219633134410414648284073264693394185743380321716329150938863292545 (-935374728627243867/250000000000000000:ℚ) true))

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 159 25 4 :=
  .split 0 true packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 159 25 4 :=
  .split 1 true packedTree15_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 159 25 4 :=
  .split 2 true packedTree14_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree25OK_packet0⟩

private def packedTree27 : ClippedChartTree 159 25 4 :=
  .split 2 false packedTree7_packet0 packedTree26_packet0

private theorem packedTree27OK : packedTree27.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree26OK_packet0⟩

private def packedTree28 : ClippedChartTree 159 25 4 :=
  .split 1 false packedTree0_packet0 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree27OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree28 from rfl]
  exact packedTree28OK

private theorem numeric310Collision137S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision137S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision137S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_137 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 137).1 (representativePattern 137).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 137 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision137S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet2 : Array ℕ := #[673783906901982163125831942773414718064327633384645379769108704890349900527476714549130089277024619388764900454521801785300909616541760180577912615145312187649449126129121935177053099155108002552861885344236619797281678915473060515733271234722621238154985515610815396557325228691990582982360118458433676640865660532348019836475475906566532085722232208961656593291296787490948858667862017792924832270395395087828823,
  158345584659701373855197742665237576505293512363715750901510687496602143060408270485005986374500747691543007761327361264565432594352458290920983324681232286434097539201689507163393962618883771739827635840767366815438375850735285202201570781581386957012553607680820444374883694155357022399294616465109407011346572101333372032090254849229560244933208276591936311622701136118886367484687503190048958592945485911565553,
  666217960183620066257660002350201451063592355801857117161761543294421280664401013283541531933024562852443573879982413097489707096066508752774433801943896239055036356676630451568627027535574581650284898439140193773934484722679888801354413192037701500996919444828048610048774335465572621404820538133390914953376165684883267814988700503950260101626241791840256163320700227893342687760902843056399006247022840031078647,
  551436351206106377065323117068343423719436679590629240787829166942312991350968027038093167026382270907130969684100033736907777991524156452731685468005588023080268484163027665783457767170561825835081344308434707480458331260739101836578670498941674880957314623682113435522129722841269389676489486998287852034666566509524457362543788093615787284279309296173579897107587366117209130784022014301480868089013563203316114,
  838631645321148055063482648545309606885672659217853901362594813219144709913580025541837316996789362658247120495152643644472999883050927893369239896639570550007481822096464335195484136720584264050351449381306906941213751401550415510932161180630489725189002916259373002559467557504256119735527617046942980236608897844809693858444880167169946651988152759462565008827601567628599696514701316065440411226205381216589332,
  487327155897318953902910440495862760066165113320999452767645932892382788676067054411635401596818925886015242654742382053103157131934303569005139304298947873251081834305140963864971158715563631785459778064305204635786727991428245404796624750135346930158856769479925040305361890209696763925139468882540739002973836123173640332560053285269890800245972281505748982852837154351283361985592445895213644907611438489190932,
  135618058656720427500205836671690417577816583243060723255144615192357807307239936406417602337380165215239958555797979725920190677918606826966603031173153370763762660248166195311947334792037452060114029443904423612074281323356902129560449670483922493140467322091406827408951007071681593124578712454779299782509742510682312446670863466898345220004342923950123312581824644468782635261509792379914676811092666793602524,
  371627233432847624222634361448715276514295646983467627922001838224257435526299952579690907655530583005440106216812515106126751199520376792024686628033954235019102178839113450308559178092153165818027851860969708740424925540811318830383978862923555594968605247733156243797556690686510181261533245545119497822078886416710528979684411050490468683355691177874199350573692464319450728958760276597663603751653216491738200,
  432265253770106374771363187548636868718672810681531363257728397391684982423067248366719413728754685524548563666839532796608617641290054025998881395893337177537388840725259851570028580581220705679084186480321542283170045653343901846740652849432528665784221195979675793800942476935899014566477616754788494537859408062925327088297381734771394061584458364419185752925047464751545677469210990110967145009027531932136186,
  404801791834653832816861212173494884351417128906226364512693602245120981419555217602896636720062081159034150870787178359867381194217751949830703575109163574250057275745084665530021904108082897443691955963483809723767854014683436958402695684162331268388134232457977507145171079650348613921392836494064816860020939109497864765001391880061590835625749859479460150302370277811247913896842918229775439570739959799471555,
  293641174677397060924435023165376739680150729931545973090647524596272531234664720215620030508481514318115513513363104979845826631621181303108839232628285983899278006368972915280298933634790045750382952838340829001285892476825058585328560282563195910550320150569672157336314885082405279125044458964725741580744518833775319626048239596275828217019995199741703915168355481510424812135397846957120005628156553773644171,
  269886612052258678851301688752111131001752938839397482536001830948783471361194665375595255734862902385915507660753251537205331232888364103064681412183691137886018187742599624661155824139788787528475181114064511237722390364802375313529508124770255347546127919543142308281040987305510241376306348681730822286083926654896375755416829986676231832907559623857754243518282893362182061373735002285246746586207025902674826,
  111245245074602567968795403608662047290250640978022613363369841992788900904129]

private def model_packet2 : ClippedChartReplay 64 195 21 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2847072936645112265745113090415019588942010910244317379470257474275150452062323063897192069947883331901883962664445858076117911888553549504713602454806202069109978800434024310585539636286480137544113615428666564779116454091591065009375202466758912 (-469917392986196370717/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3210147416486537948766270031322345134724475233014106160239797147369582637404655169382917288051176949891545883143646281941743112055775391125413291484496617351741693678625445246327759930530471086157034208585762791859976863043700854441673113157410945 (-57770975681917936317/15625000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1424992322840846737783461019927943938432043986791602855088088023393010657384427478401745998894605381807805739120546359288780479257074787156314124659003860462424816206609516341583603601317488297607791254722829574588267885134571018322622933062549760 (-5876044059856330851/1562500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1571349170707548277164379388710238042749103840895634170392987124254778102003298407981353575617090195335694960760076065572157175647502520511270170559317392525088855131312646719993024433697104154309620440683192603046676648120316775135754163534594304 (-466355892348209175897/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159451946683959971677484539451146531901021207817176271558898686646676122080387582495266626948837037677130958644218142057212900553417067264129345235456143736747404877942484944217686998016411744512803715978565235021067455098227233129391537935778048 (-932368051350944793189/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1667770222222874244991202031225169357394630091513930620686196059878577192230199877258059018570900344608271991951520047713721214488017882844170180163329058423701506813423039223061301829248971970023830212895636709587251662311949910636343672994431232 (-116467978886768731899/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553393156878714020145433797999454922710444662555899559435629209957332694698260216917791820026312372316724294890783002304604035966010765802004152374322140262432445775012839498449033958478908568430101367623911827031242904141341370977543243758993664 (-468810033102646828821/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911132395020200524116757124384410383021843906373646421112524935240170727155690777061179002256643268932347531423852119420169209198911748137041394937615865315748420414686218563115897033308480940994006465312817159655275261408225985425898895375761664 (-116400078101358091941/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1849419672323965644842963321440866293668358058076141723264758860018968886194783874432908897337199477330735244302294852866894410131956760259558643744099149411616576640611718080224464542073425219755221450503298957666844568068280139723674427482878208 (-938875537532078584257/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 581776185438620113247648682872107717177772022263220318234093815794608141259813388146244545149580142461507548608475463313670049268171561626005123229976450893245399613923358730132581051472259651233603197824706293776842870501904462335434903148994816 (-937527745744939557141/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1907239510146555354369259455846579872667227754856052922934495120094024591074667150638709191119231205190980462636523614641098092395186093582945719483182599957502983199424931108412064012589907224311467887076998043845055896890633252304439358607229194 (-373839270218915330127/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2754900608482375148639454733037368920640406614178846525731903405903955577797830693813016877559955802184788085658524082693129072058496106257507903265792604463785980427689915101119716623912502651147353431471325277170373776517672830826698791203463434 (-1858163610499192295277/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3162225907479450858438706841993956082098011394596136035965798008805998323166300516863332124549124327404325624779641715822476751556266538437637334652062669531559475607967048381814027973039204326578002340718228713782820318502772967715932737139278090 (-234857641267981200117/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2294023756260762286077585226645205768563021050071265801509156269387891199250567440904817179235480160368685770340874105262299336103214574640224274867840866261184463577886803026774184577159093774788114223771571693502744881487144644847506914578178314 (-233853368723996661021/62500000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2040800334128834511642392007294804517823150664428808819394319021007351042071264157989745770544698840667048960064952268908080218129144233331336642053229885249010294000928233690633411188833592526433081456713974216940703249212484547151909554036310287 (-228791027424537482241/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2888604742681098593919772915170641460208187786269058623406289014351083728108751787185976896637998850008875873497004647486335917680016436182973880825239903035107697375519344596999785562362557220301079897760483055691569328994765009287070522471477378 (-922274388078747877761/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1873438120780512578083781950389162883924776226741279928332564007406122988424204714443420389353857622637660501849673582861884387093242455039797497968338613241918000585756876643496722542758299124331056164236916184954912784387385313652009227475427458 (-941448902335941998511/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2342424138101242438888890513127529242223146217391714115560511288687748557039259257652414252904256858303820435720268596109343497399379194219267627241100631334766878796052950742671631217937550703463763256578476515275114856973578986314108079633244427 (-466370956662491612631/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2705118541119994018897279573072510724974119190263203193243098726441763543245442193199699780358421954853336858976980794234148566479069797662140175576971634947259107594258766565310707924152534354940318752706613663789411610864374588216139495991030027 (-117298894075717015107/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2713859735009009259563252265927051087753407403993185845430958556730025336304747005848812695750527586340621590473798505191566285452290042105088216296259347339493081232115367287000427033221705057533075579101073113181333371867826114241653467058786575 (-186434476918698012843/50000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268327535463954439064470735436480639822924793086056129824466422407579809632051520927041197961110652031451098601087453607083749260933793843152019200967140166189109956887084093196736464146788272195386752711435260612696590917782199669154255365636368 (-14704501364444582283/3906250000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2968191037320187323392479090702127672822979905877862868478032742923304088234208030771447299324839509209966854411361789340998844115004553026977272042343782693382069790248445776635903422907826964668187712096567670522329560473838193122299955579355408 (-187920333019167661767/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2548757145051629247149389607526866464130127922326928969187698810505714229655296567732447896712613789413900755874932195661412612543667434917221723932534176940850038083802709526384869801680502919493571740702326455643400766498366726919038850773713153 (-470460771618970900317/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2196706403789773342173510399403619110968013757652143179935494652818797383032005197584130587672684800252012800983468630788452193041951576810306957757237752263278078793233220038131049807264290574688242929441541188261897585182471175454640423098142993 (-375714710309679784527/100000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2609094679261258172137535756964270582129104116879933799490810985004865599625112192404244203143721542361605573971593430302759361889750215032923830087105890846561289792373011732275346454289923591185357508414241660763914938898682389094354151876223232 (-376303151269519905273/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2917623707070609541761102997721307133922641272812024825562968199270771528620141055809574716814927298098934718712337075437504333778797195575364156059773774767708933156497212012487041284318108406922309082522117960731012589636601230243319221314494594 (-462505490985413391/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3155531611692810114736172892214490885629076583815729392792426103195783652739236613094844778676601224997247436002682061453516676916976660759287456953881621294094212531789119086799627356663349590098578882288777016931701893373316754079566200223727887 (-1826074801897496871/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2593587768899762620022670879497668666928557435872961728607592785614507388276329993061707092904776837909311695091465135600110514560175335079470005444794331730501039265707765366225582562441593534453604120277759478856940074509402710609314617287934208 (-465657664150058483817/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1358884976579991532499537318212124701490129777586755814372909377432563530825079740233213939070686909375305447635887976840440589528151411542191187168395019088280481197093457046537646799996771495123109550348273801691559300381597818748675881131352320 (-939422660108362078407/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2834380605594507737769881696761765197744312026215390600820932649878711398377143447547439076833052345110748105641529489255276274517941410453629203218749326706659081340577135842391620225413874069003628003226600193777822381101716111460211732995014912 (-9286507688040928419/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136617669868670394811456041252316902343444693803180284941745289871149175023550799226801015937755116872061871255798351204674840975813620030846921576312062379819511918147264695918128123148880278079377695965248115642406628510326077187241140799045888 (-233155689685999611753/62500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2414729768434498935961597973105927720392601421890552670352910646767603516529517205586402491823237884948075604290929460177431969732993541689057200760911065557998549981829916255501155746885480417836765324133630380209782885741711644211741587356860546 (-46973586398944127397/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2582980729128385059097774223130628823450337886603924507831498530869359805734907620007280240178763061243024426582917937018585860089014784833346914572267422685706715571972760248792691985114634058259198556233273058278871493380629483904252686660030594 (-234741130783432458303/62500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2804319321152026285586708402282732433097199112169503882517277064134189234985385091223080504152791706171735597202032931755847689423585569586058636656580907435534479497682117534226908384017097611434024305789951531010330501564698934161943436669649154 (-235331843550255318237/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549965904996108076893566632691456232640232522110654264436845855294601745346353920646117911612469503442769861769410191304339376690814693407777612370232551087273696295511835776819644852979762522094629815355108971729235087825086210679129551078764810 (-94011406923629067387/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3153463641622950620067306649819541679900638568965454195520850191412299087765046810686144475292037336105786224972103211543961738673184465321338535209392416824856176453174779470463001557525454884620734892451527272726042501467700113085550906763542795 (-908013980098554411/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081265793491737786264422465835217858239458700842318849224139863659307993178209186980383306291250350980177565903096419502655395303892963062730351668732154724325245209398330236994470717890108691078231896460082523744187281974355978707874246253510923 (-47056303544593528473/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2501338524148664827680933798640021853323924877601063632645439380625311769482309240072114364146677353280098130553073186742121319777916469101468871521495682834756927454875521508029849185993398139955842537120230532011362943926928073492082786617012352 (-469874558877238437/125000000000000000:ℚ) true))))))))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤195) (j : Fin n) :
    Fin 195 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough195 : ∀ j : Fin 3,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h195 : j.val<195
  · let offset : Fin 3 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough195 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2847072936645112265745113090415019588942010910244317379470257474275150452062323063897192069947883331901883962664445858076117911888553549504713602454806202069109978800434024310585539636286480137544113615428666564779116454091591065009375202466758912 (-469917392986196370717/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3210147416486537948766270031322345134724475233014106160239797147369582637404655169382917288051176949891545883143646281941743112055775391125413291484496617351741693678625445246327759930530471086157034208585762791859976863043700854441673113157410945 (-57770975681917936317/15625000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1424992322840846737783461019927943938432043986791602855088088023393010657384427478401745998894605381807805739120546359288780479257074787156314124659003860462424816206609516341583603601317488297607791254722829574588267885134571018322622933062549760 (-5876044059856330851/1562500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1571349170707548277164379388710238042749103840895634170392987124254778102003298407981353575617090195335694960760076065572157175647502520511270170559317392525088855131312646719993024433697104154309620440683192603046676648120316775135754163534594304 (-466355892348209175897/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159451946683959971677484539451146531901021207817176271558898686646676122080387582495266626948837037677130958644218142057212900553417067264129345235456143736747404877942484944217686998016411744512803715978565235021067455098227233129391537935778048 (-932368051350944793189/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1667770222222874244991202031225169357394630091513930620686196059878577192230199877258059018570900344608271991951520047713721214488017882844170180163329058423701506813423039223061301829248971970023830212895636709587251662311949910636343672994431232 (-116467978886768731899/31250000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553393156878714020145433797999454922710444662555899559435629209957332694698260216917791820026312372316724294890783002304604035966010765802004152374322140262432445775012839498449033958478908568430101367623911827031242904141341370977543243758993664 (-468810033102646828821/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911132395020200524116757124384410383021843906373646421112524935240170727155690777061179002256643268932347531423852119420169209198911748137041394937615865315748420414686218563115897033308480940994006465312817159655275261408225985425898895375761664 (-116400078101358091941/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1849419672323965644842963321440866293668358058076141723264758860018968886194783874432908897337199477330735244302294852866894410131956760259558643744099149411616576640611718080224464542073425219755221450503298957666844568068280139723674427482878208 (-938875537532078584257/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 581776185438620113247648682872107717177772022263220318234093815794608141259813388146244545149580142461507548608475463313670049268171561626005123229976450893245399613923358730132581051472259651233603197824706293776842870501904462335434903148994816 (-937527745744939557141/250000000000000000000:ℚ) true))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 true packedTree1_packet2 packedTree2_packet2

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree2OK_packet2⟩

private def packedTree4_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1907239510146555354369259455846579872667227754856052922934495120094024591074667150638709191119231205190980462636523614641098092395186093582945719483182599957502983199424931108412064012589907224311467887076998043845055896890633252304439358607229194 (-373839270218915330127/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2754900608482375148639454733037368920640406614178846525731903405903955577797830693813016877559955802184788085658524082693129072058496106257507903265792604463785980427689915101119716623912502651147353431471325277170373776517672830826698791203463434 (-1858163610499192295277/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3162225907479450858438706841993956082098011394596136035965798008805998323166300516863332124549124327404325624779641715822476751556266538437637334652062669531559475607967048381814027973039204326578002340718228713782820318502772967715932737139278090 (-234857641267981200117/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2294023756260762286077585226645205768563021050071265801509156269387891199250567440904817179235480160368685770340874105262299336103214574640224274867840866261184463577886803026774184577159093774788114223771571693502744881487144644847506914578178314 (-233853368723996661021/62500000000000000000:ℚ) true))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 false packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 false packedTree0_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 195 21 4 :=
  .leaf (decodeClippedLeaf 16 2040800334128834511642392007294804517823150664428808819394319021007351042071264157989745770544698840667048960064952268908080218129144233331336642053229885249010294000928233690633411188833592526433081456713974216940703249212484547151909554036310287 (-228791027424537482241/62500000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 195 21 4 :=
  .leaf (decodeClippedLeaf 16 2888604742681098593919772915170641460208187786269058623406289014351083728108751787185976896637998850008875873497004647486335917680016436182973880825239903035107697375519344596999785562362557220301079897760483055691569328994765009287070522471477378 (-922274388078747877761/250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1873438120780512578083781950389162883924776226741279928332564007406122988424204714443420389353857622637660501849673582861884387093242455039797497968338613241918000585756876643496722542758299124331056164236916184954912784387385313652009227475427458 (-941448902335941998511/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2342424138101242438888890513127529242223146217391714115560511288687748557039259257652414252904256858303820435720268596109343497399379194219267627241100631334766878796052950742671631217937550703463763256578476515275114856973578986314108079633244427 (-466370956662491612631/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2705118541119994018897279573072510724974119190263203193243098726441763543245442193199699780358421954853336858976980794234148566479069797662140175576971634947259107594258766565310707924152534354940318752706613663789411610864374588216139495991030027 (-117298894075717015107/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2713859735009009259563252265927051087753407403993185845430958556730025336304747005848812695750527586340621590473798505191566285452290042105088216296259347339493081232115367287000427033221705057533075579101073113181333371867826114241653467058786575 (-186434476918698012843/50000000000000000000:ℚ) true))

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 true packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 false packedTree7_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 true packedTree6_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 195 21 4 :=
  .leaf (decodeClippedLeaf 16 3268327535463954439064470735436480639822924793086056129824466422407579809632051520927041197961110652031451098601087453607083749260933793843152019200967140166189109956887084093196736464146788272195386752711435260612696590917782199669154255365636368 (-14704501364444582283/3906250000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2968191037320187323392479090702127672822979905877862868478032742923304088234208030771447299324839509209966854411361789340998844115004553026977272042343782693382069790248445776635903422907826964668187712096567670522329560473838193122299955579355408 (-187920333019167661767/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2548757145051629247149389607526866464130127922326928969187698810505714229655296567732447896712613789413900755874932195661412612543667434917221723932534176940850038083802709526384869801680502919493571740702326455643400766498366726919038850773713153 (-470460771618970900317/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2196706403789773342173510399403619110968013757652143179935494652818797383032005197584130587672684800252012800983468630788452193041951576810306957757237752263278078793233220038131049807264290574688242929441541188261897585182471175454640423098142993 (-375714710309679784527/100000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2609094679261258172137535756964270582129104116879933799490810985004865599625112192404244203143721542361605573971593430302759361889750215032923830087105890846561289792373011732275346454289923591185357508414241660763914938898682389094354151876223232 (-376303151269519905273/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2917623707070609541761102997721307133922641272812024825562968199270771528620141055809574716814927298098934718712337075437504333778797195575364156059773774767708933156497212012487041284318108406922309082522117960731012589636601230243319221314494594 (-462505490985413391/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3155531611692810114736172892214490885629076583815729392792426103195783652739236613094844778676601224997247436002682061453516676916976660759287456953881621294094212531789119086799627356663349590098578882288777016931701893373316754079566200223727887 (-1826074801897496871/500000000000000000:ℚ) true))

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2593587768899762620022670879497668666928557435872961728607592785614507388276329993061707092904776837909311695091465135600110514560175335079470005444794331730501039265707765366225582562441593534453604120277759478856940074509402710609314617287934208 (-465657664150058483817/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1358884976579991532499537318212124701490129777586755814372909377432563530825079740233213939070686909375305447635887976840440589528151411542191187168395019088280481197093457046537646799996771495123109550348273801691559300381597818748675881131352320 (-939422660108362078407/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2834380605594507737769881696761765197744312026215390600820932649878711398377143447547439076833052345110748105641529489255276274517941410453629203218749326706659081340577135842391620225413874069003628003226600193777822381101716111460211732995014912 (-9286507688040928419/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136617669868670394811456041252316902343444693803180284941745289871149175023550799226801015937755116872061871255798351204674840975813620030846921576312062379819511918147264695918128123148880278079377695965248115642406628510326077187241140799045888 (-233155689685999611753/62500000000000000000:ℚ) true)))

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2414729768434498935961597973105927720392601421890552670352910646767603516529517205586402491823237884948075604290929460177431969732993541689057200760911065557998549981829916255501155746885480417836765324133630380209782885741711644211741587356860546 (-46973586398944127397/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2582980729128385059097774223130628823450337886603924507831498530869359805734907620007280240178763061243024426582917937018585860089014784833346914572267422685706715571972760248792691985114634058259198556233273058278871493380629483904252686660030594 (-234741130783432458303/62500000000000000000:ℚ) true))

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 true packedTree16_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet2⟩

private def packedTree19_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2804319321152026285586708402282732433097199112169503882517277064134189234985385091223080504152791706171735597202032931755847689423585569586058636656580907435534479497682117534226908384017097611434024305789951531010330501564698934161943436669649154 (-235331843550255318237/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549965904996108076893566632691456232640232522110654264436845855294601745346353920646117911612469503442769861769410191304339376690814693407777612370232551087273696295511835776819644852979762522094629815355108971729235087825086210679129551078764810 (-94011406923629067387/25000000000000000000:ℚ) true))

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3153463641622950620067306649819541679900638568965454195520850191412299087765046810686144475292037336105786224972103211543961738673184465321338535209392416824856176453174779470463001557525454884620734892451527272726042501467700113085550906763542795 (-908013980098554411/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081265793491737786264422465835217858239458700842318849224139863659307993178209186980383306291250350980177565903096419502655395303892963062730351668732154724325245209398330236994470717890108691078231896460082523744187281974355978707874246253510923 (-47056303544593528473/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2501338524148664827680933798640021853323924877601063632645439380625311769482309240072114364146677353280098130553073186742121319777916469101468871521495682834756927454875521508029849185993398139955842537120230532011362943926928073492082786617012352 (-469874558877238437/125000000000000000:ℚ) true))

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 true packedTree19_packet2 packedTree20_packet2

private theorem packedTree21OK_packet2 : packedTree21_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet2,packedTree20OK_packet2⟩

private def packedTree22_packet2 : ClippedChartTree 195 21 4 :=
  .split 0 false packedTree18_packet2 packedTree21_packet2

private theorem packedTree22OK_packet2 : packedTree22_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree21OK_packet2⟩

private def packedTree23_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 true packedTree15_packet2 packedTree22_packet2

private theorem packedTree23OK_packet2 : packedTree23_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree22OK_packet2⟩

private def packedTree24_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 true packedTree14_packet2 packedTree23_packet2

private theorem packedTree24OK_packet2 : packedTree24_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet2,packedTree23OK_packet2⟩

private def packedTree25_packet2 : ClippedChartTree 195 21 4 :=
  .split 2 false packedTree13_packet2 packedTree24_packet2

private theorem packedTree25OK_packet2 : packedTree25_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree24OK_packet2⟩

private def packedTree26_packet2 : ClippedChartTree 195 21 4 :=
  .split 1 false packedTree12_packet2 packedTree25_packet2

private theorem packedTree26OK_packet2 : packedTree26_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree25OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet2=packedTree26_packet2 from rfl]
  exact packedTree26OK_packet2

private theorem numeric310Collision98S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Collision98S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision98S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_98 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 98).1 (representativePattern 98).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 98 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision98S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet1 : Array ℕ := #[655805309097560841354785669073220993339013223603826903409604412222559323171822172305902039125198217966268908753460086393563497527379782480649623858637774844049060304633151702626103969078775074604286579636921858292242163143391571175482030707005498297899737810785731714060391158404926937220318108366802768806287238094944870061908214897275514075687383828828825586395151057934607360105194596475481706121724287960680244,
  10900203622431226284404953066011726258350374334273618435819854363926926803350111393405516418749973248949484789794468617745124198845463809112578762226714398419419424715121235113301738548917424371507547666610909543634483207311776718384638798105665203855118267702137288170446322000244181417425714693146086570717277406847053346098053612756075588234588231045921545661123006405793015246530884950210097100290548885616134,
  144842660947638805593102111636968702619954385479399782945116784955882646184266672484005936471094315070129288353439526271959676501475382358573855650475593671808527527407142295507107449385887947612756815539503379638224778706864621438902884312400718737058028117307483397695494668094739605571895660844204048321044525607014593057211427078319700242091757416121792084883744444031136885823216786943803144269962784331673062,
  649124494026596265475360980065787521828283772318284883630720046566469859273119139778601921501547492980809365967928013908510849377698078782667299037376208909609000277183733713266096883146929067292005048043757229122234332111556853477736619815165145031570265135805070645057835032562532604287163000989115534939724262835142209436595975736790508210389231644149715421557141972240101116900879004390510408913767683583134040,
  15833039828558824682897861346387236839041785939216798021588413983880175805165473153629825744266454942386654745051583167671846270947105042413736822598192927904427977345605913744962682696253945242910749017959782604835993897296464747096812219673587657124404150824568186721939568645893006231788528072594824721601787583685947295348753605104225702831479296602448367649011636111802128349064956510820424912899405302286005,
  654592175506604777061692179660999332480754154260423534221225079714631162007909898321522793106242558306656427495590179717521282519951032729638938522384230902240031124901094227835628620418283841901774110508615884587630639066014455969885856568336014954771558838364705752405470925266814698595597997909379379658759683386542501938962880249605580321498062716318018278292440202263572783304411065603156996510141209233878811,
  655709952541889510355462570423700947323717179104431415005722567398230806447407294450102463800703485651535182001602473896668947097641026495224584207699821934984358735073670417557245254432828006059370187854410697250861544092485315586999666703096669099159826807814022601823811015818604668470628926352376167989093426074750985339484839317402413470822508778528891483535553296720288488308995978664120094821986627755849584,
  687405984922531347817280258018730058183163168677096363538327309295639703460778656907929666279113567985296216147525494725221176780173942399269927986290572194929984716245854464641485020786796905190230349607668921670842201717611203988242396580546559309453104461172094392822116227136761687210202639656791264582188029235588420079371546269725678654089737470096985035372578746359729152655663355117334803962865044668209958,
  756655472046670919083929903554452214513082712093313515239275341365423439839385397375257507804228730076687907073866328039178627490148785366474195808091414711555987654586143962667120993707334316444665299926019866078857656782976161954826089113350594279544035589149958239750737225915542047057938308999876014946962799778878093659693412161351543511212094614349209004044950603035496792362051568471147576049698984981262537,
  29413259391931090008269196634049504174551458287987611521390575046998454679885306022448609432078853196571231956342420946394902903102796514976919933469928542702493003575350094710293885834579544933427565160762476403636831029538800436181458755038745914755222323246614335515851967087907751020733745441974985062875346042324177254239457875898774673430465236588486301799690674590199051881704363824377206627853382240709360,
  11175933083199069459375642066982570956524392116407987349776431258405907886618566863953911259447159711532709661198722133172802996093629387404363068421307321267350750706102402283934268220060200355288784766016013079765425015962453007587780750121746868095468118092998293743706012824440891438614964771179842496791646005021853101731801161263960909329649081978244541132813827616230981805516407537]

private def model_packet1 : ClippedChartReplay 64 175 28 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2886509006582389954132095611960529840186494986552720612871973818878816868570652102955779380401462744033951595619993220263400341942987948793523319384711223441368988122597303319445873639971053652648683776066190760325802492110779821779870332872876288 (-187980570409713574323/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2855626488440477424901362628542345790029816953025521653160118945348863198453053185153213958762085363669088777852376082410006380867984532669253104708446234922886136810142280646811285470181399875979571081307135901189154232638565911950135786317435010 (-187779356158436439/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2889989658022490405250080980994263997650333436790500897306581918168316197900605197981855751919986782885811938334431786802122364016653077677960028358392764768422319532203523841860679832004541537016011974713928337385051627361140256060284596486308101 (-373361041430474557593/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2739391379943986360212672120141162909872829720872711959367235883546870068592505778283116714101010451621381473876625883595760436725933050669963077151215637563640668760856780091093390015753621996099127679466649924577686846896367560251819255535567110 (-46739984284539104289/12500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3165867763377852614524639418981484074654559080973051141799491256944074528793500826851056568909558444391062845992803649001026523076793006444823495312375015296841431185650634766177454245001784664919254773270263585922846393409211408342347568015683713 (-45579282200925520569/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838933010120036822484753670713665495289109661415503710952828332064575682552250510429808099041459374110375933103184098338175532690569849800640249328685209740004269582001344105762533099741658879301040205688585190996405953193499478775485030371066118 (-470369060265295169589/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227007386792349367753354418966442523599492346501855025468020584454130052743282851193268458613003513939615378427175263415851569298498916795333235884657852454948819380850278226270469616804206063534287261851844254260406436905071160387853340243320961 (-1858380604279459587/500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3175389531706416382550895676940423738975121308327319391183283850137288461109444824135514950775473906161623953590482935852289201917807624295836275057047667431506948551958280287384466004888192369192599429009084582474421512113994314144756817983438976 (-1828654711876219971/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838037360337657742761097413827233664637570863061592630612813695226960406351133078395018386519130449795084734835780457274219262255438965905227613540072794887637231293007554672253814483505944165582969178535948480105639232318824095764373525185331464 (-94065391632355569/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224493675585810687437469210922775017370514987313113731846269133498249846316205595693381492140159495672071777165452725181083878071784050195355753413848480407410871271578960063929683703540098639195828262602941665578660254076415834706513645554397312 (-1856933015085551313/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 11 2573518961920106061819337214970414396521369601813144254482204210590341697282912357026800486566680223939664195611552695679129981261471998299533369161427095318284296159498 (-187637689766725215297/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3062630829000211960302600040384144652978753367413792974510076178181774710610916745960209317417768884248433409799490627422687577691665306138196125214323671853126149308424209045248318526162097543505659313671772146563217135510490307697698446405173515 (-940630596009770960301/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3044380551638213489899949729434040350081747195996808784446792186067365546227392746216859063047047125471062404901688888268196914332977709593964204064524451399045246420904727005499814091195509759149918820997694161687080685377215062387095945539911946 (-46957792297097116233/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 2428287571554263636521961372072854713313771852670451329821284644319441529305976631875636039434864596793893613511308972428778185679501485786620478097781380519179675664651 (-938873470583069172081/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2890078373870764956680238860354927255048944038450585546566033867457266502447375550709349853811645968314489658685644998346396952166772015258822952742108617310635975871000221801644316534588270894988743386046925926742745546876669131645219038887313676 (-467811287655781972539/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2926290641158264693510742780464826039174106338890069706075021399048499763889030307713692973829984554590394065280870175002322237757070318896394364980598227737242096258565288517735752485726304537035980208053890215841481415720757498575019213865382018 (-932524977020346417/250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2918180095571784098928863604281798936598915452513966011633127826775284536231378449287955773802450290611142721646645298934535051928645384186839007419642314947695730215614069235643793761096983337729291318603629211069775183244168576877827390969614466 (-233028007740843142737/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896762485307237038505640099693136272564893088497133079763200844269116430227186358748227582952902672126164453100719311909747256617545576174719257289287798975936974192586485666461986299129826421220009971673872880485209673817125027260744528167657602 (-1877868004371126389049/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889890158744625096810075492431677220440900278168412271236807820077774423612328793277439397908046492095741965748502772811004033870818574673972076728001668368005730296425758744831340724408005281245115156807562900052547824309855123231524791825494282 (-468546914120866210527/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919493642321198470705334668593304348218546025383176908729004210419394835370453855416403463078501454157664837157876892512428180045660351409432680680702167301617416513428158722334922280497112098047254699054921190241891982989156558686879763067207947 (-1864353865640755401/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2939027278039143420747930677803856142682332426051525279891084423127845291105579529159080097566528229030531856193147361782956333264770197759273805421281796082445719829856813677543950264441946962684685637575757216448139667922629315764294693844582669 (-932460671947096896207/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905208984214637270582092128676859529516455847219847151665994677462312378106008651756278530611851392095662951330171078364604308197252519526232231361812461039739768379466946915254379228126453040237975698684679530848366182702529209034832397340512385 (-75174818504084862483/20000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2628647615755354581634931283616533259604391018884925186093905359081176237140303324816249596948990920665117121297938395308836431879444064369801283584415343765941085654696564623218041694648135079028188434316804632057322535509275847439898479448457489 (-1882863057670074965667/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2751204027981147125997516264116477783521910482853206888593194342631114290271970020422051572010051128119192018531556721538652874184642042564233624660362676668494680139352617203930799120106633773076380130803786661129347299597061952749406255549677836 (-1857757122732668913/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 585505153315405648581385804258352193393413410457636792784976158804919933376193550961183347694722880596103733016673087890028173168196796708090831557225925153072733203320729081802640183756218529463906625120775543779868304080780836993 (-934344086347028551587/250000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2937673514827681643634852392619412034861948465728820443452461523711232484503642198184539933506372535637953160085921143831563821999113566719560662812807762091816573099807101509387460989904498686129770333733757765905412615176999441413316373384859778 (-1873378110422967747/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2745035593692106551526504581299749865920135210295906548173867095393440863213528904534440463647854527515548318580904767919411018302387017654263307068984082568477924473636803244009400274548144004692099728631081573576711082014522030980091186311909506 (-921907256917329195339/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3262533473719615871284423828767554127841906554579007509320113230988896617363271521256960833154255594918730583152747145961876964807439870827744319158662331091048976420420487005504419581839611105565203102220641594829736054856873713348496899701837954 (-234854938691070924921/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2594173043447837131732193383329442853604741357489964151070867695353077136840403199319794106076028924949720190550149975722852917990839620094031798567296567994385492091182790675247542265540693927796358303894576170926519713010369384870832022746988821 (-940332155526746405511/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638279849119895341458789113921388949070250398549356450288722909997617029049392990990011745411594437147890558541113456027299621230936282082443052326462320951186624886320618659869517509609174103479478388130409837023709953409960862727257919226413186 (-932957883220609413/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2982196680697823798448811141879599217117136733150941708823204551204260582907840725989768755192805096769028405782642536078403900866542398569834367597045941223339997789761597296598637980298104153830732703924296713894877645053896095836306341956837505 (-1869105611459811725937/500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2892171375041680299008667444860175251110560194314409332274180486605538617393942271605334289413912834658704456347709735443029858132957396172848818115089791393272483157867533857718404642896148948080712971498854270070055363241415497702310257357463681 (-18626387340761082249/5000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2739925498318833766490832047903384553841432528193237834955405488425978993787046861516472660449093265905633624806793458704905327909054451232975157249245226587936500639112204193279159930351332843205411107861622453585966013144604031008715790282068244 (-1842268291185376626441/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3262442048990477433005298007944395820825838069101423478706157301050583709281667550305981814847967831201114284383676802069941191545510485050778668471204193951376356888122464867654489960970389908112244587600922787822926876797999362253336287506845827 (-11742417944176593561/3125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2589147861070857572562753761763467748190140394801159908260089761668916664576081089469104620237248041928807866056385300327754681260513586014848897825590945867156051393799957015850062043638233440774353643906719744197053442818054167637154713147564300 (-469734686859819221541/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2700123104338648993381012601742632352625348038375291958618706025443710531134879323537512714245882798837637526135223891612559078619922208705571784773765585088023701307111361692617057178930120214839893894490248081158078365459476690407075903478005889 (-58715952509408974887/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2804565204184238472943426313915663870507510197054563067283824524322765087982565077506297742182515600117157632199903771761777883874658375912525850847307444796507192575431183217873955593455057500853018140470012464400228531812511870509087729493618968 (-1842126068644943944587/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 13 22401897678489281850999159969671543158750892459471451939104504623355310852373238269523387117727943430983573589956748549379313553339575321015719659983170229565416456825086582925952560427444043677335835 (-934689649283078241549/250000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤175) (j : Fin n) :
    Fin 175 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough175 : ∀ j : Fin 47,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h175 : j.val<175
  · let offset : Fin 47 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough175 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2886509006582389954132095611960529840186494986552720612871973818878816868570652102955779380401462744033951595619993220263400341942987948793523319384711223441368988122597303319445873639971053652648683776066190760325802492110779821779870332872876288 (-187980570409713574323/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2855626488440477424901362628542345790029816953025521653160118945348863198453053185153213958762085363669088777852376082410006380867984532669253104708446234922886136810142280646811285470181399875979571081307135901189154232638565911950135786317435010 (-187779356158436439/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2889989658022490405250080980994263997650333436790500897306581918168316197900605197981855751919986782885811938334431786802122364016653077677960028358392764768422319532203523841860679832004541537016011974713928337385051627361140256060284596486308101 (-373361041430474557593/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2739391379943986360212672120141162909872829720872711959367235883546870068592505778283116714101010451621381473876625883595760436725933050669963077151215637563640668760856780091093390015753621996099127679466649924577686846896367560251819255535567110 (-46739984284539104289/12500000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3165867763377852614524639418981484074654559080973051141799491256944074528793500826851056568909558444391062845992803649001026523076793006444823495312375015296841431185650634766177454245001784664919254773270263585922846393409211408342347568015683713 (-45579282200925520569/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838933010120036822484753670713665495289109661415503710952828332064575682552250510429808099041459374110375933103184098338175532690569849800640249328685209740004269582001344105762533099741658879301040205688585190996405953193499478775485030371066118 (-470369060265295169589/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227007386792349367753354418966442523599492346501855025468020584454130052743282851193268458613003513939615378427175263415851569298498916795333235884657852454948819380850278226270469616804206063534287261851844254260406436905071160387853340243320961 (-1858380604279459587/500000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3175389531706416382550895676940423738975121308327319391183283850137288461109444824135514950775473906161623953590482935852289201917807624295836275057047667431506948551958280287384466004888192369192599429009084582474421512113994314144756817983438976 (-1828654711876219971/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838037360337657742761097413827233664637570863061592630612813695226960406351133078395018386519130449795084734835780457274219262255438965905227613540072794887637231293007554672253814483505944165582969178535948480105639232318824095764373525185331464 (-94065391632355569/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224493675585810687437469210922775017370514987313113731846269133498249846316205595693381492140159495672071777165452725181083878071784050195355753413848480407410871271578960063929683703540098639195828262602941665578660254076415834706513645554397312 (-1856933015085551313/500000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 11 2573518961920106061819337214970414396521369601813144254482204210590341697282912357026800486566680223939664195611552695679129981261471998299533369161427095318284296159498 (-187637689766725215297/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3062630829000211960302600040384144652978753367413792974510076178181774710610916745960209317417768884248433409799490627422687577691665306138196125214323671853126149308424209045248318526162097543505659313671772146563217135510490307697698446405173515 (-940630596009770960301/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3044380551638213489899949729434040350081747195996808784446792186067365546227392746216859063047047125471062404901688888268196914332977709593964204064524451399045246420904727005499814091195509759149918820997694161687080685377215062387095945539911946 (-46957792297097116233/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 2428287571554263636521961372072854713313771852670451329821284644319441529305976631875636039434864596793893613511308972428778185679501485786620478097781380519179675664651 (-938873470583069172081/250000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2890078373870764956680238860354927255048944038450585546566033867457266502447375550709349853811645968314489658685644998346396952166772015258822952742108617310635975871000221801644316534588270894988743386046925926742745546876669131645219038887313676 (-467811287655781972539/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2926290641158264693510742780464826039174106338890069706075021399048499763889030307713692973829984554590394065280870175002322237757070318896394364980598227737242096258565288517735752485726304537035980208053890215841481415720757498575019213865382018 (-932524977020346417/250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2918180095571784098928863604281798936598915452513966011633127826775284536231378449287955773802450290611142721646645298934535051928645384186839007419642314947695730215614069235643793761096983337729291318603629211069775183244168576877827390969614466 (-233028007740843142737/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896762485307237038505640099693136272564893088497133079763200844269116430227186358748227582952902672126164453100719311909747256617545576174719257289287798975936974192586485666461986299129826421220009971673872880485209673817125027260744528167657602 (-1877868004371126389049/500000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889890158744625096810075492431677220440900278168412271236807820077774423612328793277439397908046492095741965748502772811004033870818574673972076728001668368005730296425758744831340724408005281245115156807562900052547824309855123231524791825494282 (-468546914120866210527/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919493642321198470705334668593304348218546025383176908729004210419394835370453855416403463078501454157664837157876892512428180045660351409432680680702167301617416513428158722334922280497112098047254699054921190241891982989156558686879763067207947 (-1864353865640755401/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2939027278039143420747930677803856142682332426051525279891084423127845291105579529159080097566528229030531856193147361782956333264770197759273805421281796082445719829856813677543950264441946962684685637575757216448139667922629315764294693844582669 (-932460671947096896207/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905208984214637270582092128676859529516455847219847151665994677462312378106008651756278530611851392095662951330171078364604308197252519526232231361812461039739768379466946915254379228126453040237975698684679530848366182702529209034832397340512385 (-75174818504084862483/20000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2628647615755354581634931283616533259604391018884925186093905359081176237140303324816249596948990920665117121297938395308836431879444064369801283584415343765941085654696564623218041694648135079028188434316804632057322535509275847439898479448457489 (-1882863057670074965667/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2751204027981147125997516264116477783521910482853206888593194342631114290271970020422051572010051128119192018531556721538652874184642042564233624660362676668494680139352617203930799120106633773076380130803786661129347299597061952749406255549677836 (-1857757122732668913/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 585505153315405648581385804258352193393413410457636792784976158804919933376193550961183347694722880596103733016673087890028173168196796708090831557225925153072733203320729081802640183756218529463906625120775543779868304080780836993 (-934344086347028551587/250000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 true packedTree6_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false packedTree3_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 false packedTree2_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 175 28 4 :=
  .leaf (decodeClippedLeaf 16 2937673514827681643634852392619412034861948465728820443452461523711232484503642198184539933506372535637953160085921143831563821999113566719560662812807762091816573099807101509387460989904498686129770333733757765905412615176999441413316373384859778 (-1873378110422967747/500000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 175 28 4 :=
  .leaf (decodeClippedLeaf 16 2745035593692106551526504581299749865920135210295906548173867095393440863213528904534440463647854527515548318580904767919411018302387017654263307068984082568477924473636803244009400274548144004692099728631081573576711082014522030980091186311909506 (-921907256917329195339/250000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3262533473719615871284423828767554127841906554579007509320113230988896617363271521256960833154255594918730583152747145961876964807439870827744319158662331091048976420420487005504419581839611105565203102220641594829736054856873713348496899701837954 (-234854938691070924921/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2594173043447837131732193383329442853604741357489964151070867695353077136840403199319794106076028924949720190550149975722852917990839620094031798567296567994385492091182790675247542265540693927796358303894576170926519713010369384870832022746988821 (-940332155526746405511/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638279849119895341458789113921388949070250398549356450288722909997617029049392990990011745411594437147890558541113456027299621230936282082443052326462320951186624886320618659869517509609174103479478388130409837023709953409960862727257919226413186 (-932957883220609413/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2982196680697823798448811141879599217117136733150941708823204551204260582907840725989768755192805096769028405782642536078403900866542398569834367597045941223339997789761597296598637980298104153830732703924296713894877645053896095836306341956837505 (-1869105611459811725937/500000000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 false packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false packedTree13_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 true packedTree12_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 175 28 4 :=
  .leaf (decodeClippedLeaf 16 2892171375041680299008667444860175251110560194314409332274180486605538617393942271605334289413912834658704456347709735443029858132957396172848818115089791393272483157867533857718404642896148948080712971498854270070055363241415497702310257357463681 (-18626387340761082249/5000000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 175 28 4 :=
  .leaf (decodeClippedLeaf 16 2739925498318833766490832047903384553841432528193237834955405488425978993787046861516472660449093265905633624806793458704905327909054451232975157249245226587936500639112204193279159930351332843205411107861622453585966013144604031008715790282068244 (-1842268291185376626441/500000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3262442048990477433005298007944395820825838069101423478706157301050583709281667550305981814847967831201114284383676802069941191545510485050778668471204193951376356888122464867654489960970389908112244587600922787822926876797999362253336287506845827 (-11742417944176593561/3125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2589147861070857572562753761763467748190140394801159908260089761668916664576081089469104620237248041928807866056385300327754681260513586014848897825590945867156051393799957015850062043638233440774353643906719744197053442818054167637154713147564300 (-469734686859819221541/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2700123104338648993381012601742632352625348038375291958618706025443710531134879323537512714245882798837637526135223891612559078619922208705571784773765585088023701307111361692617057178930120214839893894490248081158078365459476690407075903478005889 (-58715952509408974887/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2804565204184238472943426313915663870507510197054563067283824524322765087982565077506297742182515600117157632199903771761777883874658375912525850847307444796507192575431183217873955593455057500853018140470012464400228531812511870509087729493618968 (-1842126068644943944587/500000000000000000000:ℚ) true))

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 false packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 175 28 4 :=
  .leaf (decodeClippedLeaf 13 22401897678489281850999159969671543158750892459471451939104504623355310852373238269523387117727943430983573589956748549379313553339575321015719659983170229565416456825086582925952560427444043677335835 (-934689649283078241549/250000000000000000000:ℚ) true)

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 175 28 4 :=
  .split 0 false packedTree19_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 175 28 4 :=
  .split 1 true packedTree18_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree25OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree26_packet1 from rfl]
  exact packedTree26OK_packet1

private theorem numeric310Collision32S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision32S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision32S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_32 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 32).1 (representativePattern 32).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 32 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision32S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]]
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
      (representativePattern 137).1 (representativePattern 137).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 98).1 (representativePattern 98).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 32).1 (representativePattern 32).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_137, @HlawkaSchatten.MiddlePrimal.exclude_collision310_98, @HlawkaSchatten.MiddlePrimal.exclude_collision310_32⟩

#print axioms solution
