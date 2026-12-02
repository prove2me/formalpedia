-- Prove2me | solution 1 for Hlawka310.collision_cases_52_259
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:25:03.903338+00:00
-- url     : https://prove2.me/submissions/f22399e0-f087-4349-937d-88e50fc85566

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

private def supportWords_packet1 : Array ℕ := #[724534086138970967183030685703407633730785234499851347021735166729258871829073979485921005657808861954694754725832360668041310337732282936551027587724206645868691986518638211650954053489592799976721477283072526956671106654084942357912428608813840756659182884766826908646739724436188172541860687444746234878129402294748687567004202282927768374452923223827312696228572975363423900445345571169779086408524990195926292,
  627185721030194581717719040550046777313466259872014725140173019835804662168671822391430487777889526993975677643820564242586162065724690566694836344031833738074517184831791833102527991457863356674089981476081576721770473314332927771644395329572831681980577405423354893993091152781385357660007395285255089003911871671655311070615860428451860845531662339580415209307396451762066556836255762865012953683531155072297046,
  630667038987703025226960203060253496636527408414569666353895118105690092675292716102399716543214258512562793535154841783604654759068674464045238556123014065118821331060980673121948660788714515885089443003227073106773593829523968469289436367532862574376096179116505944457827812230707161981867194279479703386911893546013466352854466628552923283555452218451981974768264360280760325515928847426971619658091929125807248,
  510196940024954346862332571549027972817694203378761445784875135541358070923794769749517012521877120825105444247857872487625980024663013988868375091508757286342035237365099901107072477356086984504846521398743711794995939959579527605563126321421772110728742173066211067902879869979804619537510243718836433815176220441144255961706700079836227205025145684140321610831038923851253878980318434093672775218588391613785772,
  681655423561329340216965292350553363809998862552324770947770517266562870235138066470741396408384207527362947526128364700056514801281461357790255762904906598642394224599190152878792590676362001722546022620647057944946189308546626126460838823146685483049631129087677278207068017550274251984064704220734689764074636019024654681211960227504552052468476876295809166899180747011633669769647790665292805763251776854508895,
  331237344919207661791407388709298462738449295217366714674599834067049133823328454236480581126212625002245294947746780144584539245088539311236729792269238905091104108911457064706455175627818183635112991820838050581245411547020986106226925718508479453511380799093470314731560910154030889048261834231468371408844083416088730808659651783469939041263224331461791238009053973488114344139404844122977066741362070143589756,
  644703777295006988592607925118732520153504612016689974612465991829990437838165147202576301318465053468427104416622544489907593545413707670780073749093519676085737413110012912385105670750666594300471761053289034141922103879226804823083521093713777011168089132382508080512622830787755817831348029417235686866800829685371340641157043405559912193237910327253429607835389030209355594257115901500445612511581871727681184,
  600718402133955501998345836983094839871107917299055869376757113276283499251755364502165813979524563411656869844212911580468145437237439424949085652566289176663242214845621046807258874978092703210974760436686356951290262903633125195029420851388434839826889060581476109368071631328384024811401515636081284382650797658911588604915826840907411911033911909236995065419262880042831552090059537084258639765321510928993658,
  348957837533633159225560371544315884758767217750259988276310416624654252936577354084909648517669960949824919131642114748297346055973556727723088032435581600955444852660311853643628634909738772661039808769053444659033358898599452992061789707347945567081920474206642750506184756643230791254337769555651170054061952625043377513136128245064604613787081723919855825213385064513692664486109320352373748792922709590579567,
  614608949611408630977578710081557509797873084672490929367530317043377992385869481977735393744507207115101169053767794869390495265390551871281077977566142204941691946075476825230270061802999283530440053769518385313358956912369000487925556200346285506319771584939734564485149982253188450668152887356129372180706638910410364036654752513873906052603922219682453196659414060513475995017036173020862708580050905818352846,
  610057609779187614149400972442546759763939731476458143312104102093595722705701662678811338813505648198059521171189675896770432767002855113475502694394656372355450005810128449344482671411772566711276139839747539694230977392639535735424865294821602948099096699836691189449991061635549841831720449083190784956909717201414981626232894380268877675874871323671787744459265339179285867629762088036525593438735546318632168,
  208300271528236936973644551527064761866332954109660945317421082850124985986089273307728807094980900672852636627367312096800483209100720297058144903405259606420976532117528171296179346006324104209350056128383664621537141757605117212978832077622800940014114070697993640453349370315398264249612653174404005851598157780430818703237135669678807801427859972440571418630722810140863848298080813833752040377776350414814661,
  438674059066068245893699116221771117013103115922442540477178491039993601739536112073753115858586241261140286237495120277759284235204789666380989173203766017599544468830604831960367522799886383112768295507441609045569398438089614992437796235545584662892220802179261606439043575403679859562015804898514493192111838715056042998961904484178407212968862012327395933687963534844303323805711942023007804586717627736579637,
  217284118099424913918392273152773283169156960903682233099080382615519580090158192778824235320538760536630623412304308145074142008555694686551640599751231338389666670710944530934299737690211673843752856313289835810665468102802596588552546780674610333207921194980201632900448514233971043191069279193749683615920835672063892604832582515196241369059073348493811609299280026562239967510152634150247337913721793505951572,
  695066981879904773442019265534338495647063735634380812036265895341573027787486656701777771664757838282717534730907138508800989773816444540006750756805607499376757256209138059712795647755957102786889951782179714139305182367661494018083616178129705790090114957447763330030341261267181477958173051861185429750179605026068021359640856910936858825822516777932820577194941215871949110304025963642158309651803465706271877,
  587783448816826721661791744502418988631564497976016637963157486060725056531196709871846478391702963028610514926782389935015892347157859638236036988712857491721575952494414471783945985089557269427909719942870128216733565459982216220781013067505973923136977445011433628189220980262829798971660679893029104346979818686185475041980796296176345320288748514465338823416087345304557049478240691307358379577471825978987072,
  273308437876140898436781530426184729244857080528457610505520745629315190104017]

private def model_packet1 : ClippedChartReplay 64 259 27 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 350660408877317405728936579064916707413567643471614292308444762128258801743997258930250514222603025963323117244475605740759349702577671313574720946676121242922676781311249179201907350643522026569876536480743844731420752877173955755765164075286784 (-1878989770402296101481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3156096621728270926726831635516786588297102784272091537456365313569761574737406408329111142064338912523671488508338706142245590083492966539764848321962022837063211635064321263852739906530739061978108473747649105258466189839475934349708736720961666 (-1822431533622663243/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3178960227388292165129609130009146312745130186322215779202886577696974443388694305904331159072079946199370514807547576305683254949107524567592764551407227522987006530360447129367076796295135115758639921214411460160194470468360466643700843673292930 (-1855310604599786302761/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 183599792947425821338926063380210771178368909780250443103669081626696156768801933163305274026321412399925154314481077959449529474800884381973480751165985364615332454136182526668574118612926804723574497577469009846718495312270865020256533939650816 (-1882315556964826561023/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2783533948052827979997128194551201065783277641430672082784690018345786076147957744659311151400513148849530522719824382471213926076040770840771063109266975604272078865346374846441758910888961076599924026152494859149507740285574324195868141349392514 (-115199345645473897731/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 940339284671437836525754217820821655700706931163176993883188250690800298128144550390580219610786327743588253351371638385321799567640265243843333072365009147244504359224697001186919651534460291286035727124255994571322383965739710548993972964708481 (-373430958593289300393/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3055737586751702596774865621983300101553669870433123109568415829447015031654360742487306435560190075888610110601980856330749873504663099153585074284763572104124966031165883594012871980670762156568545416614765565931169148013512555749648985079595138 (-879874565532583092561/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 578456113330467438401743344509685042385472026797344867756481889108479631449319710205565106246388947524005937568219334874690815453120907891235211386706504869121529923321624691331779913424395231067520086454414021133465351066525338250588868672049282 (-232243845400148657601/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 656277962791049394761964515817336874085305428119613259013488774290721843671197715329184773158175201312865506751859041512730094650143239820036529666370042823932536418152712293234364450638929423686343126730510386229745472330292056923335820765462793 (-94063341269191655487/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973213927567204990221857844800311918479281814986239223553405747758726903795185144982073245369288185443097105991251838150332853909482046428004408595154311644945139855923640562649194766168214463094740982224639236094944887080694440934775982086496385 (-342445021676485389/100000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1530587832901736105160347548961361983702905739508344305004874633261478898358759283743791743095339745867141516542637420644182164050096694189096302240164787294701795287045814955524968590288152232342940146104308162632861002328095534878290136873316482 (-933261180439145381763/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1629954818402894140217559585847200895698029055559630896988357346248834494321599486295431834865545442054953330301559066854248096180874334391060059216496568758338977076999166999909694869330853959814868685841562739713453988682177064646423364536979586 (-187543100257840997649/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955925809152776484317744225079426026100322192151222302451636825480864088394620577403481719079679895971421349096477433017703698296252404329725039544361351829489755185709672400516128128714145293470793930710848858672843391591421390901641366787276930 (-937084280295358128279/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1476591814840157828724782935233225960520255770336621346661745570769964193051221641924037371844558057480140137180263867287796121533159701781342325244702062808671274545959696712082783243857667422523460201124503140654423238715583701239166525545283851 (-466979999607583320201/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2894486087692487216731402506624536509897927277645391670839543618701141700672140550244391197887537482775609768048432165328193164363740144504443206515621745565944734237063648144622131551905131387758738642664390938559429113053235894029475597641805953 (-233232329715388601043/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2917006316656146548939233729080714776219355973075424028507944763807162719532927194040149071564317307503388556574655475140751073102635243249488027334554552812564899471531397037872244120052999952620362142108104564696996351629238096545196753213145218 (-928927754833346175897/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3251706467612746085306066294659859241742911070691519294806089065817825392126858275537013011762343938369109058058892173218598374060208638307243137377556724062018071941499397097539147355414849738104564887029149751537628487846135306000006298016178306 (-936302184636083398671/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3143728913583436556737841915151474530329875936958476739514021552451884658666295348328010800728387125616573187596979201230419895341014587131840295038146169255309004352186544050265703875084326391323021539172792302097444692726615436707662490060296322 (-905210955574524819087/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1818969585336797355139282954054027632086879205492554789070732465664349896405250920366589192616368365076031117523979513516141970625910461978645066730543937016442276795577834269987562253142798878984194575928360230348049424468166674002126018620018818 (-1872898976725182146463/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 949525750852367484223600439161280314438344712930834952025673340253511714611070666923935225778269733281388539755993175435563566940588173355349834787211007761024191046332259634406293249394153407383866298604515195379191333018080455247445832523042946 (-940446139773215549793/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946020109055693831909985291261029239446585724686005603190413634880358850424187951948459113792909320203970238808094679162698508077940543006992870808538254984841037792769846480367979860582320204780097114891670988602530252846387773905072827570028674 (-234372034750787284587/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1763065681645611770528237032274093388849365045441152742506054559474763887015630937343765730664896169581323021680094058717247744954036800553446108566760512389282087983057799351317188587680550657826843202992085974574113670341823219381303018484355202 (-233711869469200630197/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1726421478095063745676286519106675719092084185958612232127854025342074080147947441064867175323865875182411760579307847513374010300585949372971110939224798720454096458308087778751313261267837795055601151243839965993486894522718408283183822102024321 (-937600897368307220769/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1987191529749128078421557765575638193618206092639499367404140177426948436719345436764992697800971154920130769266738036259544605664459823388558699102580902752301657034269711140817664250694814575318383683636365968110018429726750700221610252933456002 (-919468852313030971551/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1830605166334447210658805254900685123539400852018659067849129281321063764572070780290275001150284560620176532797997218348997542584299022672684979000317664325245897716942687356000244672076549958012435951919020045044492864753226881308157071840936202 (-1880725844717685250251/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 931811623525863259764960050639140821441019952578825987933556935284896704854049157596951918424913939138225614438436882595205131831924868514599477304326025437022622075084574773066376339327594654968174167326150067107726778212728821433662321473712258 (-117355366975528609713/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1999527877388583625952591442277712292711829399731374106203970176651575646652206315616809978030288124481603200381086648725293122434972940098873876641682186208330839372398514502902560108791488335146467956807127002713380224340792828158747157308948610 (-93855833179559108841/25000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1235417182225268089240113751745570527355725199861120736022609233923090484138782669833793571932605695433186123028150263073749381666853275850197923960252913910408946816743007961700831641140596243623077647466116238165537754768996737946101614775271697 (-1879009550145543922371/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2115403225668875191212405583505131382941482425006233608328900298280422161586740814392137547806482292151225320545162875633273881718762584260674546384067243586602533115494585932968619181862555626406698744901941976925613388231796780153755798937677953 (-375750775856787683697/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2010764315209789965784145208384016521441332304353376035774012887885332695794937241498140353506297592729998253810027905509525048553054290348977041401040120983217206604938341223172398733948058006604910317325477365552442081356766750695132816326144130 (-231592878823592747421/62500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1029469383343037215710711063397774716473988289837520754558156792314240837740929325114137119203257750322046129368628368458074769511492628383763736810485545175001905850596594959813405905844977097890314279600345685997294801786274965184970423504564354 (-1880044042394277046293/500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1371629114977107878922526581830398127510476047527939252616621122453566788235944678888596756072667867215575840242141298732786264361224118262883026997980724463797141854013337033092731237320777873814206746692647175624706519265780143927860138832158977 (-937634557961154887361/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3202365374798602504994018941461648613198325777671153228457549644059406249870984579015296159719157169609452690772300549236996708740631452874119173635387355531803926479887732251542495457778525454158718141255725211111731998859415143411388122516308098 (-1844189672396712441/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2597485978696791602133599516803732459765248258489093894077403944031369088487689883324197404803559053883384915817114818503259633052633413828110387039353298136766453155073040474236128405093376582167489940562313652192985736978266684123598852926144642 (-116177060273401407/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3105375093644933094359943741947137012038586110045733667285711763750108450964127432780301196401602024853501821424964174439614176072324207385476981005297595919969836912024889542517062342957803699544007328217702431075454045653968796417062555984846978 (-447083644865469567/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2023275594040382876373882609829145490697014450478579681444915855774585731340126601192969425925030297719150414647546685525441584693700487564821197476946800614681756916075882108338252581599296140466181840442721825475144673391551285871400076910518402 (-11740094101989766713/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3060822729164714577862797237255990343933566085132820178072585609425308358326751313378865052652936866828826001827284235589433135483836024675972359692395018461082258330173018692029690275037130296018620757965040622375117981433999886276935403393155202 (-1762677592175149413/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 946120609466332959901569633787269531908666277985926553082002961716109307088320191224989205013010041974510217114731569271953260330455744711189137532240307118769971175658871200533230942203148344161653946718966812703986845955956959050916354035183746 (-116578434418033674201/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905610445567972421117160188407378319642898242503641748868700092498107459197779682929845199200507213560352245874286856807945085966739888039183829791237021721172584574614211085674018146547623116050652608634546366112140717310795376973113950081884290 (-935066166660805524117/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2444111566578111713752312314875695955190338100763804963144120590567589643841851539134595925042492487948059321739396113793029968165073479507640006359177437466594274636465058873741021128055712679374008306960945508783473629124112678865400634884681858 (-933267574503769773/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211475862080701738371458822604104359262304572207042083811700537456301006977387326326689827145697681144472241963047915448118100016722006332120523505407881876034545611805604262884618425882658612177405421945457109806579407327905655971637341778067586 (-36988725995192499/10000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 781860168894280967500219664224776768381458738194881100477618133588147917915745607349440278086442477276521905475202330447395884431006670874306136458408158316151236223937274125227485412419659967024535392161728757953474513732639620391158107117133954 (-1871699018507350070199/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312628126957300353001320779558423339852413458221044934321638534014946537241545231216831850067151447588961287809754537994430656189705304570039786656290950573269038238196661951650500656424663640583737634261402695347350183589671837491447031334600834 (-9396209742295293027/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1693543087789346967820820676762041634469257910717001502184915853654164974869123279718342305660933084820655642749355474239205001969361102780193238413369654352709641002372008400650334398440284367376269573266721799208731908322047488394286921195720834 (-3746319845937160839/1000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3210393612081927357897170499971412070744427765883642243719163057031624070871445811454246786177926706241535390657467538683319966954471893296727899056486534582399368095350554646510611392782469438908680005729913357997450674570718058958098439280484482 (-1874532391419151897821/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 238479531296811961589690510877755141128052301987440338212743500094123327908829340740121136960863304589259719521523279746727763492650332955216788054769795268994906886970192319934160834183516943008273221696125900378169948826616960093367414812475674 (-929883998886084049041/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1185199662264102338030218317572147695259755110576116478412710407245054851349127718786114656612224620808746484602005081525484418619673413907117145868705824426271973683054400778629877162770855935696884592402759941291187274697785332860905966016430348 (-234403469495689446303/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1044207205961721695653488419589197700498069057043621226348018986966037270028432481008345439563838790233046930974592537871663117409271910210639645539422253870416642698632975215360808592044635655074453766748084866904780324322091031469574797029863554 (-2936634510022283091/781250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3167179825452178762284729711017534512784271835884757404199720568018709737448423222159509555416193243203779282163274713388662305719401695714556419100906210322581281132182360730123110901996402670212844244221352559057218281323721171494483910944182402 (-940191275072982585237/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3248139236172743794413857982381354073487264296332687150713243894057922080445010093978441674195303285897651196591497516611995907458129940277820207971628387739012502479050511159242255923435647477527759102352941527595579179238858735061504658364031106 (-233818759739649305631/62500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3138492933390811706709062467714925925992545203882209405095917453739700005087343528355694961259917662624039635367782378055945041942004323481860017926376387928284928837019018799179422841222306773341927431708052406511091264985657956428390346081071234 (-903703307992234308471/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3191616196922692164008236064628764962721985423229867431317074266062531664044866425060990138536474147729745772518699265814098388330786100875516904269923783476536160519803031222646756233911036960501101480815292370534484566626903121408397706154492034 (-45949984599068211897/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1773677540099294376882570188195184861159756420479681878099171396193978962663389205082825820319327389421065735644958524892581365478585693535977325137460471445609257467007074697511344854574770421216306630295584198490316451756469851344648508524101896 (-117586214954299892841/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2526286691773834253195600171988550439406487215592734847056415642044886752663409264252594772676395113461915320749982567154339801149101000417222776187858533127241099214313984290076029741323253412927641719603838075060441800672895031825372395738812545 (-456698026363350143187/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2386342025380013058377877213500143490734788878083981871954264690450217280227270870909693067725039502078122308434282751111968118681024782775147435173652210753193554903689233856156314001331429201870320344141384083701134495728806651634116377970503809 (-5154513650449174359/1562500000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤259) (j : Fin n) :
    Fin 259 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough259 : ∀ j : Fin 3,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet1 offset
    rwa [atIndex] at valid
  by_cases h259 : j.val<259
  · let offset : Fin 3 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough259 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 350660408877317405728936579064916707413567643471614292308444762128258801743997258930250514222603025963323117244475605740759349702577671313574720946676121242922676781311249179201907350643522026569876536480743844731420752877173955755765164075286784 (-1878989770402296101481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3156096621728270926726831635516786588297102784272091537456365313569761574737406408329111142064338912523671488508338706142245590083492966539764848321962022837063211635064321263852739906530739061978108473747649105258466189839475934349708736720961666 (-1822431533622663243/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3178960227388292165129609130009146312745130186322215779202886577696974443388694305904331159072079946199370514807547576305683254949107524567592764551407227522987006530360447129367076796295135115758639921214411460160194470468360466643700843673292930 (-1855310604599786302761/500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 183599792947425821338926063380210771178368909780250443103669081626696156768801933163305274026321412399925154314481077959449529474800884381973480751165985364615332454136182526668574118612926804723574497577469009846718495312270865020256533939650816 (-1882315556964826561023/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2783533948052827979997128194551201065783277641430672082784690018345786076147957744659311151400513148849530522719824382471213926076040770840771063109266975604272078865346374846441758910888961076599924026152494859149507740285574324195868141349392514 (-115199345645473897731/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 940339284671437836525754217820821655700706931163176993883188250690800298128144550390580219610786327743588253351371638385321799567640265243843333072365009147244504359224697001186919651534460291286035727124255994571322383965739710548993972964708481 (-373430958593289300393/100000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3055737586751702596774865621983300101553669870433123109568415829447015031654360742487306435560190075888610110601980856330749873504663099153585074284763572104124966031165883594012871980670762156568545416614765565931169148013512555749648985079595138 (-879874565532583092561/250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 578456113330467438401743344509685042385472026797344867756481889108479631449319710205565106246388947524005937568219334874690815453120907891235211386706504869121529923321624691331779913424395231067520086454414021133465351066525338250588868672049282 (-232243845400148657601/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 656277962791049394761964515817336874085305428119613259013488774290721843671197715329184773158175201312865506751859041512730094650143239820036529666370042823932536418152712293234364450638929423686343126730510386229745472330292056923335820765462793 (-94063341269191655487/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973213927567204990221857844800311918479281814986239223553405747758726903795185144982073245369288185443097105991251838150332853909482046428004408595154311644945139855923640562649194766168214463094740982224639236094944887080694440934775982086496385 (-342445021676485389/100000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1530587832901736105160347548961361983702905739508344305004874633261478898358759283743791743095339745867141516542637420644182164050096694189096302240164787294701795287045814955524968590288152232342940146104308162632861002328095534878290136873316482 (-933261180439145381763/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1629954818402894140217559585847200895698029055559630896988357346248834494321599486295431834865545442054953330301559066854248096180874334391060059216496568758338977076999166999909694869330853959814868685841562739713453988682177064646423364536979586 (-187543100257840997649/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955925809152776484317744225079426026100322192151222302451636825480864088394620577403481719079679895971421349096477433017703698296252404329725039544361351829489755185709672400516128128714145293470793930710848858672843391591421390901641366787276930 (-937084280295358128279/250000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1476591814840157828724782935233225960520255770336621346661745570769964193051221641924037371844558057480140137180263867287796121533159701781342325244702062808671274545959696712082783243857667422523460201124503140654423238715583701239166525545283851 (-466979999607583320201/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2894486087692487216731402506624536509897927277645391670839543618701141700672140550244391197887537482775609768048432165328193164363740144504443206515621745565944734237063648144622131551905131387758738642664390938559429113053235894029475597641805953 (-233232329715388601043/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2917006316656146548939233729080714776219355973075424028507944763807162719532927194040149071564317307503388556574655475140751073102635243249488027334554552812564899471531397037872244120052999952620362142108104564696996351629238096545196753213145218 (-928927754833346175897/250000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3251706467612746085306066294659859241742911070691519294806089065817825392126858275537013011762343938369109058058892173218598374060208638307243137377556724062018071941499397097539147355414849738104564887029149751537628487846135306000006298016178306 (-936302184636083398671/250000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3143728913583436556737841915151474530329875936958476739514021552451884658666295348328010800728387125616573187596979201230419895341014587131840295038146169255309004352186544050265703875084326391323021539172792302097444692726615436707662490060296322 (-905210955574524819087/250000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1818969585336797355139282954054027632086879205492554789070732465664349896405250920366589192616368365076031117523979513516141970625910461978645066730543937016442276795577834269987562253142798878984194575928360230348049424468166674002126018620018818 (-1872898976725182146463/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 949525750852367484223600439161280314438344712930834952025673340253511714611070666923935225778269733281388539755993175435563566940588173355349834787211007761024191046332259634406293249394153407383866298604515195379191333018080455247445832523042946 (-940446139773215549793/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946020109055693831909985291261029239446585724686005603190413634880358850424187951948459113792909320203970238808094679162698508077940543006992870808538254984841037792769846480367979860582320204780097114891670988602530252846387773905072827570028674 (-234372034750787284587/62500000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1763065681645611770528237032274093388849365045441152742506054559474763887015630937343765730664896169581323021680094058717247744954036800553446108566760512389282087983057799351317188587680550657826843202992085974574113670341823219381303018484355202 (-233711869469200630197/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1726421478095063745676286519106675719092084185958612232127854025342074080147947441064867175323865875182411760579307847513374010300585949372971110939224798720454096458308087778751313261267837795055601151243839965993486894522718408283183822102024321 (-937600897368307220769/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1987191529749128078421557765575638193618206092639499367404140177426948436719345436764992697800971154920130769266738036259544605664459823388558699102580902752301657034269711140817664250694814575318383683636365968110018429726750700221610252933456002 (-919468852313030971551/250000000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1830605166334447210658805254900685123539400852018659067849129281321063764572070780290275001150284560620176532797997218348997542584299022672684979000317664325245897716942687356000244672076549958012435951919020045044492864753226881308157071840936202 (-1880725844717685250251/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 931811623525863259764960050639140821441019952578825987933556935284896704854049157596951918424913939138225614438436882595205131831924868514599477304326025437022622075084574773066376339327594654968174167326150067107726778212728821433662321473712258 (-117355366975528609713/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1999527877388583625952591442277712292711829399731374106203970176651575646652206315616809978030288124481603200381086648725293122434972940098873876641682186208330839372398514502902560108791488335146467956807127002713380224340792828158747157308948610 (-93855833179559108841/25000000000000000000:ℚ) true)))

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1235417182225268089240113751745570527355725199861120736022609233923090484138782669833793571932605695433186123028150263073749381666853275850197923960252913910408946816743007961700831641140596243623077647466116238165537754768996737946101614775271697 (-1879009550145543922371/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2115403225668875191212405583505131382941482425006233608328900298280422161586740814392137547806482292151225320545162875633273881718762584260674546384067243586602533115494585932968619181862555626406698744901941976925613388231796780153755798937677953 (-375750775856787683697/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2010764315209789965784145208384016521441332304353376035774012887885332695794937241498140353506297592729998253810027905509525048553054290348977041401040120983217206604938341223172398733948058006604910317325477365552442081356766750695132816326144130 (-231592878823592747421/62500000000000000000:ℚ) true))

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true packedTree17_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 true packedTree16_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 1029469383343037215710711063397774716473988289837520754558156792314240837740929325114137119203257750322046129368628368458074769511492628383763736810485545175001905850596594959813405905844977097890314279600345685997294801786274965184970423504564354 (-1880044042394277046293/500000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 false packedTree13_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 false packedTree6_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1371629114977107878922526581830398127510476047527939252616621122453566788235944678888596756072667867215575840242141298732786264361224118262883026997980724463797141854013337033092731237320777873814206746692647175624706519265780143927860138832158977 (-937634557961154887361/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3202365374798602504994018941461648613198325777671153228457549644059406249870984579015296159719157169609452690772300549236996708740631452874119173635387355531803926479887732251542495457778525454158718141255725211111731998859415143411388122516308098 (-1844189672396712441/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2597485978696791602133599516803732459765248258489093894077403944031369088487689883324197404803559053883384915817114818503259633052633413828110387039353298136766453155073040474236128405093376582167489940562313652192985736978266684123598852926144642 (-116177060273401407/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3105375093644933094359943741947137012038586110045733667285711763750108450964127432780301196401602024853501821424964174439614176072324207385476981005297595919969836912024889542517062342957803699544007328217702431075454045653968796417062555984846978 (-447083644865469567/125000000000000000:ℚ) true))

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 2023275594040382876373882609829145490697014450478579681444915855774585731340126601192969425925030297719150414647546685525441584693700487564821197476946800614681756916075882108338252581599296140466181840442721825475144673391551285871400076910518402 (-11740094101989766713/3125000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 false packedTree25_packet1 packedTree26_packet1

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree26OK_packet1⟩

private def packedTree28_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3060822729164714577862797237255990343933566085132820178072585609425308358326751313378865052652936866828826001827284235589433135483836024675972359692395018461082258330173018692029690275037130296018620757965040622375117981433999886276935403393155202 (-1762677592175149413/500000000000000000:ℚ) true)

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree27_packet1 packedTree28_packet1

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree28OK_packet1⟩

private def packedTree30_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 946120609466332959901569633787269531908666277985926553082002961716109307088320191224989205013010041974510217114731569271953260330455744711189137532240307118769971175658871200533230942203148344161653946718966812703986845955956959050916354035183746 (-116578434418033674201/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905610445567972421117160188407378319642898242503641748868700092498107459197779682929845199200507213560352245874286856807945085966739888039183829791237021721172584574614211085674018146547623116050652608634546366112140717310795376973113950081884290 (-935066166660805524117/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2444111566578111713752312314875695955190338100763804963144120590567589643841851539134595925042492487948059321739396113793029968165073479507640006359177437466594274636465058873741021128055712679374008306960945508783473629124112678865400634884681858 (-933267574503769773/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211475862080701738371458822604104359262304572207042083811700537456301006977387326326689827145697681144472241963047915448118100016722006332120523505407881876034545611805604262884618425882658612177405421945457109806579407327905655971637341778067586 (-36988725995192499/10000000000000000:ℚ) true))

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 781860168894280967500219664224776768381458738194881100477618133588147917915745607349440278086442477276521905475202330447395884431006670874306136458408158316151236223937274125227485412419659967024535392161728757953474513732639620391158107117133954 (-1871699018507350070199/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312628126957300353001320779558423339852413458221044934321638534014946537241545231216831850067151447588961287809754537994430656189705304570039786656290950573269038238196661951650500656424663640583737634261402695347350183589671837491447031334600834 (-9396209742295293027/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1693543087789346967820820676762041634469257910717001502184915853654164974869123279718342305660933084820655642749355474239205001969361102780193238413369654352709641002372008400650334398440284367376269573266721799208731908322047488394286921195720834 (-3746319845937160839/1000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3210393612081927357897170499971412070744427765883642243719163057031624070871445811454246786177926706241535390657467538683319966954471893296727899056486534582399368095350554646510611392782469438908680005729913357997450674570718058958098439280484482 (-1874532391419151897821/500000000000000000000:ℚ) true))

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 238479531296811961589690510877755141128052301987440338212743500094123327908829340740121136960863304589259719521523279746727763492650332955216788054769795268994906886970192319934160834183516943008273221696125900378169948826616960093367414812475674 (-929883998886084049041/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1185199662264102338030218317572147695259755110576116478412710407245054851349127718786114656612224620808746484602005081525484418619673413907117145868705824426271973683054400778629877162770855935696884592402759941291187274697785332860905966016430348 (-234403469495689446303/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1044207205961721695653488419589197700498069057043621226348018986966037270028432481008345439563838790233046930974592537871663117409271910210639645539422253870416642698632975215360808592044635655074453766748084866904780324322091031469574797029863554 (-2936634510022283091/781250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3167179825452178762284729711017534512784271835884757404199720568018709737448423222159509555416193243203779282163274713388662305719401695714556419100906210322581281132182360730123110901996402670212844244221352559057218281323721171494483910944182402 (-940191275072982585237/250000000000000000000:ℚ) true))

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3248139236172743794413857982381354073487264296332687150713243894057922080445010093978441674195303285897651196591497516611995907458129940277820207971628387739012502479050511159242255923435647477527759102352941527595579179238858735061504658364031106 (-233818759739649305631/62500000000000000000:ℚ) true)

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree32_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 true packedTree31_packet1 packedTree34_packet1

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet1,packedTree34OK_packet1⟩

private def packedTree36_packet1 : ClippedChartTree 259 27 4 :=
  .split 2 false packedTree30_packet1 packedTree35_packet1

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree35OK_packet1⟩

private def packedTree37_packet1 : ClippedChartTree 259 27 4 :=
  .leaf (decodeClippedLeaf 16 3138492933390811706709062467714925925992545203882209405095917453739700005087343528355694961259917662624039635367782378055945041942004323481860017926376387928284928837019018799179422841222306773341927431708052406511091264985657956428390346081071234 (-903703307992234308471/250000000000000000000:ℚ) true)

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true packedTree36_packet1 packedTree37_packet1

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet1,packedTree37OK_packet1⟩

private def packedTree39_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 false packedTree29_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 false packedTree24_packet1 packedTree39_packet1

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree39OK_packet1⟩

private def packedTree41_packet1 : ClippedChartTree 259 27 4 :=
  .split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3191616196922692164008236064628764962721985423229867431317074266062531664044866425060990138536474147729745772518699265814098388330786100875516904269923783476536160519803031222646756233911036960501101480815292370534484566626903121408397706154492034 (-45949984599068211897/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1773677540099294376882570188195184861159756420479681878099171396193978962663389205082825820319327389421065735644958524892581365478585693535977325137460471445609257467007074697511344854574770421216306630295584198490316451756469851344648508524101896 (-117586214954299892841/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2526286691773834253195600171988550439406487215592734847056415642044886752663409264252594772676395113461915320749982567154339801149101000417222776187858533127241099214313984290076029741323253412927641719603838075060441800672895031825372395738812545 (-456698026363350143187/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2386342025380013058377877213500143490734788878083981871954264690450217280227270870909693067725039502078122308434282751111968118681024782775147435173652210753193554903689233856156314001331429201870320344141384083701134495728806651634116377970503809 (-5154513650449174359/1562500000000000000:ℚ) true))

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42_packet1 : ClippedChartTree 259 27 4 :=
  .split 0 true packedTree40_packet1 packedTree41_packet1

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet1,packedTree41OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree42_packet1 from rfl]
  exact packedTree42OK_packet1

private theorem numeric310Collision52S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision52S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision52S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_52 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 52).1 (representativePattern 52).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 52 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision52S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]]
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

private def supportWords_packet0 : Array ℕ := #[1182508082691965084355706186473239752833257871918183064247935948251749724708121297237616814063090025269453563617365467345899696749668239994309390800024546501186655964962260170656692458123776698101001292408761903665212796966576162307165928506230086374712187219475943683394987604638532127126701695693203120236492485132147600456083331499543399179983806269012537520230449864746696835399650605037089616196534431539403317,
  832286728178859387462884166224171812148334320114356851345660954739261503928501406891874768537702656927019260476793531128287627471521521749801245299163859395151385497455084201411157338558501664444612418088884009834871574562214677372646456252664097132178409645059774348767022398951494226900116511709425444908914985985885090216614728243615449321700585197336440169306981343564605858584700835293597670204534784843088647,
  878116065865513364667134904235950874331596445778755488790133682906609827362868525790889275641011278668599511999413160390664698213460475171047052944810043049561513059809056432712050762290796224154327774406558736969837064971516982063217618947692915870949591939471449581466377118278130084900791296349464370883821386750972449215275680928527648481146569296451261582788462158186243566069675053878936232163166084164332548,
  644828115534590786009963874760316552782090437897233312294382632119134760266534615454834087881253864848379540153999323145077521887166518717559164769341660207839817502064941935443113992258470972230689651654650933804596870895096141813679518397649838414458484289614237436959683950597093311054886746992837284595599241082103826399431333938387990800415050411114718557046615156111716475925979505329637033777459759350732684,
  682299483875865494579752288298533673305787324735569725383726054141890313559557829522925238798270399042762302508346869420633751769032378683281058276756570040265999734517230881740975805145665125636847142059224823329589553813722360195527955760036008305842516073179537296556538655032443577373030895497269679352201943888673431434623531813370956082754728765910997919507531296922118056409074143964836224288431961840593333,
  717033168804091005802886534829318872414067651307503570171294887018854107550718272784686409036035632159827444246965897200193801784604721090442039223222931661636057913505906352075114917152508888993029716012779814758813526310841776031816384093273999728253384094276459628897832349167437372847719820894745813331956316482861717267836190060696814620567855530181179181847312893673714862593865576368533986462897270248914592,
  796259758182710580799836287418210727653148350350678808362508841657393003039652467985637878071101518664577089184687833441292044139354927408185854920900430107851543600309504485419014661487703670200148255940163187110603916545490239805115832723133772198928271527324953163491875771179335577770788297616889417079162567827718625232647596541328933700484944204549948280049258003085335479093721632182858142331569466087416305,
  631574798223222705782238618256054616537451356698049295551600305150933429349952180704104072768568943349769505657431158430407965968703834840247546522316550393990566755810375566908562313094558986833546866460228307876348870939362727393153859915625451536731710545800971250868142665486887116748758630643356598958860704533623337595963460147961013199398206672414969769870605734071304778131687115331155063209621364775896093,
  678313142362099115107644382557671572702808112150325875267387548394971683678242779893740912755133066485451343660914433677146963706014282667640204741369200587454666663418079494433313227717685772986695266509624144017295203211469131883259800851141397810731762615760153037862923425765047930941591658851239440771822122871753826666492243639784273978480377723907147724193799146226982670418734702787830227690036029743928894,
  944948002403736012405654823266956208453096057179428956641366647856234399932162164090334511289007476887673681068953283362919521757302808781070698956455467594457419106786772291585539939722259926063628714797721523743932875728879574049022389989181102674828981192453602691401390726156427457731795881573160110499898443385453202811021702463059360071088919249113432287534930364730636239088876738091678100874850264759930008,
  880075876112665283482531900894567948679222071888766498745353507226350482469010873308128698199562441682766981529428320440676498293587911185149193462791596620443189972915756820413137292312487147397227104753426854311101801265372388025234486003030790152090004163769208579821630051630870204743648781150282163277513915080272941124804822984303368545131245991163095052018251734619940180919378458226778286248391101351158412,
  845613646353551705271324813908492558725247085124762902546175571077851514533584758470127788900148880961456461846048431231137768752596372265857599606797405347354560270257302001074495980470557285736291727509046098573942225118322763095703015639925462725380948946428011388479384113284515991815369252585753861352397522260722431839981041472252244916861747871047544746130902082219421437778933083068789069205803760501087756,
  726809227737968078973111013075456322749208607216586510348037036209348526736957195549469052564040826493105346813718807385282220472281687262764708423252231223033890800297579548931905513413402027728322559920098031362319502958850074460792892999570352696101358350208095633213617074911084469820069573884893699383633776456355546825796250379872426835753164899745515507044831236866635347220360383340631155843262205659381255,
  895308736165514428660499889428940010999251600024515426135725516395258934399261349798203314198154439254987986267757220351253921475556847620972226471195714615502276438725310706429097162077837262220261693964940024108426148995759076374762039667156705323806682453744326028812059323757706664690021686667912394609371834707717025646365253743341147438320816499683398163937515114109614527795707061297385056237012153714470782,
  807543532106039597565318596438995960817555674597915895933446210562663156855166661751766030981307112908209936464672524091152468523235079829005025515505702260277384354243947771130716526006129795339058887214395944330195404928783520597246425985098715326757097227702470677668886622377343989233177713192740716177748770954071121572785855927606984482148004401283510245828110595744995405937439769467937512861134215562765453,
  718686029717742814820403121893393463163758479127984977382978147067557057063726889303935532263490545523255319418565342852061644896447225172936166177952660735592964863875182124843828152829764233665260337781317120004009322131002704610850350994255383257956442157233026557528944473871933703434111930447104330222894226787609450116272955098988045872710450896852543474964959580398483226692416775551211584175619922919760941,
  701364641736950602959676910310951881168429969750700636240669210979381876234056805236104382431977517058095003028575757884879209980063353213439420685659599080799961948444016233060394275882238723816396824558466763719911713106290309447424951274533495273223938082917358691313460062649792872368299558325415107052815112079139623786292507529153123277548257165831288262272200088427311337897966596887521002275319116175575219,
  5004367694583264527057596272589296274595180920657369899193402337697365581556365112037758602719359906463506346351589220992703924492188319223950723074071368296132982644363680674516490408724252510624448616416435805415091159850930351063954865965331244729117545548]

private def model_packet0 : ClippedChartReplay 64 282 28 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255893277409447639596028701357433775204397598291078712341281148983255602367270172840951095295368508852891271889080098743513018038891893172566044901992345122024519512016700275109878550212509893061827441515624858008850095384330200344309716468711553 (-375664510375017335667/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2771725024726854373948625656079140822717079690044309590372631080243885785169259800435704140786750113898400112208845893393089490250582723952093835676724642456775805603475495622133627903661836668413237048127216449980945937867208763278109848752783618 (-1862040842745087582447/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3065688608509383251153059532650585533239153262875488239232454113080627951073583581849745590805839679722827277792948723713040229659630260948532190701716815310782392593257929758690801390948712440055061723169150066268262843987178580501020320984666241 (-938966924146876417581/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269117538892662425527322706532288039162076024453153374943030422420632959867055404837812964928683135193497350892817527086468660296835652050171062764253370838893620240251777347481496894845169099836087468850608192574871461381119803100869372212576515 (-1882631199428707168659/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1927949711801795223672381562774964560434062338782101709825226020960672959192237127024491970015274843607765051779417119640292550736821162580756363903679733455441040770227344865587975325957739996405179737872644964303437562787580950752968470411444354 (-1873097781772772930721/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262934023430353306165970645628283481466534173053211392267671054113086353715239075929524335433759886209709281158105159965683347415753730914149301702409253662862231137745607010669657544456173128862814928522359904721321178928118917682521520423886977 (-1879070156013128174193/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2712508941147723795240207931273414773204432225920313513395181511941885008909141729111457974949307750928600268036451005784037297873663555170861524754205766720101299798915809742503841485870250084958368479159094891788441878672444569949793173928304769 (-187985306089039649847/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3013642698153176948082778295683490601028983043673402648933886258731430823121050777692951303626847237562860771137875817609160406785584049810288691127067327019507978897283602481564473062613317162352854071926738049948136857543263552737220672719061250 (-1165437185938262529/312500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3087911173141249561262744772897933253219439802352406814485614541291545771453843402482110282659869139323957995743540134247892485009627394937592182146163461865108719368697003446385762824099070890403801808295641948923988748382941941263573075487523074 (-1873512024202362756447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2788656754328613459778646861057320530121674892814580471591156144237386076671821397449732152747740942539791964907355045157964308204207136073195851353627923860922421594635251264919469279480664614860731824403707139631717282139006934203196665352847618 (-929530053418113694647/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240866932931884129035744325590421543788826528733953658725480579751745990929806595900230685400578179720016510076375476539849892268685074435412270071658010067764067341285391421553953787917948834267679915311156871327728323249027943901545704380739713 (-373272415698288962277/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2599055332359273298226779035856806053232258411118821148685801734627962070838088282997635222544496811919907547610660416537360153633910578805196502849142577370639927996886531305808315852191698396831195859991851859876323326184991791031730377845620865 (-116812772890402812633/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1329968428724660573248757542275321640243931401931175590241785676798155967613763592749949707357771252224797980691310918785475212723238633875206792111073872207483679789064439803756045870811458979867831013028959227781344604220819475770625894343672077 (-233995280729509491447/62500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268458942232758866189913819738816209827922088088190045369431113491598382088185257648309869727097725232350426114561571886881156058484129189458133116355142190622273128159535748801396665725640315592951041922155637035840866680645556300100422769528961 (-37645037129057080881/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2352921624479242509010878660942866332362643592292433732350025834522691627555418613424864450452448705568247626856393975026812913582565348585537762209092923880097321697001749955372520788051503977595104891884874835453934428352980145850528425467347211 (-939677141762523471231/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1153228147968188820010577603192405356620151598111955254437168703600696251187899278543456475757484801609550938660302836412853815911540319097598283308114906601921353170785808405578380556173288832764637522930397132392620269008539474315644894997020942 (-1870307692136289260649/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1276727693532262903820301323866333729994321133150359965156066909349398562461119006624397067829535845073440664892714572069559407332973729569625313575097387522128511401010658032466446730888638280835978112178952598979483811079267834905579428862267665 (-1875410440022424064353/500000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3050480274122278530706245958738317304670703193224745925386380588464645848317834595819625476533394607476710988665656077365449769971847745113917868179378552554616158313087808532264925925212918349701086701375549980626384580851483607195387896703357057 (-1871057105290043234169/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3037866656898300928778541285822616973203490295619457865216683727324317258409002149360364665563091108829466821719663043476527860069037924672348280463632195822136651365230395795392493665300590865318449894190235157565861469331261808677581993277603969 (-18800943878595894381/5000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3091364553444197318941423857532737047683289920246813554086672337849770264944943244740994013025481941852467515275785195259658880383669723322286343087820412887724842208870621694700054721894077085507121582782479854945239756600671709662213410927861889 (-449265507213043719/125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3129632105945974820903599674683345807971815527150086992729033975566697836336061125394145001836055379715404793705161201375846592057123827336782065706702236706210623875523905320115077023286103266519610187539725485052818005564403325350313613141950594 (-116430776873814920781/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2517163389401497414969233308674612076942456905662224161476339205842986147306920050286436641168608204403189551445092918730510741545336468118165074657805756513974017456268049504146577557399894560166325903619280680060660392779028706539778638473306242 (-234036074124861795423/62500000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2301844165078619110403081983289528415258901565395516339836210781971258283445266892976306572363960338032047218912043946301445512349248695095217706242655250805962450539434129218695193946445887728855389366258968119530706943228717302514459035563057283 (-469839036955407837333/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3164025724390769206992925940866674402548047049200751497197500394184424753473546061768823326839720821714135178870453263137888669994472398700835129318717405345150159693176061380726710307592605554609171718138314755218307926128638845569660877463781634 (-1881276945279203857977/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2706723370703013585633074829218072798495467241959362168541221797684605329475284915020252608351875667864026761495888284941067487185218450323491351397043562163529063032570805496568642020091925527820361992958639466236313545591035465949074415741837443 (-1874108958553776941409/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2227932428862704546768437683191413034624211131973555501588755812121864421771183036814495238274365555792229361529263330849517083030641758436074400974019579451851760155339505119033463416725217648411456783150461097571504317045728408683526585266831491 (-186604587497660483433/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2840949745875875668436494852309549530828709653455917832435631966625603007590165097873791509909413977166596940534700260808243584155703254135209117650327312675882912690158464880622050145404682223388249790294258973656996161624594904103359770808885379 (-185858583721148157903/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362579956869023691823006408246610266009231738807176579097949004219396155027709874347919534379864749282183851482880678314124029442185404355495110071213060093520382515361192870736491792590731818798731073311720926749755358424652008441548217658052739 (-934374577695295244349/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3181335342872966834923843362109728418904400080403340755295732614731821901841957003760752242123574673683034296258394046143850089866139082212886854196782024007291980743538632795374564956080221057125079369474918771401715451965639642583371737177366659 (-916039404907368269829/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2994118908175293082850982956822412297466006555166558941837754984808152949732496775804606460042588206869457465783639157104987562154853946142786147741056942106887332516139248391529090693749596745489511618660028807557015076733937729910259500606980360 (-37621991631216035847/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2075321921147491028612518019564892323275484158849469216033492760121471401247001597193380323155635670949656552183142542558625512960212713443830552420895707529806404781024861256349015286815752800977857792227018855795315174562154016153414802159579267 (-935298511406481701517/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072712603005243181040822437380561578640813205800697617716129261781459038689018461743661840899166028792329153820872712365323292810236962440724626465886312176741665573431276481996612802866983445978288079501791889505832849932477679175988576612569361 (-1879643685652445883573/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2094197246721778017452330746752904270678742717939444237606897700204762823878770416739606111342385050193062114334351450794530669396239612631730479107243311476423766822269310071306041074662055102406016586504593564158308770986491129340381065479291011 (-464179790211386728221/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335558557693856928618405336401835987007209601481873263625446308844801644336018494386249890424330086527297476937944167068921242641322238183151748466083410335114687816750170897053475313992058313123185170121659086815833710245545231596250224615923843 (-932164072369313337087/250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3203287305934742191630172408087955675439126939813930951241021434809174145508956128064779528619199698925912752737323906775081251011079873517133858784732216017793672570149955443128659709706363441975944621125181488510927616168631056607127702199943297 (-57647518955352537897/15625000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3183602285451625886763647523635352568419614565059456094402013423941305723577094580435821685905790948637955973846619357666720976945017398413300275201042482616587826197190580783681749391328064908528087127648075936820816585959397451579710457010528385 (-233800923209082892101/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2528883466644538611860911682561426479304104073511203661060993671880709281071884672281685024807145705075749602088997779158859499693534822278956067987131100159681167941532599501965529513111391003587466029068325652554641377863328889135069956493447297 (-186041849943988677/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 774669548830223527800938232127529917403560698949495998632785653191309262092119825535933629877152849786074394654358099165797706765891715256438991871441977240288013690605948617629297158290558506183680564165904008108480425448107474803665126366806297 (-37492923720804386307/10000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267608379688595848510861997296978328855690592871495854251975934326370675898830968957389552606702212325018022996023361418324255489399944562811653159702636282116788907438306053542429464779680246030523459965933096460817885136662037545763012824998017 (-940881046199485453173/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2324000700739440082460867040090333500311401362728231950305288724267644428963677580621151539907475219504601952333123021204605293139166284675870694146853581281672866748726882392400195502931168609920436998961578164919189710530527534467512743889895702 (-1879768452844173248763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2556338885837264820631335078407646391837046668845010055058367020013938092841731151408827669462923434611022257719960529979872747132461831684459328726816422357910108230458879079078928263031536959591829872278169040062216677914254993175295446961545346 (-186278560992481011/50000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1226667965881387973482852505864162835883097552351698441852189548397900449148879771160485886355990518180931078421955083479401436005770315140415100017269675505891897145500572862632466791931616295027845027370717870257878013566128108603154585532399891 (-1881963334504416448539/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880625172414970287554125296380276895466151601740849015380237907984145230195377126414024658244148837515207260738898257092002163501741598689205056061882466699759700150858719635095607788436477506575960154533209138025209488351502309368688116907589762 (-930090808146187382121/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 992795382102991622816299595105191608124240022747150448233939465849664661309939457942060055702596040954786823043064403803015306657101679804963999717573412111475822175819326328093250681466888594038861077697396892497558700625379279229233971219595539 (-58777117390017434649/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 555775044565546295798724098955886684601118366135763305615273525976593728579332889810642469244568921114915717732669105041505222294258631703219026097690157817034764512399230589866932684453806983919132975830026119663088141544235103686515414890610968 (-934543546659727296489/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217261797182450325910120476545241019141843331551216974068167437464714137789573099035145190719859013183617871078405985696982858947040900184937938442982692897745868046748764114945886965988598697478807949754318920990199457133549602490771147289735297 (-926384135593165255359/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2273839337962326889353271508164504235785169344088009839037458274788155413783606542382102599753238517835149482856576773573045969619411965590857713306643142674897341646144784135066963985975250087050264605687449319133864747291669178344115637600551190 (-2936705596121238729/781250000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2616883571292146472654674661893279196060810094698553497974074414562804010715494303871258098884508692609932121211715075563045621446831020579140401019012144682560233349246490376494987450857259340263917929758391896306697326572355062038127071330480257 (-2918288796646988769/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915303145209622647478635755514831664797353065433337027026312316981147134387255842872251641267465223814642547875347421998273425417004951050542275853482355295728968283600669840198342346455057453711657175784456677678662073201439689105024346501316882 (-93733238615370961341/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1073907245512915189490347692878248430371715359838140444200663754616502103526501021171980714373018282059486386026051439403270034820071109399070262263250611675427255723639945337250738491699340369299336634182044359149459082697940269142170524777873683 (-235374489916089111933/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 927716342646025755543317599186091365871233578541200068401535407666022655952730251719046411804303953432666773334152097269433056662337295780136301762263484229002073865961034379223712747924949933988554674127410506179807747437828261680250094213824787 (-938877616675412383833/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 768285237573917579749216667837369187675392367211698704631578969503331373814489549697543848708406342007286922785896724821427994206195406737413518462468243715007755817531174605485310467807084462766221271895536790994383356713100026379596149412495635 (-235294345050478720071/62500000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2563068214746609319228752525689730474343959301490605901966114328431017666464519532851254645601112453271448267611262916287506417474298776338458430432202933179628591300397004531671686029629256481484394552391728781601720799837740848997513011817795713 (-186547635420733030623/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 661284183001984934960726317728532591908002579643881864291201119761631723797186861201166492604990946353501334910758408332238752460042379683971584576452975860473518947458727853425443294693822535049091215399779851491150901012867589693682887767486594 (-58552951567675273809/15625000000000000000:ℚ) true)))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤282) (j : Fin n) :
    Fin 282 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough282 : ∀ j : Fin 26,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet0 offset
    rwa [atIndex] at valid
  by_cases h282 : j.val<282
  · let offset : Fin 26 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough282 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 3255893277409447639596028701357433775204397598291078712341281148983255602367270172840951095295368508852891271889080098743513018038891893172566044901992345122024519512016700275109878550212509893061827441515624858008850095384330200344309716468711553 (-375664510375017335667/100000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2771725024726854373948625656079140822717079690044309590372631080243885785169259800435704140786750113898400112208845893393089490250582723952093835676724642456775805603475495622133627903661836668413237048127216449980945937867208763278109848752783618 (-1862040842745087582447/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3065688608509383251153059532650585533239153262875488239232454113080627951073583581849745590805839679722827277792948723713040229659630260948532190701716815310782392593257929758690801390948712440055061723169150066268262843987178580501020320984666241 (-938966924146876417581/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269117538892662425527322706532288039162076024453153374943030422420632959867055404837812964928683135193497350892817527086468660296835652050171062764253370838893620240251777347481496894845169099836087468850608192574871461381119803100869372212576515 (-1882631199428707168659/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1927949711801795223672381562774964560434062338782101709825226020960672959192237127024491970015274843607765051779417119640292550736821162580756363903679733455441040770227344865587975325957739996405179737872644964303437562787580950752968470411444354 (-1873097781772772930721/500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 3262934023430353306165970645628283481466534173053211392267671054113086353715239075929524335433759886209709281158105159965683347415753730914149301702409253662862231137745607010669657544456173128862814928522359904721321178928118917682521520423886977 (-1879070156013128174193/500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 2712508941147723795240207931273414773204432225920313513395181511941885008909141729111457974949307750928600268036451005784037297873663555170861524754205766720101299798915809742503841485870250084958368479159094891788441878672444569949793173928304769 (-187985306089039649847/50000000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3013642698153176948082778295683490601028983043673402648933886258731430823121050777692951303626847237562860771137875817609160406785584049810288691127067327019507978897283602481564473062613317162352854071926738049948136857543263552737220672719061250 (-1165437185938262529/312500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3087911173141249561262744772897933253219439802352406814485614541291545771453843402482110282659869139323957995743540134247892485009627394937592182146163461865108719368697003446385762824099070890403801808295641948923988748382941941263573075487523074 (-1873512024202362756447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2788656754328613459778646861057320530121674892814580471591156144237386076671821397449732152747740942539791964907355045157964308204207136073195851353627923860922421594635251264919469279480664614860731824403707139631717282139006934203196665352847618 (-929530053418113694647/250000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3240866932931884129035744325590421543788826528733953658725480579751745990929806595900230685400578179720016510076375476539849892268685074435412270071658010067764067341285391421553953787917948834267679915311156871327728323249027943901545704380739713 (-373272415698288962277/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2599055332359273298226779035856806053232258411118821148685801734627962070838088282997635222544496811919907547610660416537360153633910578805196502849142577370639927996886531305808315852191698396831195859991851859876323326184991791031730377845620865 (-116812772890402812633/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1329968428724660573248757542275321640243931401931175590241785676798155967613763592749949707357771252224797980691310918785475212723238633875206792111073872207483679789064439803756045870811458979867831013028959227781344604220819475770625894343672077 (-233995280729509491447/62500000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3268458942232758866189913819738816209827922088088190045369431113491598382088185257648309869727097725232350426114561571886881156058484129189458133116355142190622273128159535748801396665725640315592951041922155637035840866680645556300100422769528961 (-37645037129057080881/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2352921624479242509010878660942866332362643592292433732350025834522691627555418613424864450452448705568247626856393975026812913582565348585537762209092923880097321697001749955372520788051503977595104891884874835453934428352980145850528425467347211 (-939677141762523471231/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1153228147968188820010577603192405356620151598111955254437168703600696251187899278543456475757484801609550938660302836412853815911540319097598283308114906601921353170785808405578380556173288832764637522930397132392620269008539474315644894997020942 (-1870307692136289260649/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1276727693532262903820301323866333729994321133150359965156066909349398562461119006624397067829535845073440664892714572069559407332973729569625313575097387522128511401010658032466446730888638280835978112178952598979483811079267834905579428862267665 (-1875410440022424064353/500000000000000000000:ℚ) true))))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 true packedTree5_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 false packedTree4_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 3050480274122278530706245958738317304670703193224745925386380588464645848317834595819625476533394607476710988665656077365449769971847745113917868179378552554616158313087808532264925925212918349701086701375549980626384580851483607195387896703357057 (-1871057105290043234169/500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3037866656898300928778541285822616973203490295619457865216683727324317258409002149360364665563091108829466821719663043476527860069037924672348280463632195822136651365230395795392493665300590865318449894190235157565861469331261808677581993277603969 (-18800943878595894381/5000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3091364553444197318941423857532737047683289920246813554086672337849770264944943244740994013025481941852467515275785195259658880383669723322286343087820412887724842208870621694700054721894077085507121582782479854945239756600671709662213410927861889 (-449265507213043719/125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3129632105945974820903599674683345807971815527150086992729033975566697836336061125394145001836055379715404793705161201375846592057123827336782065706702236706210623875523905320115077023286103266519610187539725485052818005564403325350313613141950594 (-116430776873814920781/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2517163389401497414969233308674612076942456905662224161476339205842986147306920050286436641168608204403189551445092918730510741545336468118165074657805756513974017456268049504146577557399894560166325903619280680060660392779028706539778638473306242 (-234036074124861795423/62500000000000000000:ℚ) true))))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 false packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true packedTree10_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 2301844165078619110403081983289528415258901565395516339836210781971258283445266892976306572363960338032047218912043946301445512349248695095217706242655250805962450539434129218695193946445887728855389366258968119530706943228717302514459035563057283 (-469839036955407837333/125000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3164025724390769206992925940866674402548047049200751497197500394184424753473546061768823326839720821714135178870453263137888669994472398700835129318717405345150159693176061380726710307592605554609171718138314755218307926128638845569660877463781634 (-1881276945279203857977/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2706723370703013585633074829218072798495467241959362168541221797684605329475284915020252608351875667864026761495888284941067487185218450323491351397043562163529063032570805496568642020091925527820361992958639466236313545591035465949074415741837443 (-1874108958553776941409/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2227932428862704546768437683191413034624211131973555501588755812121864421771183036814495238274365555792229361529263330849517083030641758436074400974019579451851760155339505119033463416725217648411456783150461097571504317045728408683526585266831491 (-186604587497660483433/50000000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2840949745875875668436494852309549530828709653455917832435631966625603007590165097873791509909413977166596940534700260808243584155703254135209117650327312675882912690158464880622050145404682223388249790294258973656996161624594904103359770808885379 (-185858583721148157903/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362579956869023691823006408246610266009231738807176579097949004219396155027709874347919534379864749282183851482880678314124029442185404355495110071213060093520382515361192870736491792590731818798731073311720926749755358424652008441548217658052739 (-934374577695295244349/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3181335342872966834923843362109728418904400080403340755295732614731821901841957003760752242123574673683034296258394046143850089866139082212886854196782024007291980743538632795374564956080221057125079369474918771401715451965639642583371737177366659 (-916039404907368269829/250000000000000000000:ℚ) true))

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2994118908175293082850982956822412297466006555166558941837754984808152949732496775804606460042588206869457465783639157104987562154853946142786147741056942106887332516139248391529090693749596745489511618660028807557015076733937729910259500606980360 (-37621991631216035847/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2075321921147491028612518019564892323275484158849469216033492760121471401247001597193380323155635670949656552183142542558625512960212713443830552420895707529806404781024861256349015286815752800977857792227018855795315174562154016153414802159579267 (-935298511406481701517/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072712603005243181040822437380561578640813205800697617716129261781459038689018461743661840899166028792329153820872712365323292810236962440724626465886312176741665573431276481996612802866983445978288079501791889505832849932477679175988576612569361 (-1879643685652445883573/500000000000000000000:ℚ) true)))

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2094197246721778017452330746752904270678742717939444237606897700204762823878770416739606111342385050193062114334351450794530669396239612631730479107243311476423766822269310071306041074662055102406016586504593564158308770986491129340381065479291011 (-464179790211386728221/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335558557693856928618405336401835987007209601481873263625446308844801644336018494386249890424330086527297476937944167068921242641322238183151748466083410335114687816750170897053475313992058313123185170121659086815833710245545231596250224615923843 (-932164072369313337087/250000000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true packedTree17_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 true packedTree16_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 false packedTree15_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3203287305934742191630172408087955675439126939813930951241021434809174145508956128064779528619199698925912752737323906775081251011079873517133858784732216017793672570149955443128659709706363441975944621125181488510927616168631056607127702199943297 (-57647518955352537897/15625000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3183602285451625886763647523635352568419614565059456094402013423941305723577094580435821685905790948637955973846619357666720976945017398413300275201042482616587826197190580783681749391328064908528087127648075936820816585959397451579710457010528385 (-233800923209082892101/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2528883466644538611860911682561426479304104073511203661060993671880709281071884672281685024807145705075749602088997779158859499693534822278956067987131100159681167941532599501965529513111391003587466029068325652554641377863328889135069956493447297 (-186041849943988677/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 774669548830223527800938232127529917403560698949495998632785653191309262092119825535933629877152849786074394654358099165797706765891715256438991871441977240288013690605948617629297158290558506183680564165904008108480425448107474803665126366806297 (-37492923720804386307/10000000000000000000:ℚ) true)))

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree25_packet0 : ClippedChartTree 282 28 4 :=
  .leaf (decodeClippedLeaf 16 3267608379688595848510861997296978328855690592871495854251975934326370675898830968957389552606702212325018022996023361418324255489399944562811653159702636282116788907438306053542429464779680246030523459965933096460817885136662037545763012824998017 (-940881046199485453173/250000000000000000000:ℚ) true)

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2324000700739440082460867040090333500311401362728231950305288724267644428963677580621151539907475219504601952333123021204605293139166284675870694146853581281672866748726882392400195502931168609920436998961578164919189710530527534467512743889895702 (-1879768452844173248763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2556338885837264820631335078407646391837046668845010055058367020013938092841731151408827669462923434611022257719960529979872747132461831684459328726816422357910108230458879079078928263031536959591829872278169040062216677914254993175295446961545346 (-186278560992481011/50000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1226667965881387973482852505864162835883097552351698441852189548397900449148879771160485886355990518180931078421955083479401436005770315140415100017269675505891897145500572862632466791931616295027845027370717870257878013566128108603154585532399891 (-1881963334504416448539/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880625172414970287554125296380276895466151601740849015380237907984145230195377126414024658244148837515207260738898257092002163501741598689205056061882466699759700150858719635095607788436477506575960154533209138025209488351502309368688116907589762 (-930090808146187382121/250000000000000000000:ℚ) true)))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 992795382102991622816299595105191608124240022747150448233939465849664661309939457942060055702596040954786823043064403803015306657101679804963999717573412111475822175819326328093250681466888594038861077697396892497558700625379279229233971219595539 (-58777117390017434649/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 555775044565546295798724098955886684601118366135763305615273525976593728579332889810642469244568921114915717732669105041505222294258631703219026097690157817034764512399230589866932684453806983919132975830026119663088141544235103686515414890610968 (-934543546659727296489/250000000000000000000:ℚ) true))

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false packedTree25_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3217261797182450325910120476545241019141843331551216974068167437464714137789573099035145190719859013183617871078405985696982858947040900184937938442982692897745868046748764114945886965988598697478807949754318920990199457133549602490771147289735297 (-926384135593165255359/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2273839337962326889353271508164504235785169344088009839037458274788155413783606542382102599753238517835149482856576773573045969619411965590857713306643142674897341646144784135066963985975250087050264605687449319133864747291669178344115637600551190 (-2936705596121238729/781250000000000000:ℚ) true))

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree31_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2616883571292146472654674661893279196060810094698553497974074414562804010715494303871258098884508692609932121211715075563045621446831020579140401019012144682560233349246490376494987450857259340263917929758391896306697326572355062038127071330480257 (-2918288796646988769/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915303145209622647478635755514831664797353065433337027026312316981147134387255842872251641267465223814642547875347421998273425417004951050542275853482355295728968283600669840198342346455057453711657175784456677678662073201439689105024346501316882 (-93733238615370961341/25000000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1073907245512915189490347692878248430371715359838140444200663754616502103526501021171980714373018282059486386026051439403270034820071109399070262263250611675427255723639945337250738491699340369299336634182044359149459082697940269142170524777873683 (-235374489916089111933/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 927716342646025755543317599186091365871233578541200068401535407666022655952730251719046411804303953432666773334152097269433056662337295780136301762263484229002073865961034379223712747924949933988554674127410506179807747437828261680250094213824787 (-938877616675412383833/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 768285237573917579749216667837369187675392367211698704631578969503331373814489549697543848708406342007286922785896724821427994206195406737413518462468243715007755817531174605485310467807084462766221271895536790994383356713100026379596149412495635 (-235294345050478720071/62500000000000000000:ℚ) true))

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree33_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false packedTree31_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 false packedTree30_packet0 packedTree33_packet0

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree33OK_packet0⟩

private def packedTree35_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2563068214746609319228752525689730474343959301490605901966114328431017666464519532851254645601112453271448267611262916287506417474298776338458430432202933179628591300397004531671686029629256481484394552391728781601720799837740848997513011817795713 (-186547635420733030623/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 661284183001984934960726317728532591908002579643881864291201119761631723797186861201166492604990946353501334910758408332238752460042379683971584576452975860473518947458727853425443294693822535049091215399779851491150901012867589693682887767486594 (-58552951567675273809/15625000000000000000:ℚ) true))

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true packedTree34_packet0 packedTree35_packet0

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet0,packedTree35OK_packet0⟩

private def packedTree37_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 true packedTree29_packet0 packedTree36_packet0

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet0,packedTree36OK_packet0⟩

private def packedTree38_packet0 : ClippedChartTree 282 28 4 :=
  .split 1 false packedTree24_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree37OK_packet0⟩

private def packedTree39_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 true packedTree23_packet0 packedTree38_packet0

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet0,packedTree38OK_packet0⟩

private def packedTree40_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 true packedTree14_packet0 packedTree39_packet0

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree39OK_packet0⟩

private def packedTree41_packet0 : ClippedChartTree 282 28 4 :=
  .split 0 false packedTree3_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 282 28 4 :=
  .split 2 false packedTree2_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree41OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree42_packet0 from rfl]
  exact packedTree42OK_packet0

private theorem numeric310Collision259S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision259S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision259S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_259 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 259).1 (representativePattern 259).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 259 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![true,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision259S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,true,true]]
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
      (representativePattern 52).1 (representativePattern 52).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 259).1 (representativePattern 259).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_52, @HlawkaSchatten.MiddlePrimal.exclude_collision310_259⟩

#print axioms solution
