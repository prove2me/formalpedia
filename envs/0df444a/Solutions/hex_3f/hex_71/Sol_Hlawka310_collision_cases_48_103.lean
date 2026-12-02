-- Prove2me | solution 1 for Hlawka310.collision_cases_48_103
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:25:01.388714+00:00
-- url     : https://prove2.me/submissions/bf8e9869-e4ab-40cb-adca-da7af74e94a1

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

private def supportWords_packet1 : Array ℕ := #[612912650912698053504841558323574709962527038713264933364042953204260010088352551465546345124940864777482150459120661735161589181169832977004024676455502684928483710571916212117356314954017596634044164367468685936695326665899963811492726840647477204613994040202995993834259123302509181075678589662564984908681924234696703091770696069991782111148142377799284924018556761520266724459166368190540306560131911593889766,
  725626434162930739591688459097999381027365008044823907313982542193352815397438312821504069152596417127633311720842682367027521362907252458849003343105966786870900343467026518701389798858784158417661677841188802746862073076583884696521769052560297078431494664270359831421017441949054769798985654232433393667525825763447616848317850358824657457791284496137360373487290341116496182561574368845925720978941837235745138,
  614376678877896731780257932642492422034935900226086925777942521605185596827997686445313501164634866489183392763492074972545612453521690292708877512633697097288216497082891623182052663230993394481016849906166915213770819886709507613793255765035460259105105277389733608925361621995132781276154512226727519967978762704529218065477922115510095336338983157538306433367683617539926560452311382126651733074325511836569596,
  618039922600030404953472117030986053296046986401065295961506325215852218341282526519053274534568462694111717560272572389797941175723230645759309472801459974216384373598979755055905229950876370062655170909846013671311522702437478517119389832314015468959243889990437932260809821316764926054092545820063260798768318173403290287521478572558169209053016383267743475624257020090504395729419336017510407880983642821360743,
  517802649765458297156349568578541790270840242046601500412606135288224387373973297759379673465056529499420406027957065989435113789289827839718621649338475469821243440120334446428388391046793974781900675704580201264208562175192181019719013785527453341619248463441972600567020058211018333933612132850819902480406911148379504632522231314278894582067758292272527404495343419182073037334161080211756163033442459903786619,
  39020095506840973162793001326511558918976697534563710460953851944500357757017818720191606230333173813829730675597490366962670974568641033521662145447762822039422542415526490577804752961505023519311634687313917315993883878173475714192039779499740585990719747508213698659392185001376413272144588876148974401907420314947671939625854647047827324277684235470330639090829430921140439128953698208159910645944944665927142,
  396751519519315004486529965815856711703124830661207007754886235416600354299401198639525801138815562361873676874682697232024881632499112096718054116981585920511218973231144972524691731479231235809253231956067411209049742784379251732984133609728906552756132889598328072978059909287155673348268624630260232347662866583981160999333104218455802176776278563024201515165707840953323672693791393742931075201878534788067898,
  154752118116296051320924775342963212812216048830647642292867557606087847238615482781120893964857404004292012432855277892626648374237203190247883593843519536515912434447399788389657035680859523323595256845863861476239713120113280195702232570146011817050493334321923051408485445395996512416632064771701743580525518890495435688837327703381292711093403249404011597093842058809772892626110398098613497078815537150719913,
  614019043696470219623839678775292108957172807718432044737178746756604588153865397662387179159641825509892602824090735021890445769445370633264403329051896021649934642238653207913876103135366512945182230836245496976383091574892904615677436185567551390288664672734519304742737382720330762917815001197270932325669450771719705528279130617696830770068762258600938209867489222905651936790168798430913138824606280495149593,
  724252849478925373419584915300759716193563846529728511967204670955273041890759174808807052399406997691525071099845726596316587729836694282448637281835256597035958652817878393205189753519741976889802509952095521885276006196130321709696707281026939158660908881610727058943696557170757452236570204776293003401480362901907143460244834256078713786496700907865336182609531385142561042902109371505721692794989220306500754,
  378960993841087115573306140953725055263339671630700970537968858671248976133919160658480054065530467044091961203419308798201452779573009161415711585244994128559677860389764738505724838417078395544344987904469809797140496932170498827455743574163766262976919605464114790380734683186945196096625167095557270049282504137082352292082177639922062224538699378055172329035789959815732846662148130426406875014734809444709949,
  609440257577450776139301515618974217524232914425342669054144595289741758483053834217527441139942864907344134538796941427675813065977241853916870471289941285305549442233282568830479116099579354348377150434318776206733296945800271984965985023183786170900898553140063518780037624130338099275981531240756544227638294172524945101400208938651316259493515459424150644223721672656993227152695741715856591635874108177458083,
  173697172288887514334119004304869590886889705751336457967871611891179637409530449846232875432453210795578030428824927682369746155424906489877562281939641257498131605953289886496043869017098218053110174627671173914584907597128448202756266482509647676560337491981519734607124053670186004284350255519454337407923066872710582627171997504454237194956099216029230560776538381132481979237299819633128291365772283550674816,
  614870482507001294276196744005325068464034569036841655841444911545125781473875927565111664930157203815217383157012789290542945413208023384176752742527931361790662624630013215433654474702620615305073199116527939768067606098695846883814721649049617793354558773016667383819351285068929227560180884274101357769271322145111134194275477743329672201491514075512540410907172693006128726747966806043698859002165119761157854,
  1290919565146087622485103305297156274349875229576381304529430386153644605372345590229168948673359343421032918870719080252145268641641275339744322210338025988017737721072380415457555337056792836676210778751990265751480969500802507523873913298882463354323845816614517179175596348263905211413027478034969441990822693019416817717072554225748]

private def model_packet1 : ClippedChartReplay 64 237 27 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 429503428282590753638007610267252897959669376169669599638659662691876247979940419794141862122224819112052234426352519749368983083794519783299256724969678818460077764115664104860488342089019984752922624476710771578925433601675143039310042138312960 (-37557633247072201137/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3018422961234405097551199535209879593663162997264807709644109368605314039847186724180606834774481738210095740066492253283840339500828390474969029018193290504077782202674187739232321899195720492156610225406956703210670956608396098594269770184212610 (-228507561760473807/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082912089789511782606322890678882813262714702948499138502608418127981630388357373321588154134165004972342149447252722234022162299919153432201885874399182789283297292076501204954788063233022736846254373760099774480002825239999037422201825787707522 (-926840621188352559/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 451690699322439537287487625225134746075881869840950639314757737655662555345200816641069569719570606104004000830228997590075940401127434590653744846627656272752031730480256174239232942667202851139954147673503655078644173577367020662483461081039107 (-468198908476064889579/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1518579233799816281832371057870873643265445338138343811261039986365747755636362650398735392980102880883231232680997931422511836615626972312485703119177171199409857129168876270920986210468873236573083502080028551282033207582140507431156844760375426 (-934171744423888639683/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1405116534632314594319381337351059210519002334638624719664565236073580074007584752155990908772014328208099203014491392679302121824909068985702593943166175735287638369890727058923226241244633635728397422260098663044431402792054933166503644939399298 (-374836864685831524521/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203580423402925234319033675608999586037657786230776802978373883529151482197108139794648169526625179326486512667551741000878204016064429916843672259439777819877305440288452153617409756247722009376204655615692845484397625062775223135117072247722114 (-233517711335551422537/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1467176630554794244941165885353286381280161748221623862500889072352199224952369661676880823795700284389361749950228549324827614199792273732548637373329327086417475163571249333086706766358350223007684928176634273402738511092465999277070223601991943 (-1867904255044192977609/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226338762063864842990790175332621653073158635475877731252907904334273975455301252065519908987126028559403949166248864862886508545438272209317998904942742568956510824306895154845018941143422657364507253265625292706745111738950525499025242350088321 (-930998357555379341739/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2926455257764576665493038208683754911483413534918067670502522795326629347371539542813457983163400131456872233145546372862645488406987205018777997865735203851491228559500706931641217592375799351060907187729797135441147054794935797716384130541559938 (-1848256270422867530763/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3255946569431048072759549363682635306057222636210576656184909517150306221111643732285267131634019145465365598615505318465047751245425883095956591310140171829757683451471960576280632348411807254022655303039730660995441056998245392934620296436162690 (-937523109669989368197/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1407221178781555490884277223055862095434526007454577495896251914903771636744728706366257956137143654384505296801085321150987359208692090185729670152873729123877796245927039079211559341444271486167360915453914887172954706896809152914626842120020098 (-187648060036826677887/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1039157747844697317987074980073932468311226426758496158347683797551490646187400334546665074734328552367454024042441682534634249206173754704234140716607392868046343288574047551186953828257663363626253906056913219566103516520247100619394406488760450 (-186491042366259250773/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1787539378368790636067710531790010878603113685895528761360181258858752975258342235593416832537332387995489430429576581012269684814009736487372327490991570077668479836790557275595256937777146629224801261713084220263162484049092246145243701351444610 (-1865225379084462444897/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1431217513393362218440792926997322778344839589656783247783172873622090162358934907998725762506925227699508531001188364746098547499024579876217657412435388294641800649053713704027596537357307029893401026959516077935605254612359604105774801358848272 (-466312961747959305099/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2015443438056475562978704006860224701989241687870705796734694896986850817347292293065201753423664898706411339050100339797006976037868657350722652622125924186070551143429736177284822897380749020034838094197721087392707886382541827767471128275779714 (-46719048071610357963/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3054576831301753783310466217021215649147027256568638313089970535989077358779515356234480103552411637193436958489267926130823650278282377420294744529551645783547444945602638441977575482296421968771274258350970438305066291117004742053659272622436482 (-439770170062568763/125000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 957040134273458246389014656865638383203437090033299787698806267127194390633949674281379392623746527789018639479281356631798337922733925287689680471500189858319501257941779599098397935288425417893919449952353572031177453074969447985266731536777479 (-935895081076917819921/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2067728172726490228543419363791171277286584588578240960501521621166842073316073775795985207262034231634390355788376254339624931928866090710583907035621998131021177499987455820738762560552563275192510568766194449669533809257229885723380144670671113 (-938490269591634001983/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1258995671963902064667413451565108803594640925032291232887231377712015055307272610294357974401080676128077979448941109096562843914748183758967219371340990849780626396051612666847326105730381974417097514818991387957533737746886850119016761299640450 (-468899114635160808933/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1320230601100312382311688238659844746420667435378487584315510878647354484828241526180680901601281495535589431708794870386188107562146690432731391872285871114148728156096530180047164540030315159222833289027035024689339095583915287042026528485310736 (-934759766062589598117/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1945060175446672827769237256649746703533133242538295975290860049980336305575167559069482545084357794609511628027489050801616947459419328510915176217343330902705110723031981607288069273642837564970489767553195426926647444991965699841981532907688209 (-468641694699162672069/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2607464792530252487471664603766015244211517011079881059431672678843042483304680617269815892741006557140646567255258266936690589744541176197457333490325246138962681691197425234978128979630795453221553973582865073645206786907286138666720170749059202 (-917912637202905527793/250000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2297673322050851754172914900166910364564109179742916027206844170808964273242272566575851542214001058553081811698846457458829712674940232851172876712944077161748728896193149864389195372530177254971205995827844265414027329911542304451906768436683011 (-58623390920493810153/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3010075336478518066342373103001656384532331801444687504501585488346672658325313842424338725961331545296534404090062576546363521156876582393364730538510610105687807180916358061222648733321312375498845533033037607859736508308048673327477223773483267 (-1855961416272051805131/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2571671516180907226414644202516108961682848103225885374767232359005076742823588783364669447556632342113345020111993668129726877202676409031356589500312846185473158275722968949368397728925857135759357419740873173864853918253777157185981863858503810 (-927640307345546967/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152669574872947546479182718938163086942138032044163273053751488320368521696333688108822705784592343358891874246537621751374752569931930251713850489733621929147228022355733055933428046698244317084339925181129821263819738044876067988523719221166210 (-72622827782305071/20000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1145442199240546656681816205645184975235442292269040142845779917581197195974218696868554244101829909610908675401260916207690829619440517790759645659870230114239168490811463783576674786746871993208044062964156965325217970228397894871505660505907330 (-373862525195182774293/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749185844946532762124274511341859339436765437103002011463014743619166354544289160559403520232524975440803209588610966916178094917132001335396057871901348227213114566177977343127008732586385280245582165524169647375084175538990245154095895492362370 (-1862400373733106062421/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2283183544359683970023415116354220872141255709022400066111291847853991111803899431233133644017370154733163366805532166814872118523801702141417522627218213822173587124127247390207451095149893541459811508264530373082934578686227839708981932451991681 (-906602419499276110179/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2760984442338299258057771991981397045394031959609085135461363521847264641046631821045335757482918180985977893615350704469922337833363577225808091318397928381564440196749740667849120871503531435845329218502013031209373912584703211377994169034842242 (-916117263652344147/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2583278132990863810510959721374476345980565482564167684771233128682307698509952422988572345567418054918534590595912940225221806654173920909419141245693578297481456444264582618187410638164349672612390907119662554602102566551873042928639001421430914 (-58110246302038317/15625000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 885855798289112491632811876934946283231634406965395848367062334714517279751382272548825600198766730506321595448083429390785157161423869770804870993598422217839326933195188296731447182277909702242480204533367360296403020222692132762980113509245058 (-186340349849061219933/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1149921672358215884994782323536682189046737756941200629879571189298506834417505290447640527026095141830216808975395146562286264944169626182189464328297715292676519886035638450048107849528625925293505052922472500757634684303698867246578824730394754 (-935771346333914426853/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528330423499961436771522045366972340514487749994132573325689266324963837171592418007276696359626008086461417955135423010288295094480935625949843044810300232506625952518841342410247303257195054400834440998049689894600028932350833416524282995822722 (-234462737119197511929/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3204664928135347834056771751665992777549098087569267048442185119610600268652775344199363000616933667821548478357122897893870375378300075313634992713067485175467681427558731372687725053543384575285308543742590150036439601220636639773918167055147138 (-230689246230282051/62500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1323398116331381701273564644793570534192995759757837703786052986021158669127049088252719125189563859547333019405479463256119328802973064157209581401505321384656983007044729985524811084006865707282771448572158529952056884375367169579881614929842453 (-375908028164576441019/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1054856155245687182242834775966952338740697304887497471592045680877071988248515350304180023458799050672720267124136564742496673512136264266083232630798196872793016712708868601728461393524121950903313247634461586220513462405093195078017722389266710 (-1872795678272080307913/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 792623907004831068576104958379991149568815822593747241198272889281640067143220014801328660904906916350447014031571739536080078211644700264029421997166267127829832175336663458939211632409651447253013619539545081731745783600337870561285676898091286 (-370084224858019851/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1066968369040630956412897837701733627860097132677902773175736069712318603127145199280292999663961694908675840355284493211695564593717458390193760887313185252091550683066381722817691480193081644859893442606574887786386839664070847291296482032779542 (-467649112840048897851/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 367395406006375454629136893762571132689488791277835023034489979950571602434349878531083977359463225237637250456225922014795689110659789954267326741660697389692605070754716819813566628361707110306309339458401182772070476453743734918111769659101313 (-185594089585477483719/50000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2502940749038547034746278414879041197876611458458520767916041618003038765520736520194555900187966101226779862904307289763629752291978734636069851730174279625605019725508775032583970918075850394628365054677411056857589902909700043592259757709815938 (-934581966362399138433/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2802884447796250670843898419657365008861399993733129233491907189693446420920257774327830067290593872467023999492903445024888023099159718147425289164584678936840321751923936882807313233386117811675116287350470250962841645308653573041157108697391234 (-234271249416398685129/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1643983018423104587312947001181736730802907729604450877601318757767259945029389288083601568778391973796696423204370216910979008495298679961044792766039307098763536817960960575878870771148127495421103847484995016043071517457879716424372768754131074 (-369144405859995748677/100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2158702472280476591048612491876993995485924674617647725654758825382166354086125223021126959883823083161746815119356178484772898280378469229389557292327362623469734422584630201237268398616067381113593074430225396420814149838070730003065207982342274 (-929994648032062981923/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348961188563151200886017865258546684790312859525475171936119528920447302494171847540874869198827658028626126657846624198465897855289760354710109948034850483877789115723705359885034954763283861505078048105878553071222181766140930506386660784943385 (-936650607175321966389/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2520209916636313344482680959670525836153555761202247773985986202834760192992500864464791075608016491842216560739652001066135549053202943838336404117231871929320363937097476878912733202187038569538695446792626484415317684604728192416613481488867458 (-1807377478436637128487/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2466584702689838407026111021827403078293339820604359761498678693743267095585463674852008876547588229114179610270356074877264524110586578289739415588742137715940250284766362900341896984467596244636706428284931617383736591621739816188097523763871874 (-1656434642644256739303/500000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤237) (j : Fin n) :
    Fin 237 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough237 : ∀ j : Fin 45,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h237 : j.val<237
  · let offset : Fin 45 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough237 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 429503428282590753638007610267252897959669376169669599638659662691876247979940419794141862122224819112052234426352519749368983083794519783299256724969678818460077764115664104860488342089019984752922624476710771578925433601675143039310042138312960 (-37557633247072201137/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3018422961234405097551199535209879593663162997264807709644109368605314039847186724180606834774481738210095740066492253283840339500828390474969029018193290504077782202674187739232321899195720492156610225406956703210670956608396098594269770184212610 (-228507561760473807/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082912089789511782606322890678882813262714702948499138502608418127981630388357373321588154134165004972342149447252722234022162299919153432201885874399182789283297292076501204954788063233022736846254373760099774480002825239999037422201825787707522 (-926840621188352559/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 451690699322439537287487625225134746075881869840950639314757737655662555345200816641069569719570606104004000830228997590075940401127434590653744846627656272752031730480256174239232942667202851139954147673503655078644173577367020662483461081039107 (-468198908476064889579/125000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1518579233799816281832371057870873643265445338138343811261039986365747755636362650398735392980102880883231232680997931422511836615626972312485703119177171199409857129168876270920986210468873236573083502080028551282033207582140507431156844760375426 (-934171744423888639683/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1405116534632314594319381337351059210519002334638624719664565236073580074007584752155990908772014328208099203014491392679302121824909068985702593943166175735287638369890727058923226241244633635728397422260098663044431402792054933166503644939399298 (-374836864685831524521/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203580423402925234319033675608999586037657786230776802978373883529151482197108139794648169526625179326486512667551741000878204016064429916843672259439777819877305440288452153617409756247722009376204655615692845484397625062775223135117072247722114 (-233517711335551422537/62500000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1467176630554794244941165885353286381280161748221623862500889072352199224952369661676880823795700284389361749950228549324827614199792273732548637373329327086417475163571249333086706766358350223007684928176634273402738511092465999277070223601991943 (-1867904255044192977609/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226338762063864842990790175332621653073158635475877731252907904334273975455301252065519908987126028559403949166248864862886508545438272209317998904942742568956510824306895154845018941143422657364507253265625292706745111738950525499025242350088321 (-930998357555379341739/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2926455257764576665493038208683754911483413534918067670502522795326629347371539542813457983163400131456872233145546372862645488406987205018777997865735203851491228559500706931641217592375799351060907187729797135441147054794935797716384130541559938 (-1848256270422867530763/500000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 3255946569431048072759549363682635306057222636210576656184909517150306221111643732285267131634019145465365598615505318465047751245425883095956591310140171829757683451471960576280632348411807254022655303039730660995441056998245392934620296436162690 (-937523109669989368197/250000000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1407221178781555490884277223055862095434526007454577495896251914903771636744728706366257956137143654384505296801085321150987359208692090185729670152873729123877796245927039079211559341444271486167360915453914887172954706896809152914626842120020098 (-187648060036826677887/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1039157747844697317987074980073932468311226426758496158347683797551490646187400334546665074734328552367454024042441682534634249206173754704234140716607392868046343288574047551186953828257663363626253906056913219566103516520247100619394406488760450 (-186491042366259250773/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1787539378368790636067710531790010878603113685895528761360181258858752975258342235593416832537332387995489430429576581012269684814009736487372327490991570077668479836790557275595256937777146629224801261713084220263162484049092246145243701351444610 (-1865225379084462444897/500000000000000000000:ℚ) true)))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1431217513393362218440792926997322778344839589656783247783172873622090162358934907998725762506925227699508531001188364746098547499024579876217657412435388294641800649053713704027596537357307029893401026959516077935605254612359604105774801358848272 (-466312961747959305099/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2015443438056475562978704006860224701989241687870705796734694896986850817347292293065201753423664898706411339050100339797006976037868657350722652622125924186070551143429736177284822897380749020034838094197721087392707886382541827767471128275779714 (-46719048071610357963/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3054576831301753783310466217021215649147027256568638313089970535989077358779515356234480103552411637193436958489267926130823650278282377420294744529551645783547444945602638441977575482296421968771274258350970438305066291117004742053659272622436482 (-439770170062568763/125000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 957040134273458246389014656865638383203437090033299787698806267127194390633949674281379392623746527789018639479281356631798337922733925287689680471500189858319501257941779599098397935288425417893919449952353572031177453074969447985266731536777479 (-935895081076917819921/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2067728172726490228543419363791171277286584588578240960501521621166842073316073775795985207262034231634390355788376254339624931928866090710583907035621998131021177499987455820738762560552563275192510568766194449669533809257229885723380144670671113 (-938490269591634001983/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1258995671963902064667413451565108803594640925032291232887231377712015055307272610294357974401080676128077979448941109096562843914748183758967219371340990849780626396051612666847326105730381974417097514818991387957533737746886850119016761299640450 (-468899114635160808933/125000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1320230601100312382311688238659844746420667435378487584315510878647354484828241526180680901601281495535589431708794870386188107562146690432731391872285871114148728156096530180047164540030315159222833289027035024689339095583915287042026528485310736 (-934759766062589598117/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1945060175446672827769237256649746703533133242538295975290860049980336305575167559069482545084357794609511628027489050801616947459419328510915176217343330902705110723031981607288069273642837564970489767553195426926647444991965699841981532907688209 (-468641694699162672069/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2607464792530252487471664603766015244211517011079881059431672678843042483304680617269815892741006557140646567255258266936690589744541176197457333490325246138962681691197425234978128979630795453221553973582865073645206786907286138666720170749059202 (-917912637202905527793/250000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 true packedTree8_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 false packedTree5_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 false packedTree0_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2297673322050851754172914900166910364564109179742916027206844170808964273242272566575851542214001058553081811698846457458829712674940232851172876712944077161748728896193149864389195372530177254971205995827844265414027329911542304451906768436683011 (-58623390920493810153/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3010075336478518066342373103001656384532331801444687504501585488346672658325313842424338725961331545296534404090062576546363521156876582393364730538510610105687807180916358061222648733321312375498845533033037607859736508308048673327477223773483267 (-1855961416272051805131/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2571671516180907226414644202516108961682848103225885374767232359005076742823588783364669447556632342113345020111993668129726877202676409031356589500312846185473158275722968949368397728925857135759357419740873173864853918253777157185981863858503810 (-927640307345546967/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152669574872947546479182718938163086942138032044163273053751488320368521696333688108822705784592343358891874246537621751374752569931930251713850489733621929147228022355733055933428046698244317084339925181129821263819738044876067988523719221166210 (-72622827782305071/20000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1145442199240546656681816205645184975235442292269040142845779917581197195974218696868554244101829909610908675401260916207690829619440517790759645659870230114239168490811463783576674786746871993208044062964156965325217970228397894871505660505907330 (-373862525195182774293/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749185844946532762124274511341859339436765437103002011463014743619166354544289160559403520232524975440803209588610966916178094917132001335396057871901348227213114566177977343127008732586385280245582165524169647375084175538990245154095895492362370 (-1862400373733106062421/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2283183544359683970023415116354220872141255709022400066111291847853991111803899431233133644017370154733163366805532166814872118523801702141417522627218213822173587124127247390207451095149893541459811508264530373082934578686227839708981932451991681 (-906602419499276110179/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2760984442338299258057771991981397045394031959609085135461363521847264641046631821045335757482918180985977893615350704469922337833363577225808091318397928381564440196749740667849120871503531435845329218502013031209373912584703211377994169034842242 (-916117263652344147/250000000000000000:ℚ) true))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 2583278132990863810510959721374476345980565482564167684771233128682307698509952422988572345567418054918534590595912940225221806654173920909419141245693578297481456444264582618187410638164349672612390907119662554602102566551873042928639001421430914 (-58110246302038317/15625000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 false packedTree15_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 885855798289112491632811876934946283231634406965395848367062334714517279751382272548825600198766730506321595448083429390785157161423869770804870993598422217839326933195188296731447182277909702242480204533367360296403020222692132762980113509245058 (-186340349849061219933/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1149921672358215884994782323536682189046737756941200629879571189298506834417505290447640527026095141830216808975395146562286264944169626182189464328297715292676519886035638450048107849528625925293505052922472500757634684303698867246578824730394754 (-935771346333914426853/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528330423499961436771522045366972340514487749994132573325689266324963837171592418007276696359626008086461417955135423010288295094480935625949843044810300232506625952518841342410247303257195054400834440998049689894600028932350833416524282995822722 (-234462737119197511929/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3204664928135347834056771751665992777549098087569267048442185119610600268652775344199363000616933667821548478357122897893870375378300075313634992713067485175467681427558731372687725053543384575285308543742590150036439601220636639773918167055147138 (-230689246230282051/62500000000000000:ℚ) true))

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 1323398116331381701273564644793570534192995759757837703786052986021158669127049088252719125189563859547333019405479463256119328802973064157209581401505321384656983007044729985524811084006865707282771448572158529952056884375367169579881614929842453 (-375908028164576441019/100000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1054856155245687182242834775966952338740697304887497471592045680877071988248515350304180023458799050672720267124136564742496673512136264266083232630798196872793016712708868601728461393524121950903313247634461586220513462405093195078017722389266710 (-1872795678272080307913/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 792623907004831068576104958379991149568815822593747241198272889281640067143220014801328660904906916350447014031571739536080078211644700264029421997166267127829832175336663458939211632409651447253013619539545081731745783600337870561285676898091286 (-370084224858019851/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1066968369040630956412897837701733627860097132677902773175736069712318603127145199280292999663961694908675840355284493211695564593717458390193760887313185252091550683066381722817691480193081644859893442606574887786386839664070847291296482032779542 (-467649112840048897851/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 367395406006375454629136893762571132689488791277835023034489979950571602434349878531083977359463225237637250456225922014795689110659789954267326741660697389692605070754716819813566628361707110306309339458401182772070476453743734918111769659101313 (-185594089585477483719/50000000000000000000:ℚ) true)))

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 false packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 2502940749038547034746278414879041197876611458458520767916041618003038765520736520194555900187966101226779862904307289763629752291978734636069851730174279625605019725508775032583970918075850394628365054677411056857589902909700043592259757709815938 (-934581966362399138433/250000000000000000000:ℚ) true)

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 237 27 4 :=
  .split 2 false packedTree20_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 false packedTree19_packet1 packedTree26_packet1

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree26OK_packet1⟩

private def packedTree28_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 false packedTree14_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 2802884447796250670843898419657365008861399993733129233491907189693446420920257774327830067290593872467023999492903445024888023099159718147425289164584678936840321751923936882807313233386117811675116287350470250962841645308653573041157108697391234 (-234271249416398685129/62500000000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1643983018423104587312947001181736730802907729604450877601318757767259945029389288083601568778391973796696423204370216910979008495298679961044792766039307098763536817960960575878870771148127495421103847484995016043071517457879716424372768754131074 (-369144405859995748677/100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2158702472280476591048612491876993995485924674617647725654758825382166354086125223021126959883823083161746815119356178484772898280378469229389557292327362623469734422584630201237268398616067381113593074430225396420814149838070730003065207982342274 (-929994648032062981923/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348961188563151200886017865258546684790312859525475171936119528920447302494171847540874869198827658028626126657846624198465897855289760354710109948034850483877789115723705359885034954763283861505078048105878553071222181766140930506386660784943385 (-936650607175321966389/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2520209916636313344482680959670525836153555761202247773985986202834760192992500864464791075608016491842216560739652001066135549053202943838336404117231871929320363937097476878912733202187038569538695446792626484415317684604728192416613481488867458 (-1807377478436637128487/500000000000000000000:ℚ) true))

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 237 27 4 :=
  .leaf (decodeClippedLeaf 16 2466584702689838407026111021827403078293339820604359761498678693743267095585463674852008876547588229114179610270356074877264524110586578289739415588742137715940250284766362900341896984467596244636706428284931617383736591621739816188097523763871874 (-1656434642644256739303/500000000000000000000:ℚ) true)

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33_packet1 : ClippedChartTree 237 27 4 :=
  .split 1 true packedTree31_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 237 27 4 :=
  .split 0 true packedTree30_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree33OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree34_packet1 from rfl]
  exact packedTree34OK_packet1

private theorem numeric310Collision48S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision48S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision48S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_48 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 48).1 (representativePattern 48).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 48 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision48S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]]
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

private def supportWords_packet0 : Array ℕ := #[73207250275119557420116470658020720591511011678581112039872816710357908766177988835004208423428730689475483200422758652077105472710200999417926463576717478872712894535224604826604794925571160654878830040010264446275970269662810571540805675387030803669018949997284426996533786083182510656293600503444510402665143095182608373084727733393321725712427473239452854155506312221137600584519652859586515394338073564411671,
  82166908887990311058389657895925087415633552324005700017166397509580012678174272442193758381550172609412308272844192245746960983643375196141243938183556795035659182082905212376389443185669939760146419367293958915458421119517983009943975110461185810529046858258879780085660861656181390068875644842721937531141580505420706421595913656119101289133818009632686514866831271682283609383384667792187703452152885036076624,
  573140659762361164829942005444152674339886383106328346086574563355412838957435481927709024503701809209293454037932521056718751799249834252932477616670319878730799426347597462801397717567468756918249031491238440869214988469470290595254763858423889172291251339703779032355315683603359907652638845820773320231632675513794123644968417148374138205896069216045372621873986049995121612174980446363274771473840522030441785,
  315205950209892609431250210411998697984778417657837786071667135677268297591381473199746409098288046104059857229564604155843771120085431017554879850816862337090963032979862826753208960876321153930845856854944636472131792523657605536066274486221419862422755019288831735241658347071086279386064153238377963815544911898559598117383137503056050002925834516017439783072630453391284193594246456501266115052930169035307510,
  834991523664402862786353576360904261377923032686373815838400135727330376816425189669426324178948968116074007494064417641973619534373216232045728102612603476340067843888611504495249149850083033926573653053141281096899265894476442954650090468801091257315046626039018109495411717939102244046929606829219975342693934051850035020142093767795575192827937956988524891793891730699580218214819397459319825664022558976811484,
  471308730597400700434955293455101503257431594952342768009440187175543512186905043375583913166177645457206656454623415167488491404831550817844673592681208408637549516467398787900854326312438561669048417903323723494174743076428760284586862304518198780086749278978604793933727861452352603411664194843533006165563086838296146552278127754663309024432667107775065055699095761883578613093837619627131046414880040301128089,
  492753071567484941543988422345504823364043507521643559296073340775969600993371382280972888267550635609595983164972147197637361277279597495248329932214541277884946102453059390360242537499698128768778833257679045539672548877838373198789780595285583638702838742539881576105207512074186024701879316858445128009507473586821932025952992074268212008745545110097667133963688871602821785944625215689901062421373365282819836,
  369578344898297387424238690039580464964199353312821332536000371670536777944087432832131188184344145486316854517426754547882267761713302223423332688940796096417004460799259991182658922417715931404629518868202160735375112979025782216885389877627474751505862746086382072289763825972531908835703287663330966110169345386424129314360782500872147753015419717862934218395242339947682495469644402236316782569745493748412669,
  639507956611221489187963709217069687223114420320133952801282115727196953316845906677928158743439888371833561367102396221241096750304701764459884332664045976302884114451095509777817619158735990703632410528263145337658420320251185541549252112765364930969788633065447107794698901974158357957611798918999962636611024601744938832828378676793305127098446760413010109025277681472381003971630432747983870387988023933952836,
  350420435469537490554261298703409532654404645071478914010754622357473135294575113137049649389548482550954255300858502188742372000551685587684934682332816354457358733191584585188568151715198265686923005903710685386504406250262076777136900261497482268458127682733261646546708842448258574879860473061504962067828762273417399813162577945682085638073782460941039682305437729980057515725622289512661594424785616581687759,
  223426592871650000510947066964441759727233075725808515613553739231116066677398252489675996043798218910328177586665661167607442218350158521311368561949817083550180923201796004413971333293975472163980571705265100864743733795041135416783481491660962205780219805433755389714100799460119969634581280324329739145550389099822053821358399673363429775749027637673768770086701405102909877896441465267622346309889318389312658,
  408665411105465150075164646288528878142554584757331587130647029531123212153205633358853925001240767306116768829096639096808201326320036560080549717010564342920482261395763491003661209250412743102340739718831905238367543820382994088437744391069191276178530709703989603619755766849983920101095241187918157718987591532415720713106737514906487499783865178903057439973150265723153867655526749615469701919872147195483681,
  261625461954970349811726584114161194542925227795404723212943561706608007844329938205610728157070784585867478716695667729435098802196126387435996236118703426218873180478333935363279793373564712564775754259042806680751231339745302499904934726188200302153122958536038363319827067824249226860946276758737967558296832030047479396760670861095236885513716008672954635151090918098808237312727332109383352711052847740375752,
  790875851989543432944056990389385121724195133787403465681999793691559168782493352195850796410382177916374386338044761000565212263004879352512719930112348948101443659686829115798460065344421640101560727347066324097177174953842471336884871668424957198408614853224823310050801646048240218526066771466889660064345146620715738336534653248218405124780080376173786174130968159021688932140123232262032783532353412139212610,
  374757588752471987898589323735130877117219960944639670611041517493308505159707815638451398965571690989209505917789500799813554684683933942112610311684115748007357063900802872355664420421088078292553234461631311246584209920875178297861037169253470426726859082712980448694080565253679163696147834371975801735977174102604767833183134687040500229100917740181174738650577488544462868132676444880627722875794276093126299,
  716530018609645909386238106866959241183587441588949317253608696840182015564014118289724784626530582626622787360626944750936491947219669677539946001790451012713234522547841758870668222799567072871606296994882187920878542916498569478443372693685698395669370723892542009022373696574707673486378555672921157195125349824893609513723681931193724392542686654421044810526874190034470366326548812739522498304509806173798585,
  302910829345312133619370823758969079316983224789750139869716863782814984325578672266916487668712376230107406273759125108107725149625157975811053641105873586301656993071531563649920932496305662956458847036299698014029669564668911029388864910567501611597246148293428151238757382164846821411988264219628619143342011598119711236947875193386871466215394272415362004757435068508082193129910526275239638466432936266289762,
  818145232364412189605558337407431460487943750182708790980372196562387283434509844027632015834745947498336208124385560653086294611878372764573016956835022678003928298332987521085053613272437507754631237430605714010418937887576301131727653879158776579815179123635174898642858812807960552301353084959848123402464292959304953211974760772597145520314379294486646155884547360709821526481160824508686534247766033946734536,
  640607171339108133739421340382935301202770750240019647729006349777847668236286368886585355357760236304318281440191399799600280070854208397432116983696088251266513270479552896095533637737569999752589934394568]

private def model_packet0 : ClippedChartReplay 64 296 24 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2479456184534463197173432486362026111113061049554802943614042277701428114196493968914817102876177885979025189247853112066684308355837233419345491470621992400117669098126610969290042815843819655481903524067981690321828954533074044784974124472500480 (-1877952413597027700147/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3208186994196339929761454586372782156895410325882997661145514849335483653870502206454917776131478204401392661330547334314182760159882480411284733332530041140781328804630951375224769592589209917209762063993672848932710191716492428314614519732076673 (-1847542260069671777163/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 538354257780226029711612714060226952348427006962688957436774160793652043426208909454059235082409559891102110187353692122334873403711446742327847026044755935460509640373201925716275134696312331444870580784854319155826518779554609200398837646668032 (-469475240930756540367/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2061056668004805821747217843368314137285745163643369524458948185156386245911345032407887275483056759808806242360698057928903403682975113147361524428972571645086119790003703596876663812272574835623292656768294864966436355403920813501573622441058560 (-467330465548108298619/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 366379445447958837684983523806418197937306136734184917067028873464139698758115166797643022023344252106289781954827326391657981609559185835020894852470381786780667359931351757820304977949379896192392586882809272545619879817172752810369791979839744 (-1878528487703583369699/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3179993795672320012285976373331748179988717510616872546183781152476161603470525128040784355479413141698160956175110079174024233491876293626325427983008101857821033844155168507603227813891424712805923670939399113827875709640597557524218352337060096 (-465644858896846911/125000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 866434112282231773511023205375249988519098900772435788047624060382610484060017606819885675027171215513575002388787463550364690609836171063640951220202466719348648550229738852824062104431581125230614015115793903139287502428850506711807985730883840 (-14643191430261158643/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518973361267884282221414567266718639980756356359390864938207134411107641582639267611002543442066781505555792201469505148545537999592282631381470136514295233554954939318186211277887704477975066762524950543738663245887559902921405409146251706974464 (-235078758641993870781/62500000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3220815197701890651763172838446299588157774608561945414297219361623427615519896451039627570347386520512202100375761030782856551503116789282759461062839046833170792160838257887467715577915740000996173745565633676660466180381064075697592628576723204 (-92740732083047158599/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2807096523116389227984780756307320095706461910188659296169639399793081125918779187427398189512883374604459920074116140191975512949363855051512068783476266683393461260696170192291141182131315103837945759202896475988446418657490695224068650417611012 (-1857019676409134421399/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839985983367941453014041846597279672041920466806159407337299030690164111304204526103053946649123544427796860589655249556375440990659719551461927633720094696779384615408611302555261072650878967707414118933123891608966428754342704810815549339500804 (-466857896419335422391/125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2047066470457476369064179757036015093922171326266557742390041962064615487858388000733056176958510245627577697491026514988490039465348910769865597595146411874592882561130724615356941490268334666887387856710593286747202501573871330493370819338469644 (-9139705999287635613/2500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2512070771519178920952652238164436346011690725126601329683476562974046737238001368188445757647617887664101529722636741928385662638949268049518247044214383535391122405264567476337677173826552861994641692619145532850583072302660915444371238019825932 (-1864445245199401544157/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214038292398298848087301591049385610615491591228254391124508324186517804690264891937947718504370225381648341233349029621466305484614623373075241681256397393370590966129363113035908424499750284890357484023100374937600195544637123768619364687470722 (-234997073388204465771/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2299857878185561710108955414705259041203568872763041219047641606464752287212169291655733787545692267217252259275004258588221012428872338934563091630679559903602793608188770266897870842190657128532405720155475816680673626265922720401031142753308934 (-465408242013009987537/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2499479841172431173079327328149078449860667201454771478946557970563352493515341974052203972424766456107154412786285763214562098111426614038584486057850330245852416923845334644809345047248214099955209869219736081831802968869977573922756148456227078 (-470467855129944981603/125000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3225364450548722881881768223360774636124757016569610942981797523369005718254356726436492016731555913004934889909493876043881015646364636858338703725495344764286457521351702911569932450273413985247592958638195747608347091678866184152226820150690062 (-92871724504770161967/25000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2552556272321693700104024110219477657662911820677563231423169591652110645554402550801252515950219478038963811698956385183576862722124581251713609263393099287907978798499886202098382247198127540552403928565383913895942149502112729977445325331136769 (-186472628082350052087/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3199379015975270986252193888179279634345720471866885135313459058952242532932844250250331550980565056970661250685400470898502658341450583393307889406882542567262358957785296877901000852732924510198335210019308126350654312012301021007037622852157696 (-921234930570558321/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1290013269491942684525301705698804379641898509821301887651526612380067062969728411944596799633972586096780737563250386666743069529652884502832577255091016382372766879869392285391386439469264266069641742458550939360528726997436096463336308444553472 (-235142254297267717941/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087246299170883773881442684018191428494784718772273490949564523884859072683705668094543301530034550657006236700833538453858391179741839971752849870571466727153249628102289097997476222140346252260575771854562863525843626000102288112566585113084160 (-115232060237332203/31250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3247817374241700957228638029465113835152380444181704130363007227959442011222390406418537695718942251125386366131593701676351373127418193187130862629249411979239505585516174100881019577069882723218937294821112464123880733486657147041720668760744066 (-935182374240156670461/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2866942030792279989694299957278052414309796924931825623287790015619274757738504879903832211783366980710076351175998626572053088410978629579697292740446151427737668845341571503089469248445009313129217357338377427022891529880494678218321986966356243 (-368839841739222985863/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420889867705499125442251107271109096402473149080240222214266421967156777664938119356203104873708882269744542644950998681353105980145323078785853152001860686764744045798976863686976507326815300213385650930542449006132685431314120821233220276957459 (-1880326149368698847307/500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3258155687822047098021160638996484777774691107783013779225398814385639500445217720556913567756607292759240896760270468475733848059087669893990727722479339384133273779607376132242036747768256496996561968810641763817435033671651097181360407187456270 (-75052735909669317/20000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1685315747762565651509318488926646549656269842709219309560511627385429974929722608409028183905565512454038310692832067042797600856950295455838554849451796491755826547662097396147908486892327257587303632993225993703951886634510590315865108342833409 (-1851999950344303244523/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2111702633940215391431936599682678424453499498423459912472247963386844261832093069265294056608145415989469400482797634377431724849131141115521086953033315402330405622048275120323159938805315556991353230807826967498586490881637021236946777230631168 (-935465242670767962801/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2979613710700749871306900014458025951941706526032140362068173173694634697132571216130252703101152227247190144507463778002296873220358625651893140880864333004329757685676120568328773560960617227043154122261331060207158692539175358708000841060462848 (-1875359085979548745083/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003110907966551199368334540741182237412770026049380315613755867728833977069104778021953336843672117541012335616900962404848909894757803002872936855546880006166362289695410391838170692684156763662573155551145680129881364580733052395739658032124034 (-928222767140550050463/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2521409351779359306734942410419927604736184926025311262228698580970499106481153654638963135736408892403187949330526736534550816430024162048368276836449971866481556548732522483358321191576796565584242507642889399278707296119793742639161014279364883 (-186986876601118221819/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 804312858164875590581544644829870517775887743871088326447811791736034188484016769106890933425393971181227427801990376375514785839930409311411640789293241950105183870850157117157239079274421636304886052017064953374176753430299784526676545652838656 (-1875193770834013778931/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808814173308590562188451971369714282143829219447975301673938663155544564051028406005578979898030086376281082829164102838741636754090846051514255652015474201887919546286331976978656460669818253513083500210839293897652213973673473859908081768513794 (-467095986553957882797/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2029635811885163864653220294098092085513895011208836321926562116685668650081129888433350923999634550431294954825826085636771706934134987418810384070109805390525080954794714210868730450163576177424897356734858291328810590238863868889262646426939660 (-233195958487832089977/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3046707324018249638498685681418905297202666030351533363374603985114489860484503411785507581079616298905109548780486319531622668882229078275596812101938326822923951601203487645949063876898881176917746809760125493443828884847040177912705135721480448 (-1882230576923868951/500000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1947670130064655376757408825267833475801434146039179451694929586058516838113095991822894314961439487207086249886560649441037087833763235032025024111277376774952422457200669474874406038345336326316886113115149794206441367571895929300531267794571520 (-1878680748509901951459/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 864331109089668263099808017864340228007794685557552986057568456994327455331248721795841762168516802342737858354869852629499757055469578512944027500191411088043054365151259134732693081613357712240505199188799290543799127663284880040026188457197824 (-940544633313113857791/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2646113385591165878871316612449221508670423084196318866532074371639435008469085399719114550410589846662958004161334663828229347182069059279408588152839413320164741391784031761960544384162846731212089996764628286707378381100662853059505846847250688 (-936974356614591160959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1847803043481031297799694807036838984210414034290872079247567350382317730748640563494332342659623731886901689559605820376805091453835918619080610514401627553271839673115381410983886577591865826855757249809593139632772620690911523193471009129648384 (-1875835021897348808883/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2296451043748987224017665847165111621762622733103289194053914420139429613198435481937632268569149275288048027149388604940241283946568643328496743055935393748755216220243529678377606755523728099583560079467947905232371071662801618999474257419014403 (-1878616913389734838071/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286980692062964429862143776237661846934830325452387420249585404692068125522080585805892596579184800483938792858661610572868704558097048921022873806585566853479671782597536587506326853874485753992895844453930187123268846960083769763186783662600453 (-1878141556992019703817/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1003254188787895414757831677235879766751230277156392571081477377272287869123725337732260543903272628908737650248568764945717804144032580143254510627520916157843688964589335295480557318829974180725948527955173659118027635131841102344098656242741504 (-938410846132546140351/250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3218193782434102618211406350377191281674698005684473504586900787927327854664242398468613429603611438551756869327837906674543475333738699475701409043024897226832989884347699965883857507022595487310262382759499815814585857240247767714565892629078146 (-926652500191198137/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217680709979809837024908594949532729553208834116705553835342757315148600662612984772675042380008624101723206739299901953535885589166687080209807822299620882751066079153878936655054497327993087824525465221237340920509526936338584358885798906245250 (-470011001836076426709/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3228228649263890369740709621022304794556211311756970373270822107888563174700636929290940096871314882648379223214765976156887617540310353242910271171760979842179726809305355262752060079465229191617742563123004692877556752322196168349946013748658306 (-464770972271043747/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698915125802111453518418396646276985983986474656340795279644960037658219179476754972645013519400704106928844096683791235779537647701441326284772745321109337720141602268960696936092679478190701474083742937756588496943102841840054010449900706861186 (-234539245463292445233/62500000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214437762835468582899101666745735941703911319427414555126508796687180789891566977940584858248308849877335679606420508795553343789839901426396128745765946100875111335787818698534518626640227390263681659495989728057134912902885275083050433442521216 (-1851141968950252059/500000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3223637512951401250770965215920912478776865583865610248447020141979854274953497269995747748635510391554731340960596656054981439238254261352119138676680314633823143463852900607855599225978190074167270393838524102229168161801471704012395292647129348 (-928219983889215004317/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2046746562046286596376181674730918746902835804598430617263044838952820473497086759825448817676078503633035021381903206318308662607402726604466201581794502312341528720248869191802287033213004805274678078866635742261268491557300574573467267192406276 (-938134365057300123741/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3020100409662107225898777956843001724840119463625808046293237298540258905799457307785639690940640556347482311545510592384432562034527946343572619181873190700388771314653710540167810914364559764540296224204461931583866819930293596079646727930818688 (-937175737866170895123/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916890341020099394335534095138915200069423569475979667791157931571573995335118238414826721901470716710253877229859341998036375282423581260774824721541024499279745893882230739762618554346759575789440846987515105155742676519214173719852124665114884 (-58811965717099569417/15625000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3212122138542062981395103881958302308662363446906515793224135677292183033767035263838761419979728455456909900536084552343479478933061284183996891073804228572270605996499599664346603777676628458060822643635999756055674266507478517546571196113256710 (-924904200365038323/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3123149649852235041991623565327172878464995074937037097247745025524970744911046164611028232694831268797139721604569649566482354536866519762865829979796775774158250397972616911572892394502002407396919303451798143090896718730721922825368546133438726 (-469451655768435967923/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3232196117851454153304741645123005669282836068545895634562456582152307551636831196538975699667531358428340447954051311637296047528905973238898934926143918698557598494202009608039134818446223781510951583013822340189943132456057326221506596143296640 (-93068436383763951111/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2731709202190955696114778343453667161013840906585387582747685174759192029037297544552614142946292105726951845545419662937593991218451068382181068527072845506519340211577538438157303036907262293342920586333399524042501676094363585572364961382826246 (-469617675867902052771/125000000000000000000:ℚ) true))))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤296) (j : Fin n) :
    Fin 296 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough296 : ∀ j : Fin 40,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h296 : j.val<296
  · let offset : Fin 40 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough296 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2479456184534463197173432486362026111113061049554802943614042277701428114196493968914817102876177885979025189247853112066684308355837233419345491470621992400117669098126610969290042815843819655481903524067981690321828954533074044784974124472500480 (-1877952413597027700147/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3208186994196339929761454586372782156895410325882997661145514849335483653870502206454917776131478204401392661330547334314182760159882480411284733332530041140781328804630951375224769592589209917209762063993672848932710191716492428314614519732076673 (-1847542260069671777163/500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 538354257780226029711612714060226952348427006962688957436774160793652043426208909454059235082409559891102110187353692122334873403711446742327847026044755935460509640373201925716275134696312331444870580784854319155826518779554609200398837646668032 (-469475240930756540367/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2061056668004805821747217843368314137285745163643369524458948185156386245911345032407887275483056759808806242360698057928903403682975113147361524428972571645086119790003703596876663812272574835623292656768294864966436355403920813501573622441058560 (-467330465548108298619/125000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 366379445447958837684983523806418197937306136734184917067028873464139698758115166797643022023344252106289781954827326391657981609559185835020894852470381786780667359931351757820304977949379896192392586882809272545619879817172752810369791979839744 (-1878528487703583369699/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3179993795672320012285976373331748179988717510616872546183781152476161603470525128040784355479413141698160956175110079174024233491876293626325427983008101857821033844155168507603227813891424712805923670939399113827875709640597557524218352337060096 (-465644858896846911/125000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 866434112282231773511023205375249988519098900772435788047624060382610484060017606819885675027171215513575002388787463550364690609836171063640951220202466719348648550229738852824062104431581125230614015115793903139287502428850506711807985730883840 (-14643191430261158643/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518973361267884282221414567266718639980756356359390864938207134411107641582639267611002543442066781505555792201469505148545537999592282631381470136514295233554954939318186211277887704477975066762524950543738663245887559902921405409146251706974464 (-235078758641993870781/62500000000000000000:ℚ) true))))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3220815197701890651763172838446299588157774608561945414297219361623427615519896451039627570347386520512202100375761030782856551503116789282759461062839046833170792160838257887467715577915740000996173745565633676660466180381064075697592628576723204 (-92740732083047158599/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2807096523116389227984780756307320095706461910188659296169639399793081125918779187427398189512883374604459920074116140191975512949363855051512068783476266683393461260696170192291141182131315103837945759202896475988446418657490695224068650417611012 (-1857019676409134421399/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839985983367941453014041846597279672041920466806159407337299030690164111304204526103053946649123544427796860589655249556375440990659719551461927633720094696779384615408611302555261072650878967707414118933123891608966428754342704810815549339500804 (-466857896419335422391/125000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree0_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 2047066470457476369064179757036015093922171326266557742390041962064615487858388000733056176958510245627577697491026514988490039465348910769865597595146411874592882561130724615356941490268334666887387856710593286747202501573871330493370819338469644 (-9139705999287635613/2500000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2512070771519178920952652238164436346011690725126601329683476562974046737238001368188445757647617887664101529722636741928385662638949268049518247044214383535391122405264567476337677173826552861994641692619145532850583072302660915444371238019825932 (-1864445245199401544157/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214038292398298848087301591049385610615491591228254391124508324186517804690264891937947718504370225381648341233349029621466305484614623373075241681256397393370590966129363113035908424499750284890357484023100374937600195544637123768619364687470722 (-234997073388204465771/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2299857878185561710108955414705259041203568872763041219047641606464752287212169291655733787545692267217252259275004258588221012428872338934563091630679559903602793608188770266897870842190657128532405720155475816680673626265922720401031142753308934 (-465408242013009987537/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2499479841172431173079327328149078449860667201454771478946557970563352493515341974052203972424766456107154412786285763214562098111426614038584486057850330245852416923845334644809345047248214099955209869219736081831802968869977573922756148456227078 (-470467855129944981603/125000000000000000000:ℚ) true))))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 true packedTree6_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 3225364450548722881881768223360774636124757016569610942981797523369005718254356726436492016731555913004934889909493876043881015646364636858338703725495344764286457521351702911569932450273413985247592958638195747608347091678866184152226820150690062 (-92871724504770161967/25000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 2552556272321693700104024110219477657662911820677563231423169591652110645554402550801252515950219478038963811698956385183576862722124581251713609263393099287907978798499886202098382247198127540552403928565383913895942149502112729977445325331136769 (-186472628082350052087/50000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3199379015975270986252193888179279634345720471866885135313459058952242532932844250250331550980565056970661250685400470898502658341450583393307889406882542567262358957785296877901000852732924510198335210019308126350654312012301021007037622852157696 (-921234930570558321/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1290013269491942684525301705698804379641898509821301887651526612380067062969728411944596799633972586096780737563250386666743069529652884502832577255091016382372766879869392285391386439469264266069641742458550939360528726997436096463336308444553472 (-235142254297267717941/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087246299170883773881442684018191428494784718772273490949564523884859072683705668094543301530034550657006236700833538453858391179741839971752849870571466727153249628102289097997476222140346252260575771854562863525843626000102288112566585113084160 (-115232060237332203/31250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3247817374241700957228638029465113835152380444181704130363007227959442011222390406418537695718942251125386366131593701676351373127418193187130862629249411979239505585516174100881019577069882723218937294821112464123880733486657147041720668760744066 (-935182374240156670461/250000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2866942030792279989694299957278052414309796924931825623287790015619274757738504879903832211783366980710076351175998626572053088410978629579697292740446151427737668845341571503089469248445009313129217357338377427022891529880494678218321986966356243 (-368839841739222985863/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420889867705499125442251107271109096402473149080240222214266421967156777664938119356203104873708882269744542644950998681353105980145323078785853152001860686764744045798976863686976507326815300213385650930542449006132685431314120821233220276957459 (-1880326149368698847307/500000000000000000000:ℚ) true))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree11_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false packedTree10_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 3258155687822047098021160638996484777774691107783013779225398814385639500445217720556913567756607292759240896760270468475733848059087669893990727722479339384133273779607376132242036747768256496996561968810641763817435033671651097181360407187456270 (-75052735909669317/20000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1685315747762565651509318488926646549656269842709219309560511627385429974929722608409028183905565512454038310692832067042797600856950295455838554849451796491755826547662097396147908486892327257587303632993225993703951886634510590315865108342833409 (-1851999950344303244523/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2111702633940215391431936599682678424453499498423459912472247963386844261832093069265294056608145415989469400482797634377431724849131141115521086953033315402330405622048275120323159938805315556991353230807826967498586490881637021236946777230631168 (-935465242670767962801/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2979613710700749871306900014458025951941706526032140362068173173694634697132571216130252703101152227247190144507463778002296873220358625651893140880864333004329757685676120568328773560960617227043154122261331060207158692539175358708000841060462848 (-1875359085979548745083/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003110907966551199368334540741182237412770026049380315613755867728833977069104778021953336843672117541012335616900962404848909894757803002872936855546880006166362289695410391838170692684156763662573155551145680129881364580733052395739658032124034 (-928222767140550050463/250000000000000000000:ℚ) true)))

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 2521409351779359306734942410419927604736184926025311262228698580970499106481153654638963135736408892403187949330526736534550816430024162048368276836449971866481556548732522483358321191576796565584242507642889399278707296119793742639161014279364883 (-186986876601118221819/50000000000000000000:ℚ) true)

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 false packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 804312858164875590581544644829870517775887743871088326447811791736034188484016769106890933425393971181227427801990376375514785839930409311411640789293241950105183870850157117157239079274421636304886052017064953374176753430299784526676545652838656 (-1875193770834013778931/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808814173308590562188451971369714282143829219447975301673938663155544564051028406005578979898030086376281082829164102838741636754090846051514255652015474201887919546286331976978656460669818253513083500210839293897652213973673473859908081768513794 (-467095986553957882797/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2029635811885163864653220294098092085513895011208836321926562116685668650081129888433350923999634550431294954825826085636771706934134987418810384070109805390525080954794714210868730450163576177424897356734858291328810590238863868889262646426939660 (-233195958487832089977/62500000000000000000:ℚ) true))

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 3046707324018249638498685681418905297202666030351533363374603985114489860484503411785507581079616298905109548780486319531622668882229078275596812101938326822923951601203487645949063876898881176917746809760125493443828884847040177912705135721480448 (-1882230576923868951/500000000000000000:ℚ) true)

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree25_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1947670130064655376757408825267833475801434146039179451694929586058516838113095991822894314961439487207086249886560649441037087833763235032025024111277376774952422457200669474874406038345336326316886113115149794206441367571895929300531267794571520 (-1878680748509901951459/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 864331109089668263099808017864340228007794685557552986057568456994327455331248721795841762168516802342737858354869852629499757055469578512944027500191411088043054365151259134732693081613357712240505199188799290543799127663284880040026188457197824 (-940544633313113857791/250000000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2646113385591165878871316612449221508670423084196318866532074371639435008469085399719114550410589846662958004161334663828229347182069059279408588152839413320164741391784031761960544384162846731212089996764628286707378381100662853059505846847250688 (-936974356614591160959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1847803043481031297799694807036838984210414034290872079247567350382317730748640563494332342659623731886901689559605820376805091453835918619080610514401627553271839673115381410983886577591865826855757249809593139632772620690911523193471009129648384 (-1875835021897348808883/500000000000000000000:ℚ) true))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2296451043748987224017665847165111621762622733103289194053914420139429613198435481937632268569149275288048027149388604940241283946568643328496743055935393748755216220243529678377606755523728099583560079467947905232371071662801618999474257419014403 (-1878616913389734838071/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286980692062964429862143776237661846934830325452387420249585404692068125522080585805892596579184800483938792858661610572868704558097048921022873806585566853479671782597536587506326853874485753992895844453930187123268846960083769763186783662600453 (-1878141556992019703817/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1003254188787895414757831677235879766751230277156392571081477377272287869123725337732260543903272628908737650248568764945717804144032580143254510627520916157843688964589335295480557318829974180725948527955173659118027635131841102344098656242741504 (-938410846132546140351/250000000000000000000:ℚ) true))

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 true packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false packedTree25_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree24_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 296 24 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3218193782434102618211406350377191281674698005684473504586900787927327854664242398468613429603611438551756869327837906674543475333738699475701409043024897226832989884347699965883857507022595487310262382759499815814585857240247767714565892629078146 (-926652500191198137/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217680709979809837024908594949532729553208834116705553835342757315148600662612984772675042380008624101723206739299901953535885589166687080209807822299620882751066079153878936655054497327993087824525465221237340920509526936338584358885798906245250 (-470011001836076426709/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3228228649263890369740709621022304794556211311756970373270822107888563174700636929290940096871314882648379223214765976156887617540310353242910271171760979842179726809305355262752060079465229191617742563123004692877556752322196168349946013748658306 (-464770972271043747/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698915125802111453518418396646276985983986474656340795279644960037658219179476754972645013519400704106928844096683791235779537647701441326284772745321109337720141602268960696936092679478190701474083742937756588496943102841840054010449900706861186 (-234539245463292445233/62500000000000000000:ℚ) true))))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 296 24 4 :=
  .split 0 true packedTree30_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 296 24 4 :=
  .leaf (decodeClippedLeaf 16 3214437762835468582899101666745735941703911319427414555126508796687180789891566977940584858248308849877335679606420508795553343789839901426396128745765946100875111335787818698534518626640227390263681659495989728057134912902885275083050433442521216 (-1851141968950252059/500000000000000000:ℚ) true)

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree34_packet0 : ClippedChartTree 296 24 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3223637512951401250770965215920912478776865583865610248447020141979854274953497269995747748635510391554731340960596656054981439238254261352119138676680314633823143463852900607855599225978190074167270393838524102229168161801471704012395292647129348 (-928219983889215004317/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2046746562046286596376181674730918746902835804598430617263044838952820473497086759825448817676078503633035021381903206318308662607402726604466201581794502312341528720248869191802287033213004805274678078866635742261268491557300574573467267192406276 (-938134365057300123741/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3020100409662107225898777956843001724840119463625808046293237298540258905799457307785639690940640556347482311545510592384432562034527946343572619181873190700388771314653710540167810914364559764540296224204461931583866819930293596079646727930818688 (-937175737866170895123/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916890341020099394335534095138915200069423569475979667791157931571573995335118238414826721901470716710253877229859341998036375282423581260774824721541024499279745893882230739762618554346759575789440846987515105155742676519214173719852124665114884 (-58811965717099569417/15625000000000000000:ℚ) true)))

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree33_packet0 packedTree34_packet0

private theorem packedTree35OK : packedTree35.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree34OK_packet0⟩

private def packedTree36 : ClippedChartTree 296 24 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3212122138542062981395103881958302308662363446906515793224135677292183033767035263838761419979728455456909900536084552343479478933061284183996891073804228572270605996499599664346603777676628458060822643635999756055674266507478517546571196113256710 (-924904200365038323/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3123149649852235041991623565327172878464995074937037097247745025524970744911046164611028232694831268797139721604569649566482354536866519762865829979796775774158250397972616911572892394502002407396919303451798143090896718730721922825368546133438726 (-469451655768435967923/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3232196117851454153304741645123005669282836068545895634562456582152307551636831196538975699667531358428340447954051311637296047528905973238898934926143918698557598494202009608039134818446223781510951583013822340189943132456057326221506596143296640 (-93068436383763951111/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2731709202190955696114778343453667161013840906585387582747685174759192029037297544552614142946292105726951845545419662937593991218451068382181068527072845506519340211577538438157303036907262293342920586333399524042501676094363585572364961382826246 (-469617675867902052771/125000000000000000000:ℚ) true))))

private theorem packedTree36OK : packedTree36.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 296 24 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 296 24 4 :=
  .split 0 false packedTree32_packet0 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet0,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 296 24 4 :=
  .split 1 false packedTree23_packet0 packedTree38

private theorem packedTree39OK : packedTree39.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet0,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 296 24 4 :=
  .split 2 true packedTree22_packet0 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 296 24 4 :=
  .split 2 false packedTree19_packet0 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 296 24 4 :=
  .split 1 true packedTree18_packet0 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree41OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree42 from rfl]
  exact packedTree42OK

private theorem numeric310Collision103S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision103S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision103S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_103 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 103).1 (representativePattern 103).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 103 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision103S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]]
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
      (representativePattern 48).1 (representativePattern 48).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 103).1 (representativePattern 103).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_48, @HlawkaSchatten.MiddlePrimal.exclude_collision310_103⟩

#print axioms solution
