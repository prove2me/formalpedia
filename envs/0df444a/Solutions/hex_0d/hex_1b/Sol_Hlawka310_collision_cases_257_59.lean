-- Prove2me | solution 1 for Hlawka310.collision_cases_257_59
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:56:48.923728+00:00
-- url     : https://prove2.me/submissions/8458950f-f25a-4439-ba6e-b62b71f8c908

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

private def supportWords_packet0 : Array ℕ := #[642546580658943240550349798213970773770173109062471415117231352993094594768837513572634743571188819112351786100041368338836651335118386087520160019397200655962637714762747938536821888460613785195349019151102936342255338122568649046791096483831550583007782229233899801511831528007640121643366155033373125564160708143228728733642808271040543653523729257402266080377518767066658664796804089026963649538025313408368117,
  638610261469421394654772457338958833118403544363238969173178335576383078582922475192152272084670852079357303028982059074002300361411907770809915305317199376899710462710538970099501791056930188952279960227934398610855829411027894587371565279464499641836339648715651406316677880756178970591373069706939324900907833720383373575112194084683125900026730866768682296960786636447577290758639099405892672483215594535038202,
  302971189087349518845140015420375785155480763338972580586575735705597249065607229989341802057857655327528758555811920753366522572235246482369377387199548221375826058993245846108773797213473644312115262177781262408424777825929841667433954193935220072859674061227868179841377707984530541441280581130932376007510755721209220697198346695288721854288900957497740875743668491890762125171463527230126616912632835541730896,
  103525237480339281255266086297493234774394117987279612319640617078904905979249287809148059703256688507015109669869873763736825401148649041917373516456453193910313687480866453232201758046914708291097534522230555410558298395146416400951328933797267828724518044539306642391321574969845203334361733991151195852832649147506624593171679513636556853261947138210981064582125114602876437973386423391758758819447558807935036,
  909787637288924081778364008105455657547350263454888592684371936154609557893948302893416796714762727992083832735734526898584023736577633959625296300282880487877790779421591444415492496182838656598270897331070314321702323022793249549855504937579368440155702163904384897780757842765585204278825182620389152239283034044159656572065764650145723340737157909358268409172564434745050027801841086226825045170304374981334459,
  394721309525542425921856249665543291338491846025626444192074836792872191762520578932948402541430147305449519432265103629741840130321386995697406655250287823896648371375835625720531483258255468748353388701174354095166194413494633474096908050164791493406946076767138827015607178538310162862036057998019674066503916491068930873323297038735061562758267643733507904400645037775171173864585691867719708199482542397696983,
  613504540828731614421297586562514891415532965029419014790178634698425061284089761017908197695557290547733075075695998656664472911391503495807002252526036367482498552761471426799746369477327892531614851289917890908692935386097520725368461731115961849594606696071802939405665813979142257016191691330031062678626252294879232743728460404181164757766045165226317400707788833335926174866792313487930272162691612608928443,
  307491570081512962291629702675190557459080320821384403698720700692212689969427863063135656128864558519846034506070539498982199926923012776399536209996611458695239738319384847249406836709934726003272995234530544185631981619559252569921245847539742996541637748296370334732945485363722571520374379759040898228336776040106538451116974555434450078549231736145202663628796216197101351732683641450555871932569189073381000,
  511665005040327491877138477518211154403960669373517419030362349325372091061002896147407661617354403100868233157604868194264516045808067856550214013066159835203786619111807793021641238029787203195041813491320601439461060562705555026230817948424140314003827997104352621301277620862786020844383555388078555953418147721392131460455578257416369608227474506402915002827099616771720812338376948708230456655831518562539330,
  745631603175847226794930124011198969967647301246930439266177572621054181917797841210881018219148198223250507449781207118258377468512160841042787284239101651096693562100789256952269969378761326426194830686754714444854748577751509853863264443355284883127454743663438922046701825318295197203173405862918805929880695611494257786076946332355569490937150102867486135657686138283550635658244251486845979332280534954863323,
  671232343540440528910897718609230535468936055635544929866295276514950414151172102937452364647449746511993959251004780462914442754305208423154044911691702909522714047144653429461688695907316754344605545718084494857929824027417164662044715495561569482612454145697745621314310531736387272930343419377506145439078867465116680110663676668715700344302884996082726977507911014516014222646818072156291890654243121340604490,
  877064964862310767053333616352634990082218285382567144582317698226161294090233270122562159608219138563149622462404867918787698728420240853726415481409278484264637897092505261565155431099243045056956588875888437077190938107587734313769637320419973787554310530152541088565609262866549893850685318873458338782705466174131103969494591829269315766494140736479062779472609700846599500096100378465374613675149694905748809,
  383930821650475120418543368538380054743274468683637611425007996763293071161181104246463179713994275936610016434255519428392707090045448203036697243577242578351805476638375864871862425954148971049461134953983923969081987511317219169049501730459204863640255648439502478933280041781292224222289331332886887611962774391083820831366086361194888999207603249051177122111910035349985697715978423577056322677343917943201508,
  359233280887854384347090066043683255529499886243777782091100742592186392167533113722688546381339717316881512409821186836030305638018142725308332247865398454754823702387397783740283770174874690604189740289252742962776501665845963481819524151535130051377021984224397199004689101612208427363699946301852828740373610662589902441129934811144529229547960872374714474920406918384909700575721478067068865856178464085014718,
  371098144776691238317189189023604869663943748750228797395874237188956755362575298473183129640757546507513844575054053192763477890877368758226025071335578428230536379850632129122727795833054886182513287659796598037524831386675293854091089375020994872575578077002531123644317673173502687483515152817129196835024115067739078047166108425036819766137704211447084939875193300463651571755359657510514054545569063442211127,
  386949502535271663602929304097836376558772949721184010917698191563520737357731118118771672502225058546507233492968822058330171700335544860222731825165503596522280561607080271610492761436055094724406408332868763986718461182589766859081769825009164593117401759167287801819701120710386530208951367458003067638712638649817925885100114896822247399870781960800350682386296908529621876900455648475490229516850770296175444,
  420021504037661148542685108395649352544183228759839229038891948588090331639788818084872641175388838064010453448836610560561428551948441275225147006913281194346276297410523968321319109201591606063470350832197307825660155624151684989914037553952087723285659620132825134407188376120037441635998915987286247612245454129182906905352105973618940942710391272864265928463686855054866551239310983659738043679178314815651401,
  373948633963528224622508078013910043646920808753972477409035905829561855614609121823563032485740593338141948416763610168789439193383719787180059784023193362646126946010776655980912461544774240711305049602796558714177247355631701721993401317454056484599204076862285932326777228671064723067543087370857446792953274259101565823304704091486889015894960101780513919830606110067201304297984905919227340568550542570627624,
  649108802723933272794348811037568211605847342970841299114498863284164647689593653250499239934684607157606002837864162790672726010103205937135692476783791806723929232969806162708596876936757113377192264244225484903843964458614175404951890569170958449773085612354249876674752194446746588306873260676586990995034510254941659789051618384022399137857744442603159488305495614102977143173676428497393137175555354329190206,
  308906692693273357972392717596871214430651030060646273067346595268515218008507512216123595104226756305028119419972872879761008647825210589672343609875707462090706174117498409691429485510018919068298346579634873134749291294521896516207233576766467533677177935342873605906372576837467763973060251720454629770183664022709798122262273791655626131877715493753893915620092387876829298762834252554104925109012404778256770,
  611934583942494923798355720810875238212290580199395433968494360739519516439634822098157452817011785746613358601429774257986996972685371539395824209917879125074673304609763811297828109792332942485235797020117580284240324985236624169941060831838953677323863501265992532284632603774881525492339948357179967596636099023680899770655725553621227624991335267937521085394397036119916327522958623423529879813558267254963294,
  615204845262065391418525263036279079798326316929169637109932471365740178638012303917270834100502102433560460119467165437927385394302404317608283904453797423380623164926658141251744315966257844858001365738131724568621480794431186307529042011569462165772815377199106380351719356543099225855751882603558393358105532599595677145430594590969195406750438956714048323270599159620199367671352561455009150923673985860583204,
  410156095839039400248335571471752650694307895625786656472676842829208438208224154246252807199301622121221897197386030441434308999909448568001526151728202658003783702506097215994386059898443329561998164251422988999406322462451294687266380426867633070270707232534211481225869635632335224498366887530914843135789565314607010442473724533825701982885472009234560790068854373085729426433424267507688742692519147455977675,
  392812393895059075523623576897098699390250958536142344203828011273799772572570093436826157772428499682033173879114042687908145085655004211600223814044508413811640070586486865812553862897983463829096525017706400900230930663463809272755804693931723150835355680979158470615658162985393436459041850832644420174030776348383307602247834197566355541435370309601334468444453082082625081455787069923564685887605092724991549,
  17296923134629865675561003]

private def model_packet0 : ClippedChartReplay 64 385 31 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 436779404140774765691121339017489356333520967942724686398943193789802986001616494277078708576600263705595862735798785282940539553326300238482637234364358961439243853740188915189873282797349061790733846963569005487609563532783969811239825766093056 (-75092994888483148857/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949617528889164091217333914986882587414362291400564972591298391207833665695005637637695011324684893485994422640533192039088190380737781634286381136459467961512541922941688334360345287260471671353019487323480553059032944047426097261363081653178498 (-932116276813395563691/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1665207907442382974476519916712463560007485951265915384162599581381867278060175746702561088040306373982439308412151374317653029436610439462596358148211888341062468590236705960705735681749899557251437715001409007334964052099159275471899154003607682 (-469685722374173233011/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 400443752539335551844714197486393697622852496815407057243843896168041531887331877334947494194669258196528696037111634799860762078406139715190501395539596698168893640008738302808258016240594313315883662004608852468683307359620192604226361418051840 (-939039837211622537421/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230200997700490725656233958599957270703325400863413939263333965322842781817883408265899754825618137992751146013466683981021970557110451035793421411801680561619110032333756286868286333382894866791454886190738853644655473747491258674860564716355840 (-376213800782434427019/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 375611858415839977350870302593626249566104364277800145028808526915839557573625334473295825432691772148397063933319851451946388914849356899321819536021585858307529431032583071777929858231247445473409803080846286128365968449454300629654047704809728 (-1878548092694993677179/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1593279801332525646141825756706485777732311252798013490009468894812329251757625728977571870958893326198720963137087085646169181552368967630613588743818870762040334467669618873216442166783848528027952773168900438701065844715356183401638521623970048 (-1882971846425795218377/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 639393664651330632735098370038974834802341895008413244273081209084096687600033109570877353447573696107376813781035201781133543645002563479620623000080550857296384244219093108700120219806517182558469500735217851193824801301497888296416098449035520 (-939759208900833454839/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 481853150046395211884594236812735770781741467103888499179449167967111134660245926385014790518092271260437217903879743021082238142070606704067395405918354441374118362385815257583779415521598286120301875620744029377264933682899880480343409791885568 (-941273820777156529449/250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1899920582898527914175245320384457303632172574037580733949250354039856910165336621414132098823210083402357308360500001199431951132743498046809693544333446706826463711567327557808607941612811916788585223177453884209046511804031712946269298316181765 (-470603581408639653489/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1687098373699174196077018874463182013319898011781133994961608672168879037613691445802842280291658379851902534089818969021755387546344928218838431691056917355247624241398961432966602402645885582855855467559557139728119584470935719373972925467476229 (-187792200152338892301/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1892126273105913090736879948503913529222478385263821667809647582664497731936300928067338717609865499966281602407071216906940130097077952354445107511905860478935856551948965044176544591671041518507354120330158875414879360030915173541835692294824066 (-373783574787546013809/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803706604487661425495134384505843753990187212346588946846472461569833596255228958098090706333689977247765283576079868921436784536765971526228937889830568189552984020894820245537830198643978554272387687087914615290191866188593529544706529006985485 (-376180433141224307367/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1500656652881490055704612850123720333538656944400147140682192242936330845658508870456309929538402220819690236430670368213416010563509188138983542115591574828939548938513643730923883197515415117398117735217011431988682375387615303306898767263174926 (-37591220901452216289/10000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2576754340417026661997717298907649882734994581374100259313726043225589678902891357923385642100860291999717378032013634001176841745572097079575918206111061109942625064332439939728150259611497861727857447806364674935652344076053162247363465107206274 (-470614019444451451779/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2616253339740514172789891108796214520819159837762657461594372784581752311960203689728265227937426746170220364569729441197712835736622546959212506913262799075648700232796953222844356816572535461496385357399088492791252327738224850563044864688365698 (-37658399813090013453/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2454786510699593061869633635249779684828844938701752209220176907738778125878798389838560663336805006843149678822751944896295918305251997996983502169975315792012314536095053266620720024836110239787855073647405275008059505834287519393487371886547074 (-941095175371641144981/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2549021807921365079127473464585801907953015381098889420984360248961938821646579088430048480137646134289025242716262644748012074537362227508017135012413221205430918785831218997414126129877248647747254398235238397243233918634155503218521170808230018 (-37568053748276423883/10000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1729013903128227713099516510954090176703078971752324997568969319997378487566224750416699492754118677380344924154524003912623697781412431926173303665834164298287233559164428314280076995337417541941153300967166077277771003910064936798512793110851714 (-468246848191110975603/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1236355158271136728919302683926181544595690339701234090374431861710599960950359473664545962677393043007091438513438163825718685182769831067098336836366796412733637979209369785504488303942059605677043918511671580902508368450442021806868426055684226 (-941499713754914856273/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270749037185244729759999990516840882006064435855134602420106750350741856393331190071897553940095940336924501618201884618836443151990671494922351920374688247118222237535314160259044701461545758381622442935332617508427936470485856288159275020857473 (-18762230049523595409/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2452144414168289509083315551384013869276445449494207505268605134214041551077604781606831022911039810510681743810896307108609210763027415233417533050845948518911794365138855864178125895370291118766130537749685200226587547269231696604553569522262146 (-468882374968085060211/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2785864445144050560581212366762786773380912126021392060674123399424285105810846741366651348742146065904371144418854951772602270764422259868290892643264128953286058023675204234194681660462058344605369773972920029522126775509994783299028585643765890 (-371893636900091332107/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2590761234047369357427141033936589914147465670515365640941022685191728296985817965516508283515321756289419573762844084128341355214521813838775491101212319985268799794199122337376212588537867487939167303530933005072648089943037676083145029729599618 (-1882752925064097962793/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1437957729920022585169273858073584949114735150837598211901330472797187609538546112395040275375682397787026383686611907465628364071295105302195757120395817218318187831977427809737493206854269516911133110511702033585148122239387677530176679559856389 (-470662117113317916177/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2731772991125901687098351250797965957530409419352041450866487917627896912858392495807276927609647015755945669347208004514653901895819018141546122589882486026001111052613370988014153623736298950081569642619746060910799731350220471583244998357602434 (-1877242712936942486961/500000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1774023573582657615125064028624231619432599746729265586373532931327115481366160216676543450505417464811288499701982443610393549337681867953884060580741240840853819922539023550919316508042620296971287127777178323466653333762563018495784936482582658 (-36905400278100441663/10000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2131445478610991772878675583451315688885997475808040647393108760244165257357287372528644047098086526441224515297899099934876374039353783977407410716141978271364287398721449248920034783338168220982130141065382293905102984561829870532158429599793431 (-466668663630327604611/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2261741111369533449539779887382930160184451886000705975517831703254285414457950379406723977173666439090024560612464691294386506906155657556858047112478445621798010601259010409359801494134849148162972523489120727818737182238533266241277545115742338 (-470542856776843557237/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2158556401089306382640674823233412722655430507889952210860563551133213399868702959102677126373383186601849852148716600124718933709559407230899169870978313042641515976499442011209826353442850208432355248001698979326401591971066478060543706218266887 (-465224608163887605021/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2281792768458732896206362693926979306085008476747168350681447885497039793040051704970315066815543285739375870368558198651216556329786865987457797876170389550282763383432213636440498767636493083882873857597396651481089034548812148400284085426766087 (-47036917013792160729/12500000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3047770585804048973964349507489026042373181200676669788450338875434761861349733241036395101431892788714687996801865033509843152933808489047203841543502054111551650677120999981904345780963372199450082070552181125475340240731739860868663423601139842 (-1755161059008368799/500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2708613466278489826878051128853257963198030148440731562573455649387793785704989082020457203385388118505894691993471564619583015324670947570748004742909676438737249951225453240799264390402531020951908898098761753823624325682331421211665518033592450 (-185180048222478077673/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2732444819626945922890454531101483459292307272788034677332526848257688859405813805551818725912487950696471042478723835479763198801778243532577307477207614878249302709147048518884247223729322542296203077221886561915210962507767788659996938642239618 (-234533851304000884083/62500000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3200987101424713004288638410900943852529429983546982567619405116004213903370169484274536404729959021276854624726652008196908546073023530764567909255719841519370985349668545291508363760537949723282090082988992426039671033857890964998051097055080578 (-1843395996819924321/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230118640651641494654817377952350922623319369901403117359808770141536727657782096683106923421013459252003143152887417802672536583853797185628772232453886062889242876084309469331604916790212220919776449566825183714597803136793270631343180124647554 (-58130385120180850401/15625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 927573397086620890230308496184190717387592371751180732700096414617468088474251781324372689601621522521304608899400880967634294079110711355415071749033338588566091336358341216391151212525502390266662431068969959099897167138992349854664382356459801 (-235382210407317216171/62500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2178173829785495980740248822387343127635909535274670442790224428529975555448489064359254549591282629409618264451532113822380339760508400824325280649293784627205107341062534624871980205095354317774234625160429287025568382141090527918285387539284098 (-938390391109467284517/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1569985874319201042879934451224189606203227460643238615831829405671515414660952308890465322939065679313493948864294855886811695742137678108083213002075779864924076160043537565254279914883407563345827270810587485557223829309332233764641280927830146 (-187738436364236593539/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3224064291922037222925134241563569014645399353496047496449010252444109260786988031464488168775415382598862865286839782475685406245807660300928022072180816587817174993870042558087409011019109660399400544870595704737206368816416676831131110822547586 (-232085718114176431383/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2196855340143394956601947417307390287388067905619736391231265249452613981320545250035978866578330438620391324586082048328906751692633484959081635402996152598885048483990148648276993091324563191025349470775023939902466211544260691107565375876120706 (-469538294238978328137/125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1801870764670246019124084181549154720187566156587753955460653991275917403891683621881151406837470106411645450251717983587318109453189365578979013920538343743309297838401331737331612286800059799158483643300607991888416693757546513247929938030891269 (-93547502934750182187/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1826991519262728863768605430703281285159312809018529225020232827579155566773542583714565143100878011629381632235842503787856086458952953433497217969235944756434156930364101795264184104158523043485312899019799569539842900214953107691045605605421317 (-932634717110321091999/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3117092800617218614517219370111834143694122497204350961786939372980485960310640011745660982295117771965350737594151794395911633611211741266843781332776025368399205646386640892636952462147055712044607764421020618489683703452363002393035292929589378 (-470072475554326159539/125000000000000000000:ℚ) true)))))))
  (.leaf (decodeClippedLeaf 16 1764335052799408641087671717204496083181320323573089585944780552766729009623783892273748168329906241439443465661634586330176535246543069632306427744693952106912055472104403412741604139960193036476114945306032645805848829394116436054135246816174210 (-233542947455135737533/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 515098072770468921522055854494366993997018862966073496970511513361139767706963493015312212796045563656781371647353415532221094405221990389495711036281738888513015939721094085086012501133251582837111008197128219225982466402106071177251702192423168 (-468873715263975536469/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 991195423296139894454080038580296154475282446526826119157488977449481527743082984508309055826238488576233163406408614866849296412033926095804122766583297469363193856738368182399273155895886961198870888155650520421398099951371237916421498701959297 (-940037988034562649363/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3061334421131643969215898364143431111449407341001233673816293838800655882747350702390112548657980829150841038277229546352451971179381356468764211479334308940320254802106464591186901897386906143187308066167654056245682663141758269994112074938609794 (-1880707599948556034211/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2633194211815186561710652709592407844351034696558355233715432805409926654914462385365863093342623748372831189643623473819345061009768601942674012381059758524467274170739116396121013273810558319780240530242729441303726764500838730025512960770105474 (-117232168130483732781/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197501006175954421471341213445148015047258139088688168066181359458873979684371210114311415389313916532816616708135382094088492842697170630025423693218450110971960283498822487987985562832265917395398264942932628734719893559393240278047469450854530 (-468468233719670921481/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1052955302287551837140525683449345515140756150276436651747510286640778817973031081025875518530754583217263641574338501415252649282477992051667917780368468445649589137553639320271804086961440857472084536742901638072128170762702991304226254961529088 (-1881570367330902476769/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 644301635837106726982599991395843289581837988980769864750476306731791815859162893444812437565404850446483254618537819844595273924075880470039777678199932998068981566223127057251893899227968609067205848759703677510354179787360385757921999405420800 (-1882071360714057967869/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2880606876119761138889972182287836859604606420345286118747414581117859333367039284352353516127091486493436157709073747984482996471333992750059094863969399301030127283733768038009239572470794159459214975559720962830162527627921465270524570654699650 (-235311818114195487147/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222224504320433873717563669740851875374232344281223895784470473699153141117793831193529895944087671008579998777733522360779837702935194976725827494202531849046423041213154120272569123332999151488005153663000771009059829331913111911587241370087680 (-939466781930295650811/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2511925064985048229168242550752131656618914629323390685644459659800901382920137706932529817390195740013883006600148636633058076999085886141622794730583141073902183048712153493112235845607678080205096675229348164880555033568538812204077904055095426 (-376205412370046001087/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734006515491602490911468630664984728947396267151268486408543143085302179572833047528730406639702978292297589247416691834489311813438831796468661248340432465359702296591257174178967801123989862026274455380982491927586781975316804935067106178957442 (-470565858281659329069/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3052867709805494798661241885509409942795587852205617839719506578382171223157107602389656566565663234472130363145909412940267574645930763349794915370773234244570498525000841906442537319208180309625496651144245292522680266112908900251216398871523458 (-187694689931545535091/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1295121333204568179619842278569579427319904762777916159276571027969457430278064089243436116061104584416067884933068565094181221831008810592981722774519324967703375149439728773541201362769145202731370860235539729647661294462462994008339379821969664 (-938576882643299254503/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2607939471807693394002032774320630882060676433755539051379332001718077112969270858238451833882424619992189010071313330976634329572418864939042492125922512032468323647023598477481653905469532175736831543931236480133287338983535870910059896789348613 (-934945188837553511907/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1302517046806298737171084088216970087625831094344063322509326679291335034384589852817797434954524397779781089334791094247426796341306170243144309730390383179635713614976674960648405974113429484870346004048890119094257945000649947270790967018217733 (-467417760985132850037/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1256505090432426813843497085455558356869138742312290203702522014312015998358535187395863347357856953777426644508304672466133662886700522567346918618928431808755129046741527757566378290921251669188675300825579041428136613315558556768207100070043909 (-939652621480717298247/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3157969239812792371978538785084030558969759416942490949025829654325931658146614073231104975164095243966469475932961847932911104492819858044790444669715440509561074937956226178092762024823916841522934130472600186447294035853814115964305741420105858 (-468687719147757166719/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3191142898132614749691549333526524292804736299097953686588827269277865249417316932879333853551253753229249895538700145274936237791886106975369793601745462986099208494512199585847876244726769607370152587872547555336110937954298281011607585646731392 (-468025162846164628191/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2079271912244100184253265064973449258153194052320999703449627162286081965822158853734134795390601617688632979062391986985596599494577490009234880741358393780498002898052300601906950921602494312377325814360269114191459141910240299082194547522711813 (-1881857744054728352571/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2349530887046260896721583297601570359503640247823348532723234764354501012878469305112395304593671709460713687101499116424076936871713218220435524337397652488259065605267751865263634794052721302789366860679943827882363138562158516090847670976966786 (-940644325372516557447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152435748221794235255083381927549149325193781374299068613496289047934520865974874161177069394123849049633854237175882693263140821381749905917988130864213675254413798462762786419416766290632600923692257886025562530980058369515086389560709278859526 (-117391954804212934713/31250000000000000000:ℚ) true)))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1856392696323286833427628668311905413916659573993642243108701099131354348393736336225716228767832472806887165653133958710688678512728966817299821366873900986390411847255732228930293013868753141955694685136307979457517487955365764489284633425850497 (-7454258907789097179/2000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3064823303402060012499093453265055492968583191628763738209213695231468636354571382918624301334492968619167087269026510559571202298355400785845468955768968555870347665464825664209113929297853885233057477221587707338223359674077233471483932864659586 (-441245368271089617/125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3244186379913683786956159620784537763348937911007158704775646190069034696573250456404434720090668211438358783401227608874718628357666978952067182261891193937889214281022920299607449560459128720547305456485201171964929272101562026907910866119680130 (-934136864296616598879/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2794458447823846051930773740017872918442592571105105922219559016936482676115041383617658025206280365218886553080811919417759690465408349449495597181387332249953889392066328258507324439193740758777752443956028798064861441531780254887420431718412567 (-58639736576972986983/15625000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3230331157564757473188792811096318223730573280097596413392226929623497425772254495688064882611556107924358909909643211634482580576955005566058872145135475021344695880274305589168154770159574917704616603489591054728339292952713210758072668168097922 (-930147370680099725433/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695557650300499392030236216945849982667824150326766781178123689356047988199661261928478578073004996324844879658383320104035586233234286888127424952659035699187273559065977441530973258199124127201860089756637149103708044221252238974401447078928514 (-14705288396016084723/3906250000000000000:ℚ) true)))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤385) (j : Fin n) :
    Fin 385 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough385 : ∀ j : Fin 1,((model_packet0.core.support (supportIndex_packet0 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320_packet0 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384_packet0 offset
    rwa [atIndex] at valid
  by_cases h385 : j.val<385
  · let offset : Fin 1 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet0 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough385 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 436779404140774765691121339017489356333520967942724686398943193789802986001616494277078708576600263705595862735798785282940539553326300238482637234364358961439243853740188915189873282797349061790733846963569005487609563532783969811239825766093056 (-75092994888483148857/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949617528889164091217333914986882587414362291400564972591298391207833665695005637637695011324684893485994422640533192039088190380737781634286381136459467961512541922941688334360345287260471671353019487323480553059032944047426097261363081653178498 (-932116276813395563691/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1665207907442382974476519916712463560007485951265915384162599581381867278060175746702561088040306373982439308412151374317653029436610439462596358148211888341062468590236705960705735681749899557251437715001409007334964052099159275471899154003607682 (-469685722374173233011/125000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 400443752539335551844714197486393697622852496815407057243843896168041531887331877334947494194669258196528696037111634799860762078406139715190501395539596698168893640008738302808258016240594313315883662004608852468683307359620192604226361418051840 (-939039837211622537421/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230200997700490725656233958599957270703325400863413939263333965322842781817883408265899754825618137992751146013466683981021970557110451035793421411801680561619110032333756286868286333382894866791454886190738853644655473747491258674860564716355840 (-376213800782434427019/100000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 375611858415839977350870302593626249566104364277800145028808526915839557573625334473295825432691772148397063933319851451946388914849356899321819536021585858307529431032583071777929858231247445473409803080846286128365968449454300629654047704809728 (-1878548092694993677179/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1593279801332525646141825756706485777732311252798013490009468894812329251757625728977571870958893326198720963137087085646169181552368967630613588743818870762040334467669618873216442166783848528027952773168900438701065844715356183401638521623970048 (-1882971846425795218377/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 639393664651330632735098370038974834802341895008413244273081209084096687600033109570877353447573696107376813781035201781133543645002563479620623000080550857296384244219093108700120219806517182558469500735217851193824801301497888296416098449035520 (-939759208900833454839/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 481853150046395211884594236812735770781741467103888499179449167967111134660245926385014790518092271260437217903879743021082238142070606704067395405918354441374118362385815257583779415521598286120301875620744029377264933682899880480343409791885568 (-941273820777156529449/250000000000000000000:ℚ) true))))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 1899920582898527914175245320384457303632172574037580733949250354039856910165336621414132098823210083402357308360500001199431951132743498046809693544333446706826463711567327557808607941612811916788585223177453884209046511804031712946269298316181765 (-470603581408639653489/125000000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1687098373699174196077018874463182013319898011781133994961608672168879037613691445802842280291658379851902534089818969021755387546344928218838431691056917355247624241398961432966602402645885582855855467559557139728119584470935719373972925467476229 (-187792200152338892301/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1892126273105913090736879948503913529222478385263821667809647582664497731936300928067338717609865499966281602407071216906940130097077952354445107511905860478935856551948965044176544591671041518507354120330158875414879360030915173541835692294824066 (-373783574787546013809/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803706604487661425495134384505843753990187212346588946846472461569833596255228958098090706333689977247765283576079868921436784536765971526228937889830568189552984020894820245537830198643978554272387687087914615290191866188593529544706529006985485 (-376180433141224307367/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1500656652881490055704612850123720333538656944400147140682192242936330845658508870456309929538402220819690236430670368213416010563509188138983542115591574828939548938513643730923883197515415117398117735217011431988682375387615303306898767263174926 (-37591220901452216289/10000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree0_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 2576754340417026661997717298907649882734994581374100259313726043225589678902891357923385642100860291999717378032013634001176841745572097079575918206111061109942625064332439939728150259611497861727857447806364674935652344076053162247363465107206274 (-470614019444451451779/125000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2616253339740514172789891108796214520819159837762657461594372784581752311960203689728265227937426746170220364569729441197712835736622546959212506913262799075648700232796953222844356816572535461496385357399088492791252327738224850563044864688365698 (-37658399813090013453/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2454786510699593061869633635249779684828844938701752209220176907738778125878798389838560663336805006843149678822751944896295918305251997996983502169975315792012314536095053266620720024836110239787855073647405275008059505834287519393487371886547074 (-941095175371641144981/250000000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 2549021807921365079127473464585801907953015381098889420984360248961938821646579088430048480137646134289025242716262644748012074537362227508017135012413221205430918785831218997414126129877248647747254398235238397243233918634155503218521170808230018 (-37568053748276423883/10000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1729013903128227713099516510954090176703078971752324997568969319997378487566224750416699492754118677380344924154524003912623697781412431926173303665834164298287233559164428314280076995337417541941153300967166077277771003910064936798512793110851714 (-468246848191110975603/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1236355158271136728919302683926181544595690339701234090374431861710599960950359473664545962677393043007091438513438163825718685182769831067098336836366796412733637979209369785504488303942059605677043918511671580902508368450442021806868426055684226 (-941499713754914856273/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270749037185244729759999990516840882006064435855134602420106750350741856393331190071897553940095940336924501618201884618836443151990671494922351920374688247118222237535314160259044701461545758381622442935332617508427936470485856288159275020857473 (-18762230049523595409/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2452144414168289509083315551384013869276445449494207505268605134214041551077604781606831022911039810510681743810896307108609210763027415233417533050845948518911794365138855864178125895370291118766130537749685200226587547269231696604553569522262146 (-468882374968085060211/125000000000000000000:ℚ) true))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2785864445144050560581212366762786773380912126021392060674123399424285105810846741366651348742146065904371144418854951772602270764422259868290892643264128953286058023675204234194681660462058344605369773972920029522126775509994783299028585643765890 (-371893636900091332107/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2590761234047369357427141033936589914147465670515365640941022685191728296985817965516508283515321756289419573762844084128341355214521813838775491101212319985268799794199122337376212588537867487939167303530933005072648089943037676083145029729599618 (-1882752925064097962793/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1437957729920022585169273858073584949114735150837598211901330472797187609538546112395040275375682397787026383686611907465628364071295105302195757120395817218318187831977427809737493206854269516911133110511702033585148122239387677530176679559856389 (-470662117113317916177/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2731772991125901687098351250797965957530409419352041450866487917627896912858392495807276927609647015755945669347208004514653901895819018141546122589882486026001111052613370988014153623736298950081569642619746060910799731350220471583244998357602434 (-1877242712936942486961/500000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true packedTree10_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree9_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree8_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 1774023573582657615125064028624231619432599746729265586373532931327115481366160216676543450505417464811288499701982443610393549337681867953884060580741240840853819922539023550919316508042620296971287127777178323466653333762563018495784936482582658 (-36905400278100441663/10000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2131445478610991772878675583451315688885997475808040647393108760244165257357287372528644047098086526441224515297899099934876374039353783977407410716141978271364287398721449248920034783338168220982130141065382293905102984561829870532158429599793431 (-466668663630327604611/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2261741111369533449539779887382930160184451886000705975517831703254285414457950379406723977173666439090024560612464691294386506906155657556858047112478445621798010601259010409359801494134849148162972523489120727818737182238533266241277545115742338 (-470542856776843557237/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2158556401089306382640674823233412722655430507889952210860563551133213399868702959102677126373383186601849852148716600124718933709559407230899169870978313042641515976499442011209826353442850208432355248001698979326401591971066478060543706218266887 (-465224608163887605021/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2281792768458732896206362693926979306085008476747168350681447885497039793040051704970315066815543285739375870368558198651216556329786865987457797876170389550282763383432213636440498767636493083882873857597396651481089034548812148400284085426766087 (-47036917013792160729/12500000000000000000:ℚ) true))))

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3047770585804048973964349507489026042373181200676669788450338875434761861349733241036395101431892788714687996801865033509843152933808489047203841543502054111551650677120999981904345780963372199450082070552181125475340240731739860868663423601139842 (-1755161059008368799/500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2708613466278489826878051128853257963198030148440731562573455649387793785704989082020457203385388118505894691993471564619583015324670947570748004742909676438737249951225453240799264390402531020951908898098761753823624325682331421211665518033592450 (-185180048222478077673/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2732444819626945922890454531101483459292307272788034677332526848257688859405813805551818725912487950696471042478723835479763198801778243532577307477207614878249302709147048518884247223729322542296203077221886561915210962507767788659996938642239618 (-234533851304000884083/62500000000000000000:ℚ) true)))

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 true packedTree18_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3200987101424713004288638410900943852529429983546982567619405116004213903370169484274536404729959021276854624726652008196908546073023530764567909255719841519370985349668545291508363760537949723282090082988992426039671033857890964998051097055080578 (-1843395996819924321/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230118640651641494654817377952350922623319369901403117359808770141536727657782096683106923421013459252003143152887417802672536583853797185628772232453886062889242876084309469331604916790212220919776449566825183714597803136793270631343180124647554 (-58130385120180850401/15625000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 927573397086620890230308496184190717387592371751180732700096414617468088474251781324372689601621522521304608899400880967634294079110711355415071749033338588566091336358341216391151212525502390266662431068969959099897167138992349854664382356459801 (-235382210407317216171/62500000000000000000:ℚ) true)

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2178173829785495980740248822387343127635909535274670442790224428529975555448489064359254549591282629409618264451532113822380339760508400824325280649293784627205107341062534624871980205095354317774234625160429287025568382141090527918285387539284098 (-938390391109467284517/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1569985874319201042879934451224189606203227460643238615831829405671515414660952308890465322939065679313493948864294855886811695742137678108083213002075779864924076160043537565254279914883407563345827270810587485557223829309332233764641280927830146 (-187738436364236593539/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3224064291922037222925134241563569014645399353496047496449010252444109260786988031464488168775415382598862865286839782475685406245807660300928022072180816587817174993870042558087409011019109660399400544870595704737206368816416676831131110822547586 (-232085718114176431383/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2196855340143394956601947417307390287388067905619736391231265249452613981320545250035978866578330438620391324586082048328906751692633484959081635402996152598885048483990148648276993091324563191025349470775023939902466211544260691107565375876120706 (-469538294238978328137/125000000000000000000:ℚ) true))))

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1801870764670246019124084181549154720187566156587753955460653991275917403891683621881151406837470106411645450251717983587318109453189365578979013920538343743309297838401331737331612286800059799158483643300607991888416693757546513247929938030891269 (-93547502934750182187/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1826991519262728863768605430703281285159312809018529225020232827579155566773542583714565143100878011629381632235842503787856086458952953433497217969235944756434156930364101795264184104158523043485312899019799569539842900214953107691045605605421317 (-932634717110321091999/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3117092800617218614517219370111834143694122497204350961786939372980485960310640011745660982295117771965350737594151794395911633611211741266843781332776025368399205646386640892636952462147055712044607764421020618489683703452363002393035292929589378 (-470072475554326159539/125000000000000000000:ℚ) true)))

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree29_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false packedTree27_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree26_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree25_packet0 packedTree30_packet0

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree30OK_packet0⟩

private def packedTree32_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 1764335052799408641087671717204496083181320323573089585944780552766729009623783892273748168329906241439443465661634586330176535246543069632306427744693952106912055472104403412741604139960193036476114945306032645805848829394116436054135246816174210 (-233542947455135737533/62500000000000000000:ℚ) true)

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 true packedTree31_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 515098072770468921522055854494366993997018862966073496970511513361139767706963493015312212796045563656781371647353415532221094405221990389495711036281738888513015939721094085086012501133251582837111008197128219225982466402106071177251702192423168 (-468873715263975536469/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 991195423296139894454080038580296154475282446526826119157488977449481527743082984508309055826238488576233163406408614866849296412033926095804122766583297469363193856738368182399273155895886961198870888155650520421398099951371237916421498701959297 (-940037988034562649363/250000000000000000000:ℚ) true))

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 3061334421131643969215898364143431111449407341001233673816293838800655882747350702390112548657980829150841038277229546352451971179381356468764211479334308940320254802106464591186901897386906143187308066167654056245682663141758269994112074938609794 (-1880707599948556034211/500000000000000000000:ℚ) true)

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree36_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2633194211815186561710652709592407844351034696558355233715432805409926654914462385365863093342623748372831189643623473819345061009768601942674012381059758524467274170739116396121013273810558319780240530242729441303726764500838730025512960770105474 (-117232168130483732781/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197501006175954421471341213445148015047258139088688168066181359458873979684371210114311415389313916532816616708135382094088492842697170630025423693218450110971960283498822487987985562832265917395398264942932628734719893559393240278047469450854530 (-468468233719670921481/125000000000000000000:ℚ) true))

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1052955302287551837140525683449345515140756150276436651747510286640778817973031081025875518530754583217263641574338501415252649282477992051667917780368468445649589137553639320271804086961440857472084536742901638072128170762702991304226254961529088 (-1881570367330902476769/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 644301635837106726982599991395843289581837988980769864750476306731791815859162893444812437565404850446483254618537819844595273924075880470039777678199932998068981566223127057251893899227968609067205848759703677510354179787360385757921999405420800 (-1882071360714057967869/500000000000000000000:ℚ) true))

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2880606876119761138889972182287836859604606420345286118747414581117859333367039284352353516127091486493436157709073747984482996471333992750059094863969399301030127283733768038009239572470794159459214975559720962830162527627921465270524570654699650 (-235311818114195487147/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222224504320433873717563669740851875374232344281223895784470473699153141117793831193529895944087671008579998777733522360779837702935194976725827494202531849046423041213154120272569123332999151488005153663000771009059829331913111911587241370087680 (-939466781930295650811/250000000000000000000:ℚ) true))

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2511925064985048229168242550752131656618914629323390685644459659800901382920137706932529817390195740013883006600148636633058076999085886141622794730583141073902183048712153493112235845607678080205096675229348164880555033568538812204077904055095426 (-376205412370046001087/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734006515491602490911468630664984728947396267151268486408543143085302179572833047528730406639702978292297589247416691834489311813438831796468661248340432465359702296591257174178967801123989862026274455380982491927586781975316804935067106178957442 (-470565858281659329069/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3052867709805494798661241885509409942795587852205617839719506578382171223157107602389656566565663234472130363145909412940267574645930763349794915370773234244570498525000841906442537319208180309625496651144245292522680266112908900251216398871523458 (-187694689931545535091/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1295121333204568179619842278569579427319904762777916159276571027969457430278064089243436116061104584416067884933068565094181221831008810592981722774519324967703375149439728773541201362769145202731370860235539729647661294462462994008339379821969664 (-938576882643299254503/250000000000000000000:ℚ) true))

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 true packedTree38_packet0 packedTree39_packet0

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet0,packedTree39OK_packet0⟩

private def packedTree41_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree37_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree36_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree41OK_packet0⟩

private def packedTree43_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2607939471807693394002032774320630882060676433755539051379332001718077112969270858238451833882424619992189010071313330976634329572418864939042492125922512032468323647023598477481653905469532175736831543931236480133287338983535870910059896789348613 (-934945188837553511907/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1302517046806298737171084088216970087625831094344063322509326679291335034384589852817797434954524397779781089334791094247426796341306170243144309730390383179635713614976674960648405974113429484870346004048890119094257945000649947270790967018217733 (-467417760985132850037/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1256505090432426813843497085455558356869138742312290203702522014312015998358535187395863347357856953777426644508304672466133662886700522567346918618928431808755129046741527757566378290921251669188675300825579041428136613315558556768207100070043909 (-939652621480717298247/250000000000000000000:ℚ) true)))

private theorem packedTree43OK_packet0 : packedTree43_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree44_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 3157969239812792371978538785084030558969759416942490949025829654325931658146614073231104975164095243966469475932961847932911104492819858044790444669715440509561074937956226178092762024823916841522934130472600186447294035853814115964305741420105858 (-468687719147757166719/125000000000000000000:ℚ) true)

private theorem packedTree44OK_packet0 : packedTree44_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree45_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3191142898132614749691549333526524292804736299097953686588827269277865249417316932879333853551253753229249895538700145274936237791886106975369793601745462986099208494512199585847876244726769607370152587872547555336110937954298281011607585646731392 (-468025162846164628191/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2079271912244100184253265064973449258153194052320999703449627162286081965822158853734134795390601617688632979062391986985596599494577490009234880741358393780498002898052300601906950921602494312377325814360269114191459141910240299082194547522711813 (-1881857744054728352571/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2349530887046260896721583297601570359503640247823348532723234764354501012878469305112395304593671709460713687101499116424076936871713218220435524337397652488259065605267751865263634794052721302789366860679943827882363138562158516090847670976966786 (-940644325372516557447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152435748221794235255083381927549149325193781374299068613496289047934520865974874161177069394123849049633854237175882693263140821381749905917988130864213675254413798462762786419416766290632600923692257886025562530980058369515086389560709278859526 (-117391954804212934713/31250000000000000000:ℚ) true)))

private theorem packedTree45OK_packet0 : packedTree45_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree46_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree44_packet0 packedTree45_packet0

private theorem packedTree46OK_packet0 : packedTree46_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK_packet0,packedTree45OK_packet0⟩

private def packedTree47_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree43_packet0 packedTree46_packet0

private theorem packedTree47OK_packet0 : packedTree47_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK_packet0,packedTree46OK_packet0⟩

private def packedTree48_packet0 : ClippedChartTree 385 31 4 :=
  .split 0 false packedTree42_packet0 packedTree47_packet0

private theorem packedTree48OK_packet0 : packedTree48_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet0,packedTree47OK_packet0⟩

private def packedTree49_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree35_packet0 packedTree48_packet0

private theorem packedTree49OK_packet0 : packedTree49_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree48OK_packet0⟩

private def packedTree50_packet0 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree34_packet0 packedTree49_packet0

private theorem packedTree50OK_packet0 : packedTree50_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet0,packedTree49OK_packet0⟩

private def packedTree51_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 1856392696323286833427628668311905413916659573993642243108701099131354348393736336225716228767832472806887165653133958710688678512728966817299821366873900986390411847255732228930293013868753141955694685136307979457517487955365764489284633425850497 (-7454258907789097179/2000000000000000000:ℚ) true)

private theorem packedTree51OK_packet0 : packedTree51_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52_packet0 : ClippedChartTree 385 31 4 :=
  .leaf (decodeClippedLeaf 16 3064823303402060012499093453265055492968583191628763738209213695231468636354571382918624301334492968619167087269026510559571202298355400785845468955768968555870347665464825664209113929297853885233057477221587707338223359674077233471483932864659586 (-441245368271089617/125000000000000000:ℚ) true)

private theorem packedTree52OK_packet0 : packedTree52_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3244186379913683786956159620784537763348937911007158704775646190069034696573250456404434720090668211438358783401227608874718628357666978952067182261891193937889214281022920299607449560459128720547305456485201171964929272101562026907910866119680130 (-934136864296616598879/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2794458447823846051930773740017872918442592571105105922219559016936482676115041383617658025206280365218886553080811919417759690465408349449495597181387332249953889392066328258507324439193740758777752443956028798064861441531780254887420431718412567 (-58639736576972986983/15625000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3230331157564757473188792811096318223730573280097596413392226929623497425772254495688064882611556107924358909909643211634482580576955005566058872145135475021344695880274305589168154770159574917704616603489591054728339292952713210758072668168097922 (-930147370680099725433/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695557650300499392030236216945849982667824150326766781178123689356047988199661261928478578073004996324844879658383320104035586233234286888127424952659035699187273559065977441530973258199124127201860089756637149103708044221252238974401447078928514 (-14705288396016084723/3906250000000000000:ℚ) true))))

private theorem packedTree53OK_packet0 : packedTree53_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree54_packet0 : ClippedChartTree 385 31 4 :=
  .split 2 false packedTree52_packet0 packedTree53_packet0

private theorem packedTree54OK_packet0 : packedTree54_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK_packet0,packedTree53OK_packet0⟩

private def packedTree55 : ClippedChartTree 385 31 4 :=
  .split 1 false packedTree51_packet0 packedTree54_packet0

private theorem packedTree55OK : packedTree55.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK_packet0,packedTree54OK_packet0⟩

private def packedTree56 : ClippedChartTree 385 31 4 :=
  .split 0 true packedTree50_packet0 packedTree55

private theorem packedTree56OK : packedTree56.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK_packet0,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 385 31 4 :=
  .split 2 true packedTree33_packet0 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 385 31 4 :=
  .split 1 true packedTree24_packet0 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree57OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree58 from rfl]
  exact packedTree58OK

private theorem numeric310Collision257S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision257S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision257S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_257 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 257).1 (representativePattern 257).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 257 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision257S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]]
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

private def supportWords_packet1 : Array ℕ := #[594776201596038393280579572165334300850396318785185123569989958965084529525904181423168388285424910995286119065200345105613905186829170304970525744366658984983622845983908883063107971493866543072830711748897287978227689864817114993164345253633170545959268228398575187731969544124749276441933920968397824913035343243089013503291585419303217700599501256970326600835918026027809684293809444736572492181735540895750468,
  595576770301496776830018220620496048116781671661736374588588196621800514038623749662603044403119031910739446058373178087945039766368298929351699992361314638341683023407053548867250376964500708230950204201933042241416637882507930510225013873461712590469416301104761448291590128503474628668571354849084045273802355614020083682819616225389761936668229152400026719976571978586727720050752017603321366411370361081125389,
  619247849323256946703817234486752117204805069185575818059908890929322428431727583768493487078936980252561285493004848830514774670708031189508305878387960262850137725928668749919995778564098932330750136132072997792072949872546922989502064551739211814503872337215904306334710106364256145377886002807777655098656197094285639405596945534815182333682244538175848024869115520890305829349519243165691597129853322166058564,
  597415646819828280003876668488293760955346909306759461922363886508726386575325344519387700421754146598724669372823735790661084311080202473595471544813142402100945750844870755486170855267537699764153730265011846464116751513584377329456905946185580192347582743911392149097524373438908185090438181902913065375540978810548596631412948918697472477159429778170538105997707263416682380873851829934100757044440451687490680,
  43955174673916330528573227710333774188618599969583239182153064724295609943299993840077850454982903383047505061128898914132448439527049154469205025896295014346463570352276455592965560026675548754594122103638975524089447838501163767549649250998684447725280686872027504500856625123145672123115920064263488773543127949071082874553398721649840495089560829103031143354132330792192066559434346652799600928124166611156785,
  98238373212305135636662581727421195138071731285850453005236532465188623788187306486562093489634164969497048092168896809869763601488485807174487338365511982476118715432615834695747359591715986551019829649096060455846659190999134842530380365797631474413099629643638790176567354505369068663003014789270114024528669527021194347778899157478687369656088945012003511626050697660809255414888092250854416126531128497725473,
  598209488073171962805258439540397615822963819031796093613345722352954724528527525125928235480327193870427682893293624388995366153689514398754361840206946282571784612456996200858303929823168971899801568294695517033145424703732518427892865075563669486342674652568078881765040441982104956039253016196258954932446356506461346501665785442172130506924309436190650351860672302689371247251297638801925697732551867316679605,
  78335624283584067709580330743992589967422409528303338021790450596673779449248923840345539496748421020788209222178777954370533050981338488592474355648350172346901082182186087458930465317115050545766232767845352707273795768400506104064428620926945595476983294528753920058154235635015107935260069145843793721506222273508144789768147646598158138932585808593616258423806208468539179327722886389943082850642453072510369,
  233447514229542237638927888643431323196511589435299826270916886704733016205252591890756125175008003860206433464148584745837154742139218829860661190004560412160617457251719229905518189625138566007315318318259072548631320170463679575841936008276487271828613097301035528779063460886669373100537729910893942350298488213934900976020354850638484556929282659250408537279442275858999231960519063403676228265809398477718065,
  620030478903704062262252831026818313422722335475810309145691973004394176557177313721429015648166692326295960018275303127548590700637731398274326619715356145467650080191174236057862473920750697994733320283063465756941605517224624826790670802134377163350028575703243903339993902505929848501121693991559113674677651799633373564893751392957596002288998289340128343743710719256755120810854950536488177382701055884975785,
  33719233512738804000833889717447596065176703099710468644381596845664427576628125412244379445119683203090889809554877065915243242735715390791210059325143631186811781752890812434477927951579215311061344528242344154025126230174700571292767493746511844132320055401037135882097177211892034149237572670532577186093123480991555921331197521205172012034140143038236531786190084901782972956138186455523838618290738554821,
  647933502187847304892969470612751572899023413971772140594491718135699945856706284394494190965228409858073052525773240677387933794125851481370032087446415941312322983755604600200605892067617690873237342523845571247283244232148992027253449451213521815104685174415455571041148795292576854756435370735877897874445736561667299771036428442190687855639598330464150952794810089594202501813701722538715125832278016277736166,
  578238450447443774781607319583382573340604053973723996051496652355402754811363105805461769584141908735279752749094028960031467271197265161016966091349945487686808039760485652524221643376271989618555019597267323956660229603170084550624793908398421770302213109811857239644141287746773079996151882277380264376966248769647236553576645473514982744425432518123365673896754307387372641812027106262879161035655446906098362,
  587541121787488852086396007556673293693461279534107753251540495154543161163237246091773174782463242779431745265045537034718591974011939007958361669487032128967019668661081564275323909896688763083215782172785606198682160185995192161367190172319134466634735051705213432925540787402687021594192270089130768435741832899841195873496117329479995989194127899492971312481004429359672395870633559202775914653611411750042746,
  640654259666145716215081055748827137994710823057444533379897238133762247257742303220695657238747887615708051499451196231512146529952156669124449924191807300151452241195884491931254562045906342757954739012562140191432962826718987275564614716925810511420842395244407344738048470720754943908653958889685371496956365403383028048065546197594911586698871026581441539662243873453100140264421507751017047746856745905559210,
  155886202785065584812577742521391681901258850959348335319781129917361937477236724912753539356269457336732248999233105563889503308215372051985125936101355814739732907051725061833160135130808249692659971505261114680267299352718903228397985457903825673867660215271317432356093524405613282021524245544158125053683120743130152934570836951862775223235875009568605451811689352959973182000339696768703517636593279144261997,
  138697003872348471282466018167106184907829762611591597493997461512991789567236424575717876602214337547405100042428185013598789198631536164597693048461462101481040790205637126149821016318536909659261472588528104788678068759198684964582020028328135506284780169604080113695221863185871289413041762628498875418834072672626002244083254787922731414222497280652965344108056985882314151732391365917604633186001553739451577,
  581551239546938399527045194610939337390272058124502032349177853290563494715000604824808853192087004925585364142645638221909212790188793592657541310894651984868636794720204418224347587680523641148798474247323801596666013538759925201363364893169200227926519108386513143952020694270661570676816434454351091378024527365311315532306051420231266912099973226802583006062977426282913392144609440607681962331114457905185292,
  478344521980829417441045504571577079669940973955811873836032738153177824944985719909511478286467167991099080584109238292293024873565238035639157716429099426253014062549169960038277690079356068362616521804979147233304643745612869614315791694919619212711001719573245577218599140454241347640627679573414969224888090788514695801384737693920093293224491388294920252311558048239348735074245515187178859193370871822878848,
  640849133781321617229466314728383030369447642274704738012725124636316697947425540078735586840003964455011200047716230840603390405484476956303487165131098219044231431845566056266026924234479789120330614680394614150134159087473463990928972682446269549567733784783311962447081214636956903989766159940848537169564986346497500082763542000060145275491166627781656328802137806806896949655827646101886064076968665258836194,
  734278827618140556643467727116608773108568948471667040752266996431201647305220284986412371495641486350049298186776687818978777656017663387813046076659656573110899740889231734603989526239076583240809719727910906849308879826282188927173057689149169874326038960714167367895073966803603645421608943026820837746595275341651214932883672928199442767291290623508145444678966017026933448043270189221758020586487955394796655,
  110232201561932876370554214919921356520662508296398914383878041781312093557560421213347393327671810252839211730146781547899211965886985341162175465994605001502447737034746360885654321674288571266622188245705996983911025666427647643894605554300305655829280063765131294749070856173117640503713639848524114845728680901558317965262703584124880689557437886786067538538538143871885974516790097621254837021355067932252728,
  486000394345598431318017987684880572606034040550211032135802478337019299422807609255487472518152750860077859125201874042594593744606690451006683951843588309286369873656941017376344128551129348386251003060519632336413090792402473875532188895963076766203357163571380785045808955032989728347431751865445642437658114342461865662758569649975535182670855541034575612950660199540581715955580607569618090377068537186300554,
  603922890302213566465722105464340259341542836942657863548553098146025894508539455213901597935389924216498674327015254719342854876661187104272270001660892899369477345424167655831688868080359719301298145390726962789224728501433664865503443116517394682401327057043869818329257552056853575769597537989705361265039129736720295408337310705738699957289694348510834126900983191735540976126343749781885630784594395677805538,
  10884098785092755082957162986471642569518761567107485933482780134495218982250749044119670223134914082651590878328812074454372354132951965757425176769452007723344695787765461430470353830543838376985642537248085115782378167366734650711849119383634303186551517755602632635999498456395818176312928177194105639024668578642829467392735617794661952283545415812602374551181732468052719557812816624]

private def model_packet1 : ClippedChartReplay 64 399 32 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1608186720629718592828766914303306673001415558339480584450937582944479170333840019302086614112918828686039811674578788469482332123766393926251655009116530949837054179280396954605166978979476023205068872775391879218454173326724493567206932896186624 (-1873928027646553364499/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856716627311290449027322422092670315809204323498601529392239455619179264419457840405560189058633022313193675790045444200281058230025612572739452694585487715539354815467653367420471829292377135051066614928448800932769509851196469544719258097250433 (-1880362066913005167867/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1622044677906439344030075761147015875027125548694464205987118062192930165056277114844626428613870531967642607656453969444568203792036215667366371889710070187068339028631562748043223597799210762692450028547300984682747986036798286174591258893725826 (-1871188889204150991621/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 873583734476298979483508709717301426370866309240465036142811080305090320816872961314265258822034737737903543812408837166723850618704719100023150578487387605909361356780547597883930477749021691867564359701380279015194909509985694488416666963026050 (-934419273097554065661/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 513831592826055762845069353465298225028484084934444244039731170182965435050246039659491192229349935244664314627391346436517120983886556985736843630284972940513352417644427721251050326257141895763489848497817450570333045629493146717372768510439681 (-1866433570052055940821/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 400728992484860854536931793357169148775746040269326980140439139881238390574516265863697126095542513840306178528585724426456719632769129074894655532498884218790436771640506522567653063172917904179340279789149158434146251986864774591796250947780865 (-1880829736341039186003/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 630145337008377923288908656968749651231560399138268506538455828870641050246498027972126143586533222654364418671986002201708708569512621970950348996784776872896264994771662512189777967972738902189352137343050835328149777857529388701384154446983298 (-1865990126511489288327/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1206230866301650716848714423818916389864970675365022355217323755191456417402934016245404047772746036205272125834095074938078833635116982531441624685778928025944976786639484447024279256070662761534604701222395108133540062885177665863900268503687298 (-1862252174745935834487/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 458292476408825335918252224175999225005656122797144533379252081861957751116381269325712140331865943634225268674283394765083535417420888127485381320836449767198982961352014142066659479718875770149294503315630920853946674323549142164062955137503362 (-358431584560824920337/100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190825906977739610137546876589607924286050470266070246515052108896981471882398743099918155667350152997998604679791134274354825142500075979132662050156871888377599674698489992790067522126443538740002899441641198841526025059182499770511841257697409 (-1837544281809706203/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1815346040431154778539869771022445283815108264798831462117458981930142829314374301469810804546429707656468834416747989582038164447419779680443667690586801565424077683673743542488784104559848461451698711176858036075099746600024052180010044462366979 (-937219177356382237767/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2216911034506957939088006935903213654690309435731052562180844071858825102158186214842266950466038513070574675335200176336010558978169980879451086518507545726717370976360501820857883078300881867200591267289421821848327353895709984893990867251921160 (-46666196362769465979/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3258564572550825832559673215367068481989757705016211466199913546187372695446284349036113295769912687593732479641424892627408386864765061198379133515275237652885398205458255822140744096636749881827724989693804699969067251971270201921291100430835841 (-375310781407079986311/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1959280132975691357929783194024510872817065959602330937979578568519340376430204531213007138117054411321752361542607297876718124056542113908938718797266556939638201126189639579616177001375335616622043801329927679080491615995008623656360455240634498 (-938289441143041346997/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260363399678752555521243985311758844662741214887377714276917693907949306337580873080263022384956618138027572208936680509101872569999885466538590030297345242965494524366854534821614700174823321939246756073622607476572434578635713161373264857931905 (-938794889349304920567/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2652986337280130959535025329879485651277402765135191758805730703383104159236482504475633434971492714207764076238899004931232518017853146643718918204255245927691807479912975917623296474708739825231362466994935950814602405965607250666113593975492737 (-233019492853313344791/62500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1299183977279388109511599339056375534228289650943657113367978043933215289685785843647233157518948304446511534677024251341506235114171174645397226363381618535385191715833543739414454505658775444177397791890322909498712738771103869383536618912317570 (-37507930618382049579/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411306639968263044195056603510334037028504735885604263855766585173154117553662535294766444610628174189722697733004466782603491358288157894726180377405709917196572015463340377355700810130927179364211165149814045968708654567525030028618308104651016 (-932166306451920260733/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2416929301554750804030498504601808578092619409434646523233063597648813135687797186180369441477575676307057961342206327981387329098377202123077114947888981197793180587288088597279785191968526922550139344556139316751756508633265572880325061553963137 (-1882852074623041304943/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1527961833374025053400067731103964737620318829588290885856216976585792264679778249860689030263169178523771743282645022968922640468455216053474711574999082291170859814738619643729210406343951957938815810857508589166426655509816836687032257384558722 (-187809006349044077181/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2278935055429478856484025417547976660908329632559378337829813878398251361268329408841372470794834921628343383857788434835239662241395966947236079273987964301948566203062126992418555008810247051678107565077495069292240662292256416107314752810934530 (-470045975437248259239/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1920680117441799952325273101462852277895342530110042774031320203832291240003635799260240816909756009109841400305554346763495634497906542737944946375849869192934006992420142746755866281450255067662988093871825966034192120047243750495311149645062273 (-374224939512828245133/100000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098554652569626274956685469134250179958718725759159079177518544747811745484770003956954750830772145529454408902756080177990599710023804758560529209884677258959615796086202818922453816575371351880613300765549120849879069704720443436080855574511744 (-4694004150742410459/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3224380397481245691977954128531625015391354618055388164996697709987597896912103041104152058028229536279294452325892879162165428336435676299051430686506134540833631128987635101488712306652982709286955859858623141642216670035407505435578240857141377 (-29013559406322993/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228339088252934850583827618489424074688510530013662479033546958699601120064794510975993070963873138245527019552617614836861872521271466572748193321435127074075846241258244217019137766431725757438657147509565454725611670335298851914997983660621954 (-185914752375946884603/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2137698122629179767890456596249806389987456526207068751388137550876201986247174134957439166456862851567490888814793968506229131421260859475534520534176276156102935547882234660282819374259994069143256464546608312049233708484532416572898950229733506 (-1876662626217435103941/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2468939788084282041627214013176896014335951600080191885126338107435104351249237659320668382434066271026867103302177817349756196729189824845364840207262829846712379541859282873841163752735457544232685039000132852666067013606092238353986424311746690 (-451510090950778557/125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 103560724500185906215588299327432861391222704868356710346500358949772987664499251795245026076321164536774352494400787238762364880403189709845544066239415031914453271825219941918171264340198203325089761102518431654604192684908887644492238542905611 (-940316965873694684433/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3055585446625521156240773009399061250679713985475399986151832559403955981155977261200572849263060503125754702567173921119033373401458184437673881985190915071459018038364922112900679204550418882435061620896755252210438004916803891650728004226150667 (-1878394864362383411757/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642577644891199876152927663794623262187941610280393746626753707258675570315055639785444136153466166193215179061496402840175750820945992816366518876632790081555712414149008421745162063686409436765961647499383525028523537089007899395187000705548555 (-376480540443125580663/100000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3050747463544358512553525168642587557474802379649076875222534594066095920789082387572876157505346080895294217171364197146740748350122220263633098403126460071309902139537242386568735243796489281774163403425281376755130363552741159548467723498561666 (-1877396532729800979/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 170180309713529684120220181334865978796684632538712220761202391965408448833729492070965363253029320988060593657566111030156371079582315585469551300223554335083109276531357999478386171766213455988376948152239540307518176328718387922946887274889484 (-376526921551065228141/100000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 969510337093267233695305483397968268775960424228200903912567427728225060499576657168391382005343710664460293567735358423495177187056954378972698545637216960836153480716330618939029620990326512519483744693415296276513047330378887261326075959685250 (-467006012351896326177/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2885871221420657066738318523990147879060569828384722788058639586454722901659060746382699280937168054158987227180043170431776040063404988334960631549166723074603846099320837041192718976950375552849322483478826674845923205471285996917108242164703362 (-464981983735921758981/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2827800916305932252486335471741621153638833250617934637849423765165044971235207276438139157112872284392128645110287627971278312250016182366602863831579584011846876595828776899821740169695903720414328219934382338535306203645469806364780851969818893 (-938021510752527988167/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541449154166611797572344574281368689297058984297780697966951392943850329753417324513855516785657249154573018499047768205757501292214999860678672257066168486955029471785384441583522417467071424721917338344071942863180973364868992788677246317584514 (-1874831085552243250827/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 624634926346749409584110045201648840426766999202493482628426686795307105694047539407417763685338637283043594066872387896595312966534993073796093120058021039962411972466199006120503894693071466179800524781308349678330523756212015832161211544014978 (-935123137473512017503/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315444257734692734536636146991455847362176230607998388530426008581466358364064769246366794463829518568453288437288417151529034088531555348940094396952700614344017194215721638424463057394226519489462099988521432436357835513933743382350146166169730 (-930885553767699029151/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2371594487255924553973013233677579753757952773678345822963293267333023013844928908019015328764537000743168803993280353290302861077623220706769189960890266912494464192108327889220310217884876036748246957010811748040403022058590559710875011564585090 (-117465551581217688573/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 396315131587333632269061760975714946656516870647413572272187397570579306327009290838758068290974615377832578685279535686552103013501854828830356945337580989413477639881709571100332446672305195200827586654513636562680643651308148195634348782502018 (-1876472038750711373013/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1802676239976193371081456969968084534036292364767770508720902200888326671599464950300986734572062849294919302768112034735917067550346454732654554444746466896600192990514379756506926522135370328143787805950218255443686924963573002232915090290561154 (-933825865878361325199/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523960034930905252322520202883424499881065555994505804687747260753883061243338898143601051101154457724315036697605181403793471070034357179681530785138046381229759193203627672143921075331114059186686975221629507432401299554840046104896812978135170 (-93884974214183658921/25000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 336431595391630925873181340778787190657668944876721919541230078545740532520232126631419625253418216308428626358515481333958432425032847834193189640742852458447408706258936953447542025683342128298354471227206689295758803416980883357678264613367936 (-235040858946643537257/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946379073166401677767583413996191031223916802034305474093621579182154129165455230551970533428885873223349372591055275292752347732972824042125733097346613909729739293487050086057916084266417752415213345887130343105031574522340944872374213180260482 (-1865828056876525344801/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1415693203681705793758471353667197057651417428087776690958775157230407825468003882125930184876095301877740396381430616979427244408400340021155333834304995746424539104882030342976102889089505902465710584485494141724691339072684543954084355229606155 (-235379543608737070311/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1413350490579666048641434220467757062064968143673293548482529483294598812793009376098404360051061498478938655826125791348605651026700312672019575365286036842678420870896663109280042286009787907646032638159276920020620280798432584782317613049872651 (-94080255638030218647/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1324706870445422318592938414236524021715779146184417354874918584316732639029991729517634714577827320594322709046997837264879843658656013221605932591169907651850375773369696530580672802963763151454168937766918968873659441180073599160882738701226253 (-1879640782320811116267/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2492340689844777832583247222772179924035611788266666751676911148950433778103725898214845061551530776485219918115040785699271608346721758566052082008748800118393244568434239130668251566312155790724637168508042724318435101717877594992305961284497538 (-467370375069008373687/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 341853915331336644004953142275892963814684041067588156235932870115894990207423407911807560150433109469269825016623104296599685138109224374367790860147733504517593339382103395770684326800144378787410070032837209037686883320955349541155999340830998 (-37614481613946939333/10000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1675885664632453853501081091605353872999957483818484926893841077640576178363320042429581778680195506424119346930444719246720570060626464987216194687320266897185602277802500780637850862833576978854952653682847148926384352170879265797682270970241154 (-188155605349845728133/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1425983616955247318418491626816633548505458651480881359452434686219508369792654357223679757070966089928233365002267581851224246905377781947894177818554738873987306897428103734020780291695567909622171644219848020157061975595925429198780187751370882 (-376602622301591801589/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 904040072726997672398252817750397669292242887224487855866694901528410660394896813469886221028394660258261747473831893488891002675502051372838514221811084060128509720586167960555834928564116373387539417177253169078706676908934601359436423565189250 (-937136301495620977041/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1119794358944689977273494622852845239180621702970836656970754516045201559261578688465239885982445598397215872073492528601428513050497426578688278685666485717020841327230876310214295764746477796058438734511755758067284932941991306913972046908977282 (-1877309627234872606653/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1048841996931200275826642254299602907305930750272862106151548305512078202701635451443880401749686288631493771753264330748364881485183867710302234184270219258625151058396601677736209283464764028376583801546906332180438417863964336592429264839712898 (-939076716776649634467/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 318403029509526094441538998692912578253841552609462175338835035610075664850598179487554800979708766366212083300634023992028218102632108312557896805674331752654068789508837740067704115558851310141960653767165223668234581761870178689787840863973506 (-1877684313445260861699/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1951065581992216637194254179356807687996212308395838488861033262021050611630330994584398986256376124203238732221180004005363894490668999432810508843401796424052801604029276129848097183512228328883635302407792589699342713404453212452726547719524482 (-1469881971621639111/390625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 483806331289669929324563925883379923383074507582265165131055848622157908390414879559856007456674713079578822253163973660139829829686671655877331176905481559587802435835005410650243129406478582112630949273367575951364332069709084069866671495032962 (-234466080278244408567/62500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2755126930269122523466926283385956924164839218867719432049245585226550503656611117987043764249818414595280085514101017317363117479030618714688077140736033200132658863921561131266864455597195397457556017292871969054943968728193872606113326183698562 (-234903714358433203359/62500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1902621467353952039977429939260738524357359419945826616811453788264676698024153939830560946183220098937984799818959750895017361037002971426673212508721549376762313485630155552350577970165122162412753450893755923388398093177469923706107269372235906 (-1828358244546221248047/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1333983979947549259226229890483552761365647088091960215527369405242874560192008963975411356312122732871875720985412963051041453765884088678906303526699422671770358808405935211968904436393414842031925169354241541701943593497694954415178363084636425 (-1881233190692421203463/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589877030217246526486354560946708159532750131794284877277103180719840044939962533023571895153220323313789166739490431670881061751000827577552763233329491738725156367546350859997483891549680782776716336274834396483438877121136215323235142770131074 (-1874023320309731412357/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111499560713807640256103490544484320851755109047968819522855997564972149866333459926392351419405564846443820319271505871361454402001205233612040505201766529549411104218298088747344073335634828412397685662148938997570922128362990123450174692487298 (-1791861582194797017/500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2868015659256768139111631758492684742346681264780592311496271999530042306582906679707392511149928445286415566639666345352467800451037636481591661239591490186807141081538127172290713038317226374391471780538961617092092897435941027872424758778265730 (-940958840601738234321/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1556080355345783106898306476691611439150598624743504578038818258012132464871383616046601916043330307097280343939418671075507353642485380461258265566559904983597534929264349429122658599621931586323558382875205233709557336568922312734821014355460226 (-1864622290123651361259/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1953332680852464503560073441831730714413037127918397867803069069209600239765857040993789476804077226691461718681889170381692240956897328377071747846219411626594345401316676344013668936666219315054929915793291143999620968885318672503114587364421762 (-1881520691183778685857/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371310144255447413934542723083552218069173761151460823491908699706212994385757559289175298583128649960247273700579042036601396047201260335991485734815605462887459108189028410954724448457457225949549201758735197973937274677235358406588751728971906 (-1859867187145102986339/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3066493562876702790752267664115938732892035611729540817185524418122262044649780636359570718150242407006213363862278986966235195030553186334121278261019574181631567697927539053048906528272098460389825885325201512631930356424707292062384329780064384 (-233339404393687117203/62500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1224026364241781090102961560993053910141095201128398517850003846245401358030787857391314838000834243812505762955863842640455516421692304311322373794383126034652580122214894894581716660347070752390815615841144843336219011106508572219755790257549440 (-468782359557266852301/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036278170090636331966320118963319212207863378492267843547431977195264884240537273842965733199837392269666008943173560777671855637034744742916750733728281626740710640344443606220322218386239324658644771118776155896561541476131341906965035545870466 (-93837952601458212897/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1259701048912561242460535555481128185811656252099959475982510597818201754949469772014593673606458916425096641873237921495668077925935941177359661560453583715246094463677615235619979407351765610914589122533710945512719334456488722539820024213115010 (-1870701363295147588413/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 856269844297355564573096498201467525618146367551347656962742828382741601441018218084194513298070409546656742535531868581981246249943351037045240529564076107092545048790496715702048091540565384315437155594835416185586869198261468002283356912439573 (-933247285234126937469/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1160295722328414343245476574093376296164156172179384960548656517853132211151447995792965535748173166959096561936974352157017308138686578532262626984930796943953820771516077854719235360892258919304280687049218510378164385906386240785650505370710146 (-940169456027571014853/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2440755445516931090126026326067623046231315753561430051019560758368789526689470328024236840730892535617515808435335882433948928504719992979790882729635617200634764819057644658421220887420538734640861439972480991119025914629614006992768327340355714 (-910560569665945044009/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3170319809076780142260063477543477994659309512017297724140114802860076618151974468184878661372428774396938140335751864302375453895216742528526867402242613011155365152420495712111955465479088443599920647911814975019062862293443328561232615987990658 (-456433790390386989483/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 729151259946767544773921490212367406877418822239148013375337190815529472732440071520979255560082461291822845987578519745309513568817020391377587191898196574992235430541723602278277028445438306698420238745897987000914473767918546875731966228435209 (-47015350217887116477/12500000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤399) (j : Fin n) :
    Fin 399 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough399 : ∀ j : Fin 15,((model_packet1.core.support (supportIndex_packet1 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320_packet1 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet1 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384_packet1 offset
    rwa [atIndex] at valid
  by_cases h399 : j.val<399
  · let offset : Fin 15 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet1 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough399 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1608186720629718592828766914303306673001415558339480584450937582944479170333840019302086614112918828686039811674578788469482332123766393926251655009116530949837054179280396954605166978979476023205068872775391879218454173326724493567206932896186624 (-1873928027646553364499/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856716627311290449027322422092670315809204323498601529392239455619179264419457840405560189058633022313193675790045444200281058230025612572739452694585487715539354815467653367420471829292377135051066614928448800932769509851196469544719258097250433 (-1880362066913005167867/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1622044677906439344030075761147015875027125548694464205987118062192930165056277114844626428613870531967642607656453969444568203792036215667366371889710070187068339028631562748043223597799210762692450028547300984682747986036798286174591258893725826 (-1871188889204150991621/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 873583734476298979483508709717301426370866309240465036142811080305090320816872961314265258822034737737903543812408837166723850618704719100023150578487387605909361356780547597883930477749021691867564359701380279015194909509985694488416666963026050 (-934419273097554065661/250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 513831592826055762845069353465298225028484084934444244039731170182965435050246039659491192229349935244664314627391346436517120983886556985736843630284972940513352417644427721251050326257141895763489848497817450570333045629493146717372768510439681 (-1866433570052055940821/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 400728992484860854536931793357169148775746040269326980140439139881238390574516265863697126095542513840306178528585724426456719632769129074894655532498884218790436771640506522567653063172917904179340279789149158434146251986864774591796250947780865 (-1880829736341039186003/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 630145337008377923288908656968749651231560399138268506538455828870641050246498027972126143586533222654364418671986002201708708569512621970950348996784776872896264994771662512189777967972738902189352137343050835328149777857529388701384154446983298 (-1865990126511489288327/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1206230866301650716848714423818916389864970675365022355217323755191456417402934016245404047772746036205272125834095074938078833635116982531441624685778928025944976786639484447024279256070662761534604701222395108133540062885177665863900268503687298 (-1862252174745935834487/500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 458292476408825335918252224175999225005656122797144533379252081861957751116381269325712140331865943634225268674283394765083535417420888127485381320836449767198982961352014142066659479718875770149294503315630920853946674323549142164062955137503362 (-358431584560824920337/100000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190825906977739610137546876589607924286050470266070246515052108896981471882398743099918155667350152997998604679791134274354825142500075979132662050156871888377599674698489992790067522126443538740002899441641198841526025059182499770511841257697409 (-1837544281809706203/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1815346040431154778539869771022445283815108264798831462117458981930142829314374301469810804546429707656468834416747989582038164447419779680443667690586801565424077683673743542488784104559848461451698711176858036075099746600024052180010044462366979 (-937219177356382237767/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2216911034506957939088006935903213654690309435731052562180844071858825102158186214842266950466038513070574675335200176336010558978169980879451086518507545726717370976360501820857883078300881867200591267289421821848327353895709984893990867251921160 (-46666196362769465979/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3258564572550825832559673215367068481989757705016211466199913546187372695446284349036113295769912687593732479641424892627408386864765061198379133515275237652885398205458255822140744096636749881827724989693804699969067251971270201921291100430835841 (-375310781407079986311/100000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1959280132975691357929783194024510872817065959602330937979578568519340376430204531213007138117054411321752361542607297876718124056542113908938718797266556939638201126189639579616177001375335616622043801329927679080491615995008623656360455240634498 (-938289441143041346997/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260363399678752555521243985311758844662741214887377714276917693907949306337580873080263022384956618138027572208936680509101872569999885466538590030297345242965494524366854534821614700174823321939246756073622607476572434578635713161373264857931905 (-938794889349304920567/250000000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2652986337280130959535025329879485651277402765135191758805730703383104159236482504475633434971492714207764076238899004931232518017853146643718918204255245927691807479912975917623296474708739825231362466994935950814602405965607250666113593975492737 (-233019492853313344791/62500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1299183977279388109511599339056375534228289650943657113367978043933215289685785843647233157518948304446511534677024251341506235114171174645397226363381618535385191715833543739414454505658775444177397791890322909498712738771103869383536618912317570 (-37507930618382049579/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411306639968263044195056603510334037028504735885604263855766585173154117553662535294766444610628174189722697733004466782603491358288157894726180377405709917196572015463340377355700810130927179364211165149814045968708654567525030028618308104651016 (-932166306451920260733/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2416929301554750804030498504601808578092619409434646523233063597648813135687797186180369441477575676307057961342206327981387329098377202123077114947888981197793180587288088597279785191968526922550139344556139316751756508633265572880325061553963137 (-1882852074623041304943/500000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1527961833374025053400067731103964737620318829588290885856216976585792264679778249860689030263169178523771743282645022968922640468455216053474711574999082291170859814738619643729210406343951957938815810857508589166426655509816836687032257384558722 (-187809006349044077181/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2278935055429478856484025417547976660908329632559378337829813878398251361268329408841372470794834921628343383857788434835239662241395966947236079273987964301948566203062126992418555008810247051678107565077495069292240662292256416107314752810934530 (-470045975437248259239/125000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false packedTree7_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 1920680117441799952325273101462852277895342530110042774031320203832291240003635799260240816909756009109841400305554346763495634497906542737944946375849869192934006992420142746755866281450255067662988093871825966034192120047243750495311149645062273 (-374224939512828245133/100000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false packedTree4_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098554652569626274956685469134250179958718725759159079177518544747811745484770003956954750830772145529454408902756080177990599710023804758560529209884677258959615796086202818922453816575371351880613300765549120849879069704720443436080855574511744 (-4694004150742410459/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3224380397481245691977954128531625015391354618055388164996697709987597896912103041104152058028229536279294452325892879162165428336435676299051430686506134540833631128987635101488712306652982709286955859858623141642216670035407505435578240857141377 (-29013559406322993/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228339088252934850583827618489424074688510530013662479033546958699601120064794510975993070963873138245527019552617614836861872521271466572748193321435127074075846241258244217019137766431725757438657147509565454725611670335298851914997983660621954 (-185914752375946884603/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2137698122629179767890456596249806389987456526207068751388137550876201986247174134957439166456862851567490888814793968506229131421260859475534520534176276156102935547882234660282819374259994069143256464546608312049233708484532416572898950229733506 (-1876662626217435103941/500000000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 2468939788084282041627214013176896014335951600080191885126338107435104351249237659320668382434066271026867103302177817349756196729189824845364840207262829846712379541859282873841163752735457544232685039000132852666067013606092238353986424311746690 (-451510090950778557/125000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 103560724500185906215588299327432861391222704868356710346500358949772987664499251795245026076321164536774352494400787238762364880403189709845544066239415031914453271825219941918171264340198203325089761102518431654604192684908887644492238542905611 (-940316965873694684433/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3055585446625521156240773009399061250679713985475399986151832559403955981155977261200572849263060503125754702567173921119033373401458184437673881985190915071459018038364922112900679204550418882435061620896755252210438004916803891650728004226150667 (-1878394864362383411757/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642577644891199876152927663794623262187941610280393746626753707258675570315055639785444136153466166193215179061496402840175750820945992816366518876632790081555712414149008421745162063686409436765961647499383525028523537089007899395187000705548555 (-376480540443125580663/100000000000000000000:ℚ) true)))

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3050747463544358512553525168642587557474802379649076875222534594066095920789082387572876157505346080895294217171364197146740748350122220263633098403126460071309902139537242386568735243796489281774163403425281376755130363552741159548467723498561666 (-1877396532729800979/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 170180309713529684120220181334865978796684632538712220761202391965408448833729492070965363253029320988060593657566111030156371079582315585469551300223554335083109276531357999478386171766213455988376948152239540307518176328718387922946887274889484 (-376526921551065228141/100000000000000000000:ℚ) true))

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 969510337093267233695305483397968268775960424228200903912567427728225060499576657168391382005343710664460293567735358423495177187056954378972698545637216960836153480716330618939029620990326512519483744693415296276513047330378887261326075959685250 (-467006012351896326177/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2885871221420657066738318523990147879060569828384722788058639586454722901659060746382699280937168054158987227180043170431776040063404988334960631549166723074603846099320837041192718976950375552849322483478826674845923205471285996917108242164703362 (-464981983735921758981/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2827800916305932252486335471741621153638833250617934637849423765165044971235207276438139157112872284392128645110287627971278312250016182366602863831579584011846876595828776899821740169695903720414328219934382338535306203645469806364780851969818893 (-938021510752527988167/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541449154166611797572344574281368689297058984297780697966951392943850329753417324513855516785657249154573018499047768205757501292214999860678672257066168486955029471785384441583522417467071424721917338344071942863180973364868992788677246317584514 (-1874831085552243250827/500000000000000000000:ℚ) true)))

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 624634926346749409584110045201648840426766999202493482628426686795307105694047539407417763685338637283043594066872387896595312966534993073796093120058021039962411972466199006120503894693071466179800524781308349678330523756212015832161211544014978 (-935123137473512017503/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315444257734692734536636146991455847362176230607998388530426008581466358364064769246366794463829518568453288437288417151529034088531555348940094396952700614344017194215721638424463057394226519489462099988521432436357835513933743382350146166169730 (-930885553767699029151/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2371594487255924553973013233677579753757952773678345822963293267333023013844928908019015328764537000743168803993280353290302861077623220706769189960890266912494464192108327889220310217884876036748246957010811748040403022058590559710875011564585090 (-117465551581217688573/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 396315131587333632269061760975714946656516870647413572272187397570579306327009290838758068290974615377832578685279535686552103013501854828830356945337580989413477639881709571100332446672305195200827586654513636562680643651308148195634348782502018 (-1876472038750711373013/500000000000000000000:ℚ) true)))

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1802676239976193371081456969968084534036292364767770508720902200888326671599464950300986734572062849294919302768112034735917067550346454732654554444746466896600192990514379756506926522135370328143787805950218255443686924963573002232915090290561154 (-933825865878361325199/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523960034930905252322520202883424499881065555994505804687747260753883061243338898143601051101154457724315036697605181403793471070034357179681530785138046381229759193203627672143921075331114059186686975221629507432401299554840046104896812978135170 (-93884974214183658921/25000000000000000000:ℚ) true))

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true packedTree22_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 336431595391630925873181340778787190657668944876721919541230078545740532520232126631419625253418216308428626358515481333958432425032847834193189640742852458447408706258936953447542025683342128298354471227206689295758803416980883357678264613367936 (-235040858946643537257/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946379073166401677767583413996191031223916802034305474093621579182154129165455230551970533428885873223349372591055275292752347732972824042125733097346613909729739293487050086057916084266417752415213345887130343105031574522340944872374213180260482 (-1865828056876525344801/500000000000000000000:ℚ) true))

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1415693203681705793758471353667197057651417428087776690958775157230407825468003882125930184876095301877740396381430616979427244408400340021155333834304995746424539104882030342976102889089505902465710584485494141724691339072684543954084355229606155 (-235379543608737070311/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1413350490579666048641434220467757062064968143673293548482529483294598812793009376098404360051061498478938655826125791348605651026700312672019575365286036842678420870896663109280042286009787907646032638159276920020620280798432584782317613049872651 (-94080255638030218647/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1324706870445422318592938414236524021715779146184417354874918584316732639029991729517634714577827320594322709046997837264879843658656013221605932591169907651850375773369696530580672802963763151454168937766918968873659441180073599160882738701226253 (-1879640782320811116267/500000000000000000000:ℚ) true))

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false packedTree27_packet1 packedTree28_packet1

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree28OK_packet1⟩

private def packedTree30_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2492340689844777832583247222772179924035611788266666751676911148950433778103725898214845061551530776485219918115040785699271608346721758566052082008748800118393244568434239130668251566312155790724637168508042724318435101717877594992305961284497538 (-467370375069008373687/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 341853915331336644004953142275892963814684041067588156235932870115894990207423407911807560150433109469269825016623104296599685138109224374367790860147733504517593339382103395770684326800144378787410070032837209037686883320955349541155999340830998 (-37614481613946939333/10000000000000000000:ℚ) true))

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false packedTree29_packet1 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1675885664632453853501081091605353872999957483818484926893841077640576178363320042429581778680195506424119346930444719246720570060626464987216194687320266897185602277802500780637850862833576978854952653682847148926384352170879265797682270970241154 (-188155605349845728133/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1425983616955247318418491626816633548505458651480881359452434686219508369792654357223679757070966089928233365002267581851224246905377781947894177818554738873987306897428103734020780291695567909622171644219848020157061975595925429198780187751370882 (-376602622301591801589/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 904040072726997672398252817750397669292242887224487855866694901528410660394896813469886221028394660258261747473831893488891002675502051372838514221811084060128509720586167960555834928564116373387539417177253169078706676908934601359436423565189250 (-937136301495620977041/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1119794358944689977273494622852845239180621702970836656970754516045201559261578688465239885982445598397215872073492528601428513050497426578688278685666485717020841327230876310214295764746477796058438734511755758067284932941991306913972046908977282 (-1877309627234872606653/500000000000000000000:ℚ) true))

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true packedTree31_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false packedTree26_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1048841996931200275826642254299602907305930750272862106151548305512078202701635451443880401749686288631493771753264330748364881485183867710302234184270219258625151058396601677736209283464764028376583801546906332180438417863964336592429264839712898 (-939076716776649634467/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 318403029509526094441538998692912578253841552609462175338835035610075664850598179487554800979708766366212083300634023992028218102632108312557896805674331752654068789508837740067704115558851310141960653767165223668234581761870178689787840863973506 (-1877684313445260861699/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1951065581992216637194254179356807687996212308395838488861033262021050611630330994584398986256376124203238732221180004005363894490668999432810508843401796424052801604029276129848097183512228328883635302407792589699342713404453212452726547719524482 (-1469881971621639111/390625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 483806331289669929324563925883379923383074507582265165131055848622157908390414879559856007456674713079578822253163973660139829829686671655877331176905481559587802435835005410650243129406478582112630949273367575951364332069709084069866671495032962 (-234466080278244408567/62500000000000000000:ℚ) true))))

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 2755126930269122523466926283385956924164839218867719432049245585226550503656611117987043764249818414595280085514101017317363117479030618714688077140736033200132658863921561131266864455597195397457556017292871969054943968728193872606113326183698562 (-234903714358433203359/62500000000000000000:ℚ) true)

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true packedTree35_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 true packedTree34_packet1 packedTree37_packet1

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree37OK_packet1⟩

private def packedTree39_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false packedTree17_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false packedTree14_packet1 packedTree39_packet1

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree39OK_packet1⟩

private def packedTree41_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1902621467353952039977429939260738524357359419945826616811453788264676698024153939830560946183220098937984799818959750895017361037002971426673212508721549376762313485630155552350577970165122162412753450893755923388398093177469923706107269372235906 (-1828358244546221248047/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1333983979947549259226229890483552761365647088091960215527369405242874560192008963975411356312122732871875720985412963051041453765884088678906303526699422671770358808405935211968904436393414842031925169354241541701943593497694954415178363084636425 (-1881233190692421203463/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589877030217246526486354560946708159532750131794284877277103180719840044939962533023571895153220323313789166739490431670881061751000827577552763233329491738725156367546350859997483891549680782776716336274834396483438877121136215323235142770131074 (-1874023320309731412357/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111499560713807640256103490544484320851755109047968819522855997564972149866333459926392351419405564846443820319271505871361454402001205233612040505201766529549411104218298088747344073335634828412397685662148938997570922128362990123450174692487298 (-1791861582194797017/500000000000000000:ℚ) true)))

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true packedTree40_packet1 packedTree41_packet1

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet1,packedTree41OK_packet1⟩

private def packedTree43_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2868015659256768139111631758492684742346681264780592311496271999530042306582906679707392511149928445286415566639666345352467800451037636481591661239591490186807141081538127172290713038317226374391471780538961617092092897435941027872424758778265730 (-940958840601738234321/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1556080355345783106898306476691611439150598624743504578038818258012132464871383616046601916043330307097280343939418671075507353642485380461258265566559904983597534929264349429122658599621931586323558382875205233709557336568922312734821014355460226 (-1864622290123651361259/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1953332680852464503560073441831730714413037127918397867803069069209600239765857040993789476804077226691461718681889170381692240956897328377071747846219411626594345401316676344013668936666219315054929915793291143999620968885318672503114587364421762 (-1881520691183778685857/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371310144255447413934542723083552218069173761151460823491908699706212994385757559289175298583128649960247273700579042036601396047201260335991485734815605462887459108189028410954724448457457225949549201758735197973937274677235358406588751728971906 (-1859867187145102986339/500000000000000000000:ℚ) true))))

private theorem packedTree43OK_packet1 : packedTree43_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree44_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 3066493562876702790752267664115938732892035611729540817185524418122262044649780636359570718150242407006213363862278986966235195030553186334121278261019574181631567697927539053048906528272098460389825885325201512631930356424707292062384329780064384 (-233339404393687117203/62500000000000000000:ℚ) true)

private theorem packedTree44OK_packet1 : packedTree44_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1224026364241781090102961560993053910141095201128398517850003846245401358030787857391314838000834243812505762955863842640455516421692304311322373794383126034652580122214894894581716660347070752390815615841144843336219011106508572219755790257549440 (-468782359557266852301/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036278170090636331966320118963319212207863378492267843547431977195264884240537273842965733199837392269666008943173560777671855637034744742916750733728281626740710640344443606220322218386239324658644771118776155896561541476131341906965035545870466 (-93837952601458212897/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1259701048912561242460535555481128185811656252099959475982510597818201754949469772014593673606458916425096641873237921495668077925935941177359661560453583715246094463677615235619979407351765610914589122533710945512719334456488722539820024213115010 (-1870701363295147588413/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 856269844297355564573096498201467525618146367551347656962742828382741601441018218084194513298070409546656742535531868581981246249943351037045240529564076107092545048790496715702048091540565384315437155594835416185586869198261468002283356912439573 (-933247285234126937469/250000000000000000000:ℚ) true))

private theorem packedTree45OK_packet1 : packedTree45_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree46_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 false packedTree44_packet1 packedTree45_packet1

private theorem packedTree46OK_packet1 : packedTree46_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK_packet1,packedTree45OK_packet1⟩

private def packedTree47_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 1160295722328414343245476574093376296164156172179384960548656517853132211151447995792965535748173166959096561936974352157017308138686578532262626984930796943953820771516077854719235360892258919304280687049218510378164385906386240785650505370710146 (-940169456027571014853/250000000000000000000:ℚ) true)

private theorem packedTree47OK_packet1 : packedTree47_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree48_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 false packedTree46_packet1 packedTree47_packet1

private theorem packedTree48OK_packet1 : packedTree48_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK_packet1,packedTree47OK_packet1⟩

private def packedTree49_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false packedTree43_packet1 packedTree48_packet1

private theorem packedTree49OK_packet1 : packedTree49_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK_packet1,packedTree48OK_packet1⟩

private def packedTree50_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2440755445516931090126026326067623046231315753561430051019560758368789526689470328024236840730892535617515808435335882433948928504719992979790882729635617200634764819057644658421220887420538734640861439972480991119025914629614006992768327340355714 (-910560569665945044009/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3170319809076780142260063477543477994659309512017297724140114802860076618151974468184878661372428774396938140335751864302375453895216742528526867402242613011155365152420495712111955465479088443599920647911814975019062862293443328561232615987990658 (-456433790390386989483/125000000000000000000:ℚ) true))

private theorem packedTree50OK_packet1 : packedTree50_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51_packet1 : ClippedChartTree 399 32 4 :=
  .split 2 true packedTree49_packet1 packedTree50_packet1

private theorem packedTree51OK_packet1 : packedTree51_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK_packet1,packedTree50OK_packet1⟩

private def packedTree52_packet1 : ClippedChartTree 399 32 4 :=
  .leaf (decodeClippedLeaf 16 729151259946767544773921490212367406877418822239148013375337190815529472732440071520979255560082461291822845987578519745309513568817020391377587191898196574992235430541723602278277028445438306698420238745897987000914473767918546875731966228435209 (-47015350217887116477/12500000000000000000:ℚ) true)

private theorem packedTree52OK_packet1 : packedTree52_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree53_packet1 : ClippedChartTree 399 32 4 :=
  .split 0 true packedTree51_packet1 packedTree52_packet1

private theorem packedTree53OK_packet1 : packedTree53_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK_packet1,packedTree52OK_packet1⟩

private def packedTree54_packet1 : ClippedChartTree 399 32 4 :=
  .split 1 true packedTree42_packet1 packedTree53_packet1

private theorem packedTree54OK_packet1 : packedTree54_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet1,packedTree53OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree54_packet1 from rfl]
  exact packedTree54OK_packet1

private theorem numeric310Collision59S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision59S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision59S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_59 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 59).1 (representativePattern 59).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 59 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision59S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]]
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
      (representativePattern 257).1 (representativePattern 257).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 59).1 (representativePattern 59).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_257, @HlawkaSchatten.MiddlePrimal.exclude_collision310_59⟩

#print axioms solution
