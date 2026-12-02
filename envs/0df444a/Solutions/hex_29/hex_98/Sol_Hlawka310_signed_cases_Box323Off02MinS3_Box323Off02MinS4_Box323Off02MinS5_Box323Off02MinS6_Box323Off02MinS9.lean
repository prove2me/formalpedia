-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off02MinS3_Box323Off02MinS4_Box323Off02MinS5_Box323Off02MinS6_Box323Off02MinS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T15:56:00.637584+00:00
-- url     : https://prove2.me/submissions/2e18cc31-2b41-4ddc-b545-d0042128bd8c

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



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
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

private def model_packet0 : ClippedChartReplay 64 51 7 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) 575406936343226973644728937217143235009965170039536864071747680235446066268818244980378676092409327693581318625037022586207329020486963652895382145687846349515671589033810581891951597227062232891615197126806347779137570070576196991199336107650052005250068248405284217482012753624296144121388984006266501753699387672795668041713882749710261538535942260617587734914852044591528759336765208805119573309271000356508005473431652133802203124278440964122288424482309441096861513648753457268027739858262155652852773256979052483890297798729080014940163696119925121394248860091779302995547879550372544496349054213215399773079125737414884227370840602009205381607959729726277494800895151724102981346957703321012261211337617788238690978581356258920572495490787179860351530584562484918631622165707594868848625541237231229516135415381538115996872975261553803059480696809801576858472830056973142032716866196397830447963160367843100536608206099537869839989299493142658358707418483707844620798584782600774710363649337745676080953373945942311323629294531186228558786655842237874935984800040213295269261375888000352452267468859620602979094230646567447580328374798613873119189598301777688992265417413944623927855608098208936915993249119587442727321310222231888358648456006069615683194890778449312266009071693487545951573860676657371180588302 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968371275461/10000000000000:ℚ),(36303432337/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(36267441663/1250000000000:ℚ),(7197941281/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(8448388061/156250000000:ℚ),(233502179/62500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 51 7 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335995952463113619696077541638415540455540549707782993793939896207608569468978715943263758769290145893946220350594226180144736735387294539271354235353574798094412552199349612028715044350117281134332422262595761337887781986528112896493182565425408 (-186855398807099764862361/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335482671633370332468329634674837340460972576429246586178884951624580532227779636586486103757473427397562466038586998949306384893062454172019570785123609636974139412615530050549235474897523907613312647185438421967442523651133043673440100640825600 (-1494613191003407092256421/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324070260743771163458192310217762562904905840887652081320156211510942638866177543764835071220403192523195459792109141368606936906984731563880652971615504596738141362651836179683106378713930772838629971131795425257259327603261784108218198565789952 (-1489499353893252127475139/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3308087629227579292811477568771507268982896296136051257376628850670823778759999523781258293046779734302396010044954805058006116219260663295824582059204390214849915841920274860726665264468468179076631376899422062164514506299364295343615105224110209 (-296467517091271192192419/77810000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335227203330410443463555657258018790935090904009464673634685545353542600281052560069662007160004680153471932491339196926971144443107669086779531451576633229472887694440597467528981931506906518999068384397371838088037013666893058167898755760595206 (-186812338886210277191613/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335348920640742006410728489639468460253874668801069007489993858243837718923575809797337328820628805001185394827980304298022814768181462869812120020552025528888777545484896835392601643622973396516878032607640692847651466645972377617653913618424070 (-1494553244590394265889521/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3319987430297132465616032876457297431776673496050906851359118050360226315717011844692636147218877779267976954288898338519425412090639016823292347789106493570826301632423819357826308335620885209491888702606362900277602957584781654436922490561790080 (-46489682071566459035517/12157812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317519170985848794114577002141296487271525884919424641146043511303168975510929574280279167830170731656977455401471508283236925268404838907066583230397758154773110852079452456686605040512881836967217975151830137718387556930995627007235971893633286 (-18582047700398493923127/4863125000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (251/80:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG4S3 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG4S3 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S3 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet1 : ClippedChartReplay 128 49 6 4 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) 110377019113763341651976486763160628428801406825170098082191218022831650587296673625125975152325038502262003171226835698917220616960328155705378823538891784123590318887820374432751718608849914249253248737644401896346205001971228248733889859486714547225090963076715762708122233598214161291961348539049747068684081178874069049436386107212166462396545932115809635135693069192989106662806002878902715390916649851701738912966750767584192468434168945659319272749192740976610925787777674792010343095042045369366923904352364045619367045416632804237338717002015468811464310874171852912445803182284493656616027591856513965332797836693458256169398365104043177131010618051855081282073655604755655946336045933362210415036998938838696121264806288237052022895178740076417824123122062764078005539472364421470273142985807718440741197787191015362079313194576258181135724801542070748207004228597885395555373864249459040501931584774744429107262488221432216251419167768639970974097294931560200900807491467191221942978085431669204922713484205005143790605234027180689753661422104645997337738974851566101104153165857159757273458968274424928660966660790447284734204800859212345877200083361055024575537627395216049480452232133812478898538071876623593052910394439609784879856613473988880029452828 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35904814659/1250000000000:ℚ),(-26698954653/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(2282727117/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124608314743/125000000000:ℚ),(2246251281/78125000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(35904814659/1250000000000:ℚ),(35631781363/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 49 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346928005844232409801415896034237409913643751273968338456499390243994847608479938858774925050149696575960775165538865030151393199215690835329169878027629723997261346987939074841427701822269708878055379765575884608022444910253182758600560415088896 (-117400727937794260250109/30455078125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346628179617135088871241553180856453602399965901395173798439436072541657366673062604369211674714694015830823408531787481744804030610264419311636048924740074602630383008913467461236045295077894725582104567783904430088395792358260540608751436833024 (-3005189377100656746983499/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335220457175183796863957931774078606465303682871122122066357804940110804803910106302839967724566543242309792549346819132589063235748402361178581758963601188615105100708289575422247019565833422392372152702421005301253020772292360152592047957352704 (-7487363777209213420473609/1949125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346098202704377823473073191243758442640332781371618951870556959460475794641920067282540104397988216071697054920998993190917050895580278689666386829749737741537445295953919532711429692077073403825897993446513779281857817718088523034734399329239170 (-15023567584422853263071049/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345847631224516976976035718187191946287627517577887851536090327825391314330125529620429386247317399069846804298183410143122062486612144954218113156410846833372599180799270415006729815442617244512714148568219462476340376136529195679999477961990404 (-7511221177592102573747787/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333409387989509204342355686771015021800222805441247242629475488602212732763587384017153495080605699504238232565311907380191017021576178046915092501327604862004911452823176540803956602817660047885749066339018242920388013876928576383894045076496644 (-7483298062901799190941777/1949125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3345682155069469761075096427759666556168960909676728667414545231328616992372149687263607833577139978519582196075189957387901967064788407079962335626071846598383528462883080404265601603441718674262310449778768580762409444427656536379837260470427909 (-15021699423303192882799761/3898250000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (503/160:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG4S4 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG4S4 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S4 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP101D32N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229540140587, 10229540140590), (10460723932239, 10460723932242), (10693537972675, 10693537972678),
  (10927969168018, 10927969168021), (11164004721251, 11164004721254), (11401632121263, 11401632121266), (11640839132456, 11640839132459),
  (11881613784874, 11881613784877), (12123944364804, 12123944364807), (12367819405856, 12367819405859), (12613227680446, 12613227680449),
  (12860158191706, 12860158191709), (13108600165752, 13108600165755), (13358543044319, 13358543044322), (13609976477729, 13609976477732),
  (13862890318173, 13862890318176), (14117274613292, 14117274613295), (14373119600038, 14373119600041), (14630415698803, 14630415698806),
  (14889153507798, 14889153507801), (15149323797664, 15149323797667), (15410917506318, 15410917506321), (15673925734004, 15673925734007),
  (15938339738547, 15938339738550), (16204150930797, 16204150930800), (16471350870262, 16471350870265), (16739931260904, 16739931260907),
  (17009883947100, 17009883947103), (17281200909768, 17281200909771), (17553874262624, 17553874262627), (17827896248601, 17827896248604),
  (18103259236379, 18103259236382), (18379955717066, 18379955717069), (18657978300977, 18657978300980), (18937319714554, 18937319714557),
  (19217972797373, 19217972797376), (19499930499274, 19499930499277), (19783185877583, 19783185877586), (20067732094434, 20067732094437),
  (20353562414183, 20353562414186), (20640670200908, 20640670200911), (20929048915994, 20929048915997), (21218692115803, 21218692115806),
  (21509593449414, 21509593449417), (21801746656442, 21801746656445), (22095145564928, 22095145564931), (22389784089296, 22389784089299),
  (22685656228370, 22685656228373), (22982756063467, 22982756063470), (23281077756534, 23281077756537), (23580615548354, 23580615548357),
  (23881363756805, 23881363756808), (24183316775167, 24183316775170), (24486469070488, 24486469070491), (24790815181993, 24790815181996),
  (25096349719542, 25096349719545), (25403067362137, 25403067362140), (25710962856467, 25710962856470), (26020031015501, 26020031015504),
  (26330266717115, 26330266717118), (26641664902766, 26641664902769), (26954220576195, 26954220576198), (27267928802175, 27267928802178),
  (27582784705288, 27582784705291)
]

private def supportGrid310SharedP101D32N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101D32N64[i.val]!⟩

private theorem supportGridValid310SharedP101D32N64 : supportGrid310SharedP101D32N64.Valid (101/69:ℚ) (101/69:ℚ) := by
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

private def model_packet2 : ClippedChartReplay 64 52 7 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101D32N64 (by decide) (101/69:ℚ) 86319296502308503930620906654428392544873448747049738713437712743198843315883371578830510928889694706924898144478949889809802256620700320887226075476447641294195493016110894431147180457925874799726428811232661939485948555615075602022519790228089815281602430337265894146235835903155335968188539947995576756615835581366975923157971842791701636870571294516433304685678213370854464672984311731269870364616939649714466325959355704590238223628201033189522185411600951348871472164252940796926567350092703108537212092325038065673268004169887364684107326084082866555451215519184322308230096462548459881462894563990167597298806577473642668765686372302723552542284086841399831956758497215338827419256833961617081382294275727865850781555707074334500611848289020420297205899358261265223493869719287916867027508043302594205428480210992348664245956635874679062958769923411128760669369242873029180365504298406808984619936430186667170464867504632940791816080504146765984156251221954310929148467978517241106826691037110706738385446138395485502255990581087578301450880002588726618599991636572071462234773310526747107565698690388123159149852277899826085569541930680048081713225028579172401197713533555905767793630414504928019540530943203637860590996042559755855399585107188787621016860164919121615421166372204315288694039710222365988350825174730498856633541517304301 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 52 7 4 :=
  .split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357776422528693847866795520917067822067595450921139582032272411039660985174231434492220919193578944129367166912442956541900319353341127633145838579902433932879627604313558172807938722651410943362952486015351835069517748865928241063446963842007296 (-20980518532841860853517/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357465734731212537296314157943742254158993072737823670834303328649477841493226409703255305340666010449414279403267398596385237409866967279028377948997225302990159827609518306314964053618418750183080690421589187737744233018535468101829699240804608 (-20978577579820676223729/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341412229514740057542057882594897183728644915527483327278435008985015286991032823491876053004345772582390174995185943239949808037304786593051001061439988979054990748993733516106021780226887094244149281898127069085718507770760201912995365421138176 (-104391346811739296958693/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357085840237057936028347475437014460389352183904700679756064056185503297427220305494068667595903181972886086482708987816683367818091069269534774456032073328503132958110653116372391111616611799812034167803328735890157998532647666016112143865716864 (-26220254496888382590783/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357212193901174507763217904838676910247739506401344445207057119958244944486112484291266137136093899543206036192959560083035429887044261837074412748649935165064228387322582718058604817050427113686742219097699826141581605054326372098842860907217157 (-104884965536326337257653/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3337902796215466571249308604041782229361938103647456909536799872863108635073146448045822968925533079668721384536586187679462787977116380823123935057693327707807700895767135154591323414040745830411800384696283670466414195583895681810596657116070016 (-104281708123823677210773/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3342222836066168653180889942049835696984669112387298089422179527103081412345006414635051128950943453013678868465390416740054492380794248754805264739643925478943485138242633635978227619853593494186186598196944868065952264116451193139204771524460806 (-20883334294597123952133/5425000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG4S5 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (101/32:ℚ) (101/69:ℚ) supportGrid310SharedP101D32N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101D32N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG4S5 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S5 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP253D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114458259936, 10114458259939), (10229327559133, 10229327559136), (10344606194813, 10344606194816),
  (10460292484219, 10460292484222), (10576384764231, 10576384764234), (10692881390989, 10692881390992), (10809780739530, 10809780739533),
  (10927081203429, 10927081203432), (11044781194456, 11044781194459), (11162879142236, 11162879142239), (11281373493919, 11281373493922),
  (11400262713863, 11400262713866), (11519545283320, 11519545283323), (11639219700130, 11639219700133), (11759284478427, 11759284478430),
  (11879738148344, 11879738148347), (12000579255740, 12000579255743), (12121806361913, 12121806361916), (12243418043341, 12243418043344),
  (12365412891412, 12365412891415), (12487789512175, 12487789512178), (12610546526083, 12610546526086), (12733682567754, 12733682567757),
  (12857196285730, 12857196285733), (12981086342245, 12981086342248), (13105351412999, 13105351413002), (13229990186931, 13229990186934),
  (13355001366009, 13355001366012), (13480383665011, 13480383665014), (13606135811323, 13606135811326), (13732256544731, 13732256544734),
  (13858744617229, 13858744617232), (13985598792819, 13985598792822), (14112817847325, 14112817847328), (14240400568207, 14240400568210),
  (14368345754380, 14368345754383), (14496652216033, 14496652216036), (14625318774463, 14625318774466), (14754344261894, 14754344261897),
  (14883727521323, 14883727521326), (15013467406346, 15013467406349), (15143562781007, 15143562781010), (15274012519636, 15274012519639),
  (15404815506700, 15404815506703), (15535970636652, 15535970636655), (15667476813782, 15667476813785), (15799332952077, 15799332952080),
  (15931537975079, 15931537975082), (16064090815746, 16064090815749), (16196990416318, 16196990416321), (16330235728182, 16330235728185),
  (16463825711748, 16463825711751), (16597759336314, 16597759336317), (16732035579948, 16732035579951), (16866653429360, 16866653429363),
  (17001611879787, 17001611879790), (17136909934870, 17136909934873), (17272546606545, 17272546606548), (17408520914923, 17408520914926),
  (17544831888184, 17544831888187), (17681478562465, 17681478562468), (17818459981754, 17818459981757), (17955775197787, 17955775197790),
  (18093423269939, 18093423269942), (18231403265132, 18231403265135), (18369714257726, 18369714257729), (18508355329428, 18508355329431),
  (18647325569196, 18647325569199), (18786624073141, 18786624073144), (18926249944437, 18926249944440), (19066202293233, 19066202293236),
  (19206480236560, 19206480236563), (19347082898245, 19347082898248), (19488009408825, 19488009408828), (19629258905463, 19629258905466),
  (19770830531867, 19770830531870), (19912723438202, 19912723438205), (20054936781019, 20054936781022), (20197469723167, 20197469723170),
  (20340321433725, 20340321433728), (20483491087918, 20483491087921), (20626977867046, 20626977867049), (20770780958411, 20770780958414),
  (20914899555243, 20914899555246), (21059332856630, 21059332856633), (21204080067448, 21204080067451), (21349140398292, 21349140398295),
  (21494513065407, 21494513065410), (21640197290626, 21640197290629), (21786192301301, 21786192301304), (21932497330237, 21932497330240),
  (22079111615633, 22079111615636), (22226034401019, 22226034401022), (22373264935192, 22373264935195), (22520802472157, 22520802472160),
  (22668646271068, 22668646271071), (22816795596172, 22816795596175), (22965249716745, 22965249716748), (23114007907044, 23114007907047),
  (23263069446244, 23263069446247), (23412433618386, 23412433618389), (23562099712324, 23562099712327), (23712067021671, 23712067021674),
  (23862334844747, 23862334844750), (24012902484525, 24012902484528), (24163769248585, 24163769248588), (24314934449058, 24314934449061),
  (24466397402584, 24466397402587), (24618157430257, 24618157430260), (24770213857581, 24770213857584), (24922566014420, 24922566014423),
  (25075213234955, 25075213234958), (25228154857637, 25228154857640), (25381390225142, 25381390225145), (25534918684324, 25534918684327),
  (25688739586176, 25688739586179), (25842852285785, 25842852285788), (25997256142286, 25997256142289), (26151950518828, 26151950518831),
  (26306934782524, 26306934782527), (26462208304417, 26462208304420), (26617770459437, 26617770459440), (26773620626362, 26773620626365),
  (26929758187777, 26929758187780), (27086182530041, 27086182530044), (27242893043243, 27242893043246), (27399889121169, 27399889121172),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP253D80N128[i.val]!⟩

private theorem supportGridValid310SharedP253D80N128 : supportGrid310SharedP253D80N128.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def model_packet3 : ClippedChartReplay 128 43 8 4 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) 536997342787870829154410840477359826535727227107662214726943527995229586791123899259971672506767510971665169802121161237644254394833884256827657829779963102777201764167399309504573472781646702714559634728062735061081396931948323593902697310432501963752995952526565176754441767427631693304623462061112399895695162554307732615358623680903806264558105228685635637902829510749841649802767791429492515073472033493743499516362838199185485812328099448519285031458639838406164555578049821578265117781774572569652785029776493713596254081520046695716931920551200902594657815620780142825358300744643843062132323036878053716370966833166873325543528544126139027021254950818266958476699868803134280924203733053396094695578627539758633434502815604802405454702498472806584591690174562092264639620018755126679556825669709892977279442078898708661162450558234024027941820963139543092319438633446708664048041641105129071872077866852750256782220328311957508462998653283488673286655390179623626427086635307074557747660031801581812644189980205307444260448706874304422675456010850642530657644217227579698430866660220201655678046810656236 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2234660681/625000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2234660681/625000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(886266733/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984622573543/5000000000000:ℚ),(35224174277/1250000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(39755268909/40000000000:ℚ),(8797621897/312500000000:ℚ),(34926626879/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(39755268909/40000000000:ℚ),(65652094113/1250000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4984622573543/5000000000000:ℚ),(35224174277/1250000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 43 8 4 :=
  .split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368691389122827839664088796008044879411752989583057887846022773302199181944416610698984536018897548301975918751676225558385280961598995042469907235499486884104955935063087450039005397201345105145334042751828243948610439120331977409597471223107840 (-6074059049463882362495121/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368600042534483614012800457314775605696195616664708812786103632189530385822366023803705623797964055693342330679760425728061753847169397175532883559016244825316900309863841572640891164458665162054040657061246345317409176739129797053093623469101312 (-242955773710305124039407/62620000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357894649550220895546439897738901069096501817252861663280494634087785855709450526074375160827652878882096878502483044249903790766163116716540737337523827625301089183839018468764859024205770042584930543655791576494472245735102365526061560411902208 (-3027295770536276588344953/782750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368140105820203450468681175778436825755222107054071169620371194836332065031805567849025384352867263344514861785852905749723162775561344354333154198935974648965283116395022462021734521104203991672168540074441317694041237117552612448071172678668549 (-12146130032543031137427/3131000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368157661451952256745929375707161054230647723522054969156949392759414007315105528869459609688800812206370875269440619628348931235464123588186909981916434525989277368185002048425753515845114830182310931892737794622790583475828849136992240760705285 (-6073096674214031980870557/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354738256358850436413244697641085867418429970866466254693972306186071621667940461094943785845110110780292634050755002593143445282817426077128347699977945819332989082763558116528243373893623026974089128996332933024505875070110530262876682749849861 (-3024450091147228214535003/782750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3367577882806399678861155137001229000093420449563224440320251816075131935818037061967813969218697174630004415163453480548447668525306679510078461943411091427837983429734218239203395752301973136438221812199678032498104501740625344755042582558068999 (-1518012793698626100555177/391375000000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (101/32:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG4S6 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed323BoxG4S6 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S6 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP509D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228697150141, 10228697150144), (10459013079685, 10459013079688), (10690934458853, 10690934458856),
  (10924448265647, 10924448265650), (11159541774312, 11159541774315), (11396202544380, 11396202544383), (11634418410277, 11634418410280),
  (11874177471452, 11874177471455), (12115468082989, 12115468082992), (12358278846678, 12358278846681), (12602598602513, 12602598602516),
  (12848416420597, 12848416420600), (13095721593418, 13095721593421), (13344503628493, 13344503628496), (13594752241332, 13594752241335),
  (13846457348730, 13846457348733), (14099609062356, 14099609062359), (14354197682616, 14354197682619), (14610213692787, 14610213692790),
  (14867647753402, 14867647753405), (15126490696872, 15126490696875), (15386733522332, 15386733522335), (15648367390699, 15648367390702),
  (15911383619935, 15911383619938), (16175773680498, 16175773680501), (16441529190974, 16441529190977), (16708641913885, 16708641913888),
  (16977103751659, 16977103751662), (17246906742753, 17246906742756), (17518043057925, 17518043057928), (17790504996654, 17790504996657),
  (18064284983680, 18064284983683), (18339375565684, 18339375565687), (18615769408084, 18615769408087), (18893459291950, 18893459291953),
  (19172438111023, 19172438111026), (19452698868851, 19452698868854), (19734234676015, 19734234676018), (20017038747456, 20017038747459),
  (20301104399896, 20301104399899), (20586425049345, 20586425049348), (20872994208689, 20872994208692), (21160805485366, 21160805485369),
  (21449852579114, 21449852579117), (21740129279791, 21740129279794), (22031629465275, 22031629465278), (22324347099421, 22324347099424),
  (22618276230090, 22618276230093), (22913410987238, 22913410987241), (23209745581068, 23209745581071), (23507274300235, 23507274300238),
  (23805991510108, 23805991510111), (24105891651088, 24105891651091), (24406969236973, 24406969236976), (24709218853377, 24709218853380),
  (25012635156187, 25012635156190), (25317212870078, 25317212870081), (25622946787064, 25622946787067), (25929831765089, 25929831765092),
  (26237862726666, 26237862726669), (26547034657549, 26547034657552), (26857342605445, 26857342605448), (27168781678763, 27168781678766),
  (27481347045396, 27481347045399)
]

private def supportGrid310SharedP509D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP509D160N64[i.val]!⟩

private theorem supportGridValid310SharedP509D160N64 : supportGrid310SharedP509D160N64.Valid (509/349:ℚ) (509/349:ℚ) := by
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

private def model_packet4 : ClippedChartReplay 64 64 6 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP509D160N64 (by decide) (509/349:ℚ) 1960250685376535615930762307832907727208265415657957874311919775718948939821300094567830929621126716140638843792415533038231174713906793779781794580847010003803223299422481033649824224787412972385489442494480082608416444293090081326791495645206791561125799520219743907940068735832009689055829434232499967514605239819736782811936452702304695808321478675442649557612634029836709545538534527107627793464782615072476548186577727041845808862033326821443526352350565780440843078671887445753426688218385874298329198026899829943655774755110294954967891050723254103312480649542623920364242073574276124880176708720306034012455577630744257499972823379924595496351092100033362718359600826495224924694799948213372559713329346170135434541259256605841211500685153595606816829921726958414407769333174934361677992127724117236543171191372981121624098754596491182343649596501512964907128736487964477423034496219205597314536575828978620468058561361310237910684192834491443941527644076802678926031513967370310021734983201091347879087616269630853730098388168853249221690837569635395594005370837823251585711846967891919956416024704343387488150092606596108551568639104929962278998108340253931896948078792680135049513929270537223002154191373595620044823440013720368651949810087772869172156600344607166903423491067599138666304282973853703550366425186239706646626084075963712859846031877185423362950872247485219360806118558192862901092067771090530632359000804755288868694296669313611941201049104413741431262613115874424339125255335222266496665649605956584373904518885695807465062631206450274224354224298831187121783036179433282399383806252315614053035690543803337613337005626362662835 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 64 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399345762192797173700623825121230036723257384806406337543996226037340708165893795890792956504995594434361245662622420010729623212530822521662231499579508881360181638525339910816976467725991732210791032434479164227273900268127089886698398647144704 (-192679477762639952006313/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398865378637384645676075605618943533024322224250258961396291496290596424282122984465095464436660613840783344585041848460784293732799523723103569825278361630398520756136686729606205365690947215611230499629679556729837770030203810174037773586616576 (-1541218050166882543476333/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399097378655171784774844833696313849952710726206409771082896547276421466023841246902006686936610528120399302862110852674226159941323946454445194604798618369969081796303530920764186569870948012854426151126036919668746212794222048091095137608356096 (-1541323200722609114207529/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398662446995014927737063833273357973280045299230492768369862201875938430640445602939558846567655492887096058081043413058027691914997804919550075794545417238760275040108676179044601982516592397860988592541681399624298242211022978280703299141849344 (-308225198816190718826823/78740000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3383555278889384596666201435365824709156939061952846988560914416719147108878603114779926972810326745068986979020071746630206334014543153569703484957749913626581948358454935643743979386341399357070291775186154132025250438839829740297184740853477507 (-76713783429935890136901/19685000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400424339574246449738219720502954535099188055395407369716970339373521858849207147492302472634180622024614116454937661044218614510578085884522276783579925043681656832392883420545470746687558485249180839031284636972857588556032955890263761670291586 (-770962453317182784068907/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400335441397451656042324030901261780960338430776885055932875390585950242137097550442947699098123965661692153748838948579024891358647107267089046846393262335568871453049031269702970336176268076009902444455139991906183450260483955983281404869431556 (-77094230044943625481533/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384499975043549125917632534318775903050152203939748712792901645434010210647702185881179654122685953777205910759815830867232193019277220963964111057751952966798573918510533819508769699460346683974920450006455935302267808167235474635554939403325700 (-383676003746007394618383/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393077021171017042364934001371343053432872724211521272160088580228994330710862274941187464185365371725667593832251490417152799187006491566805517183018479757712220423028266803889533252663371833020522500558766433921904397127231268005461532680474885 (-384648323474782879757097/98425000000000000000000:ℚ) true))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (127/40:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG4S9 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (127/40:ℚ) (509/160:ℚ) (509/349:ℚ) supportGrid310SharedP509D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP509D160N64,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Signed323BoxG4S9 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet4.core.signs i (model_packet4.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S9 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S3, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S4, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S5, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S6, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S9⟩

#print axioms solution
