-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off20MaxS0_Box323Off20MaxS5_Box323Off20MaxS6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:41:28.621146+00:00
-- url     : https://prove2.me/submissions/78cb7539-a57b-48f2-a3db-8001099872c0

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

private def gridExponents310SharedP249D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231063560610, 10231063560613), (10463816071566, 10463816071569), (10698244006902, 10698244006905),
  (10934334149981, 10934334149984), (11172073581951, 11172073581954), (11411449670808, 11411449670811), (11652450061005, 11652450061008),
  (11895062663576, 11895062663579), (12139275646751, 12139275646754), (12385077427024, 12385077427027), (12632456660648, 12632456660651),
  (12881402235532, 12881402235535), (13131903263512, 13131903263515), (13383949072982, 13383949072985), (13637529201857, 13637529201860),
  (13892633390848, 13892633390851), (14149251577042, 14149251577045), (14407373887755, 14407373887758), (14666990634651, 14666990634654),
  (14928092308118, 14928092308121), (15190669571874, 15190669571877), (15454713257799, 15454713257802), (15720214360984, 15720214360987),
  (15987164034973, 15987164034976), (16255553587204, 16255553587207), (16525374474626, 16525374474629), (16796618299492, 16796618299495),
  (17069276805313, 17069276805316), (17343341872969, 17343341872972), (17618805516965, 17618805516968), (17895659881833, 17895659881836),
  (18173897238661, 18173897238664), (18453509981757, 18453509981760), (18734490625431, 18734490625434), (19016831800891, 19016831800894),
  (19300526253254, 19300526253257), (19585566838662, 19585566838665), (19871946521495, 19871946521498), (20159658371686, 20159658371689),
  (20448695562123, 20448695562126), (20739051366145, 20739051366148), (21030719155117, 21030719155120), (21323692396088, 21323692396091),
  (21617964649529, 21617964649532), (21913529567139, 21913529567142), (22210380889727, 22210380889730), (22508512445162, 22508512445165),
  (22807918146385, 22807918146388), (23108591989487, 23108591989490), (23410528051844, 23410528051847), (23713720490315, 23713720490318),
  (24018163539489, 24018163539492), (24323851509988, 24323851509991), (24630778786824, 24630778786827), (24938939827801, 24938939827804),
  (25248329161969, 25248329161972), (25558941388118, 25558941388121), (25870771173317, 25870771173320), (26183813251505, 26183813251508),
  (26498062422105, 26498062422108), (26813513548694, 26813513548697), (27130161557700, 27130161557703), (27448001437143, 27448001437146),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP249D80N64[i.val]!⟩

private theorem supportGridValid310SharedP249D80N64 : supportGrid310SharedP249D80N64.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[406736874948313022689178056035804337771934711901579596747193409645992045497425338808738982227513360240013487298907463643505803861720294809660293515131067343822763457920596655789127470881781840914947640469729767920127821223531648270913906745194477637606114179783688926737837548585925622858556870001143488692722185196755169301165201059834428316266865672505505046818323249800020385927253482343214897963813395488859717,
  948055171958209123923445318617315404686115022300335274864015605151035809527651991492881937161152337093837612371277140034337873087329769892390502304880077525237975221282893730895230739939120376231975318595853608761648587877175573258009865405380792658065794334254198906516258060779439827428850993840465611722426901013532293390710668152826176974073698626990324287745600569307704664005185576999676946179287181408791976,
  467852812453850165498660097785789444311037385066560151530540184508645709828697051773962826908784764025413880261645868294618855665553167891982163620077167509765047729343685882680605162432780197314936470158110022578729136399712535117011905856983850817838465891514238021692281974493728882720996126612157075619528082789093861807900614172966646031832914435034060393849094957276267445952272496066894962132907778328197592,
  949961199438479329882032634440927963061316297858366660611978429262059799416501252701337666312955634481983649603263920839179411841074758368794309761337225725886790315317621142365715156015771956274633786911133424484966746287906455469469384190848875337899285114377830484162329959480355419581272227318932323079445260044679065408173594210580269689495601375954106135761657196327866701522552772557999247810861952035933719,
  948177596677402980928031810915231966201845721114296628953951656441112500281022249612824921110069658491693875686356751272632497526248855583376269193934126667331615313789925910679243418555291503325057461024325401925991767404197841748032235815743754043628803867758772432346982179878389537250730396899189206889918275322407607919808050508369488418154589521107496638878794720013153548941295923808587854373716262251843465,
  949371417065633013187069712079376060328468014908434004725249817756401987006789538990193554950535934755368096963626941825528190074198228721952851452388139309806392607652133046865554828843897140146188675407006925161291604584777544010556410565067828416179281172713179162312729096444791814070078185489057289678978091950484374738208827539776101642863419121077468008956914886598315058224132802147486418278296883123648271,
  961733568940646376007244674784313320004605514929138499223469857160081747347634807405378904658299029892568993507410403971350846412782163566792155608369222684436468285601368662219362907669012736760916069844337869916657475878824793957726414938206217394065855424673282525115208541196752792139334590849656486211583757524584631341888664800518728033197138140478572589264807769874146245477374658801274660729222928196657861,
  1012891966156696231078627132012797884851559833969471450484210689685547453392887352944295296639581869807684091016363146394639963726560945342930314830866494332954113643022635581767941910260115316963147838062766305502715658679637456119919126221363301333267826735337343087246635811358321384166089956086497050207172614528309236306160188836988759185694918625795031978426346281229102528195435241065706135055909465637266349,
  944242656430513095563703100456808186442067671059533497255879341857929289793865130502258454743659306634841665736834429845726669235752472022720060372631277148211143876914779001715141717169923571024144206080478128884684866112741646249269742706670243602949627339674857017744793959005943142308275584304182864429484345629469986522476855820423727030963455635677785831743108674223253294833649684635687571167246267502874129,
  443331314026258088370141277956328887574279802604603268534750268997850691451480297412760841762403274121796468495698728462286603571947982095617790572504831603630554371765986530173456948280784187299946339113185692470014218524482354830069033576395983871132612756172154582212767606436714664356741776808450484999468916379050103648585840947376106366555495566716912247225804190961354998295207614233449360747024162437038435,
  267816523401793982744722319946647106720026810879229317867283185293980465491803]

private def model_packet0 : ClippedChartReplay 64 163 18 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N64 (by decide) (249/169:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996079989557/10000000000000:ℚ),(564673791/78125000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4987762835089/5000000000000:ℚ),(12836081179/625000000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4970388027591/5000000000000:ℚ),(6431366607/156250000000:ℚ),(5095556137/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 163 18 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269273690246276685347062352610985445550093302729708182363915041940931376136348687232416531248600497813816730377246852201476843393542171502186401496056600496412593063604782318033620335466205314344663839850441140784128572234199470698472524666781825 (-1882721117788230021/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269700547357706228651145784810428731027857304886406787550234722509132441722920014574253825337741994923732554852159153524834031744675379354935657695689886976661518712005450097715728137333412756870852695510005302096732959390536559530658102406709506 (-941483445604553409/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269617483693540574149822353968901609165442003809679849027054574852036230356669418813350849220810970707620446534076685844463336505850946083452965400292619264489574775459188028355235577661319512830236162899728899108767629806236516439535737869869186 (-1882919043092030283/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3267829596276792842189364793988823037422967927344543929462925457977994542360920691352258031198322796737014662552314062320075498609831841534204704693852457240700745706370424988708151781748456933362445834438574673669404131468374557306394312758427905 (-470472372176843139/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254294620949164539622867651364702359582657286035145104578525883813964295378615820954489178202946361239461669092306969013862126425642100661681342958571097957425090023791611434689250849571612716411833332452501251685005772754175250949681421446537346 (-1874094914576236453/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269336671726349497150045096819674352712827548294056230116557718814011321555421335134798322927382589172004148830894233293606203342916704614908475293179961847082460295206401535328042795357525867504330580999931515150088888129220068260960461948194944 (-941378658396328341/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265505063932855867941384767749598532462149458176903456308517083381045648955227226630865318316596296634132193366835878335718683316346156240844561310304337618840273449895462278333384267738130261819220648587103432047155800254956839765453632757223552 (-188055079765070551/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240903112119569376616667261620532674164641025369952800469489531835303053622987477322700641791030487707678600140628689500421749107601333967547507531637058628980398157131395272298939313036801944384059521743284404887626316187558600149317171381473408 (-1866382948448454789/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269439036166666468089405603653667287180528766753571289055452721028160815263893650038448272982367803010142139432965151654992010804233100472248857758119045829248740622559945610810302664562632714582607635543913610988815299543898803166951211799728257 (-1882816281894933321/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269742951761990413026616366104585711751040402827670495244049805479031692287655107606583530665171453049814004664965171169098372795424729832968995347799886461822023661745082949684403478926120951469021917771252993718624253607392752678466813620551943 (-1882991319934036907/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269792935823305352850812401896383679972531097117370493350802260589384274306155024567610453415973808333029335142194814939534537771682991362786845479734390663539829608608330100627420252761482954995131088287911888468764598850648666327978310079774979 (-470755036204560011/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269694738892008795120454840214506860463017801847336940694332052070635935919176910311955067914190826872408227668193307239120741767425493093370700417456909557830851636076257528827996375567670860648102182811696142007231987639139871708888406895264010 (-941481758317621539/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263084053755092957128998283228639324429196540699327171998438054709957307105366102175615777870204694949541040799301005502931262983501085723374961606110264093244341582427786533886596777706487667568932378907868285362235432125839631443925510986309761 (-939578285659876791/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268403722738236230883771553607024422282595641956745149881518097565192395170483809081449486167096765469015621684123117082305256251632390679517202743903983593237926786571511635733245813623920823705532286111051017940217647735967060351548899479945473 (-941110032571063721/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268517026889732445794092564964043529126947736967469391270427764262200044509920048446275524925720138382720883493172486006773492581963968566185446784149743919885408843924993677836148643486115387668881525394644671232545237330153745490896692096958721 (-1882285316000415963/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269875530642706629126981392543941810590318804153746276451632022033007671636527833662152807452248603932921602218521624544209723148588902809352973517256854248358088672462491282706191137272026846463846463056165154923790953963828641168632002010579204 (-941533841949958419/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268011638280196670698247171786020560516769793078045124470533887195067201370609243128795247155706347066530378539067372845859459059182911231466917679807031447423954179286226847953580866243290172472644916528563480475450972089848529199942946187542788 (-1881994323043474273/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267312955392901587813215077521750047268237744244067736917944370543343619203225717712861659287084667394923614963410720075503904061704132716406274823544197512047641845254666378420729218298860217136072719009343471638278021014614888950698705921409294 (-940795944096576881/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3253084272141871262846552204125052847433309682430161379319607387030999847225079180869059245239403924786277257710172504067447426320026013767502242564106662212358629851559016849530517185864513657329611726775418515839896620473666979378227837642113295 (-1873397827789265673/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268517365499840455827792702944846965655104225627512151544538596468048021553107411083303839659193070075329858709777141223500411632665477328258076461117109178254680708590208563053512637945339227828137585659327759169129793877346280800630292233937168 (-47057137376796622793/12500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266117218914111954888308502163406930901543413115093011948727641548738857900503895859947402344639352878606180334276097264452194481042816386811915992715911632855136115907619365209912775817128389467084223368711145709059724166641031464090940985086082 (-470225823379718827/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268681930012289536701559501085422055372410110264810206766566574816842866380067477811449110889070607648508842467859531925446963464404577042082671262501757282480022668085659422011602281088071298346639909797947999267574408073736246998664503481413762 (-117648766488861113/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252592896781417745219353844924898878603697615807341132418888989329085558324807603947636582279657436221408938629202363310877620663863059029402905684706394549751283067700243163538116683641500175682264754937610769299771265528735761073749604152803589 (-1873114898943281249/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264153957508393888693655777894872178290511984186091998391556185708442661655186203871403295592666114291777142574634407075442520854290755137918677209156613589758076432016445733221746086203685184404446907627954509476339076124871562337519945334378626 (-1879772690203454511/500000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤163) (j : Fin n) :
    Fin 163 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough163 : ∀ j : Fin 35,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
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
  by_cases h163 : j.val<163
  · let offset : Fin 35 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough163 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269273690246276685347062352610985445550093302729708182363915041940931376136348687232416531248600497813816730377246852201476843393542171502186401496056600496412593063604782318033620335466205314344663839850441140784128572234199470698472524666781825 (-1882721117788230021/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269700547357706228651145784810428731027857304886406787550234722509132441722920014574253825337741994923732554852159153524834031744675379354935657695689886976661518712005450097715728137333412756870852695510005302096732959390536559530658102406709506 (-941483445604553409/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269617483693540574149822353968901609165442003809679849027054574852036230356669418813350849220810970707620446534076685844463336505850946083452965400292619264489574775459188028355235577661319512830236162899728899108767629806236516439535737869869186 (-1882919043092030283/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3267829596276792842189364793988823037422967927344543929462925457977994542360920691352258031198322796737014662552314062320075498609831841534204704693852457240700745706370424988708151781748456933362445834438574673669404131468374557306394312758427905 (-470472372176843139/125000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3254294620949164539622867651364702359582657286035145104578525883813964295378615820954489178202946361239461669092306969013862126425642100661681342958571097957425090023791611434689250849571612716411833332452501251685005772754175250949681421446537346 (-1874094914576236453/500000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 true packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269336671726349497150045096819674352712827548294056230116557718814011321555421335134798322927382589172004148830894233293606203342916704614908475293179961847082460295206401535328042795357525867504330580999931515150088888129220068260960461948194944 (-941378658396328341/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265505063932855867941384767749598532462149458176903456308517083381045648955227226630865318316596296634132193366835878335718683316346156240844561310304337618840273449895462278333384267738130261819220648587103432047155800254956839765453632757223552 (-188055079765070551/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240903112119569376616667261620532674164641025369952800469489531835303053622987477322700641791030487707678600140628689500421749107601333967547507531637058628980398157131395272298939313036801944384059521743284404887626316187558600149317171381473408 (-1866382948448454789/500000000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 163 18 4 :=
  .split 0 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3269439036166666468089405603653667287180528766753571289055452721028160815263893650038448272982367803010142139432965151654992010804233100472248857758119045829248740622559945610810302664562632714582607635543913610988815299543898803166951211799728257 (-1882816281894933321/500000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269742951761990413026616366104585711751040402827670495244049805479031692287655107606583530665171453049814004664965171169098372795424729832968995347799886461822023661745082949684403478926120951469021917771252993718624253607392752678466813620551943 (-1882991319934036907/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269792935823305352850812401896383679972531097117370493350802260589384274306155024567610453415973808333029335142194814939534537771682991362786845479734390663539829608608330100627420252761482954995131088287911888468764598850648666327978310079774979 (-470755036204560011/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269694738892008795120454840214506860463017801847336940694332052070635935919176910311955067914190826872408227668193307239120741767425493093370700417456909557830851636076257528827996375567670860648102182811696142007231987639139871708888406895264010 (-941481758317621539/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263084053755092957128998283228639324429196540699327171998438054709957307105366102175615777870204694949541040799301005502931262983501085723374961606110264093244341582427786533886596777706487667568932378907868285362235432125839631443925510986309761 (-939578285659876791/250000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 163 18 4 :=
  .split 0 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3268403722738236230883771553607024422282595641956745149881518097565192395170483809081449486167096765469015621684123117082305256251632390679517202743903983593237926786571511635733245813623920823705532286111051017940217647735967060351548899479945473 (-941110032571063721/250000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 163 18 4 :=
  .split 1 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3268517026889732445794092564964043529126947736967469391270427764262200044509920048446275524925720138382720883493172486006773492581963968566185446784149743919885408843924993677836148643486115387668881525394644671232545237330153745490896692096958721 (-1882285316000415963/500000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269875530642706629126981392543941810590318804153746276451632022033007671636527833662152807452248603932921602218521624544209723148588902809352973517256854248358088672462491282706191137272026846463846463056165154923790953963828641168632002010579204 (-941533841949958419/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268011638280196670698247171786020560516769793078045124470533887195067201370609243128795247155706347066530378539067372845859459059182911231466917679807031447423954179286226847953580866243290172472644916528563480475450972089848529199942946187542788 (-1881994323043474273/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267312955392901587813215077521750047268237744244067736917944370543343619203225717712861659287084667394923614963410720075503904061704132716406274823544197512047641845254666378420729218298860217136072719009343471638278021014614888950698705921409294 (-940795944096576881/250000000000000000:ℚ) true))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 163 18 4 :=
  .split 0 false packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3253084272141871262846552204125052847433309682430161379319607387030999847225079180869059245239403924786277257710172504067447426320026013767502242564106662212358629851559016849530517185864513657329611726775418515839896620473666979378227837642113295 (-1873397827789265673/500000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 163 18 4 :=
  .split 2 true packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 163 18 4 :=
  .split 1 false packedTree4_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 163 18 4 :=
  .leaf (decodeClippedLeaf 16 3268517365499840455827792702944846965655104225627512151544538596468048021553107411083303839659193070075329858709777141223500411632665477328258076461117109178254680708590208563053512637945339227828137585659327759169129793877346280800630292233937168 (-47057137376796622793/12500000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 163 18 4 :=
  .split 1 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 163 18 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266117218914111954888308502163406930901543413115093011948727641548738857900503895859947402344639352878606180334276097264452194481042816386811915992715911632855136115907619365209912775817128389467084223368711145709059724166641031464090940985086082 (-470225823379718827/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268681930012289536701559501085422055372410110264810206766566574816842866380067477811449110889070607648508842467859531925446963464404577042082671262501757282480022668085659422011602281088071298346639909797947999267574408073736246998664503481413762 (-117648766488861113/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252592896781417745219353844924898878603697615807341132418888989329085558324807603947636582279657436221408938629202363310877620663863059029402905684706394549751283067700243163538116683641500175682264754937610769299771265528735761073749604152803589 (-1873114898943281249/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264153957508393888693655777894872178290511984186091998391556185708442661655186203871403295592666114291777142574634407075442520854290755137918677209156613589758076432016445733221746086203685184404446907627954509476339076124871562337519945334378626 (-1879772690203454511/500000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 163 18 4 :=
  .split 0 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree20_packet0 from rfl]
  exact packedTree20OK_packet0

private theorem numeric310Signed323BoxG13S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG13S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed323BoxG13S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[867765073494043577479518450095424811982389903370101751928414156510307241612038356966932058921774990613530445405923877341865439421839913206580609938091440319643904236295586019884307507098889005547840789290137183371784595112047628331562023215380673194190086031827439606474431534286280027521745830683800404793199353948820315178283004562257979279513364001585049653319170787369744288318785532637021370405492408086371604,
  872651235517683847665511212169061473452119112854357002095991806717062097265130794227370300468490224054801759678989227980873213164286046751054246953536075098535641292462351669650776689372058807598238961315017568058879022143516341469795541737154357820315415727421124642519784370409788054866632964554746942744763859203027641497634251312006802624859353298149883276902241522139236919006809987338522747041174712059642373,
  949161822693779619244678467517748454898667799474164783090874978828526457822133586137584354354578965380013531059311512959973657826987546929773082614240956480228727565982776139761611663054911257135415043545728750091352579610213973882849242432376661890143502331101913830154724730700353230652998474099013083632795953810291209366175969060104294785651967075679081173953652567835931260137223558213594814458862601832878865,
  417171625318401272202446594593238621623568545891143969440472376903566037848494721181977286336148901044235905390674411067312952771383748400629158964343840315525575495244819294122520754862057130905123196788981308891382418305406807081163811873422908245853048084639823776536967284908889371146858316333051994205211560216955549971373025375966163659268968925925674021919560370082958169514888239941385806042713627667087446,
  413896909732856584798227830386834055024550509397979060794900309214044703156816286422878023845355666945550354392336223265054422655951847316739936928606464389663412022052783417735884354191733815023311233407246767704020311912847196041909588289072602260020475013625842865212191227746817844016266340227741927639753702854928312066338659891677651320523718577698862741061978319912814952729500839795318178858260930541096285,
  953940763869993648586218378273793327350336008081849596590372573548964988587983356850010392105557601113843207413773553919409370070464728660649133262366900104382887448298558818825218208398114505002453437606002501187074597808976535503686060876518183901700906751495191041602370732351143922663154588038247749174229926405096539304875466673422015061929673958973626924148357718930124004761267185588066984248148231178566110,
  867718989097503647501702877864323051093995508773964969728331453786663068908792903104532718911090741746831912581732755595498919386562062025700168118695907227956560428662053292649922864416681734771886670994448476387749609397633637373579556682784046094776838146552713369943275642476234253484986723594304688024875227479317843851410720471615726749064345664790066755463846908449086968701912727991363848013103393943603630,
  957433427351238368611599575370476102940158637218890985935048845669676133312880029422020895966547403331557863927982072617692753395641102371520693148774105830320258728560132755039994992262861338718600299332486121586886133219611560795709158581453620528534660279747042277455376871873107892221057188263712899032753818920622032902635721957475115088980272869806538825852867616910060841620385363227381046408717452328233669,
  961694666658163766226231685451246484997759202275073751124872838670758165599794321052408996013681500324411686826929396004579039804229089393606777140724171681923226246088923477824474155453993614184248307713218308126313405675421332373066031563736639164564305405064134296237350882295720625791123085205631214495460793383677444338053686930447442026953681194257982856085243422842038423119441813939405554025871246082317407,
  945703402545819172817977504781121312547265328649332513718286673746879574791996793311735442840579510412136767745281969502797835393142485860983249222203527116194729397305490876935645778208417135928868996193482520213066901393759971254583851441434713895115395700491264952369631843728477847512369647027444816368354246359450344315524442648271634268244100989127906045967692794136935883043703566077549090119691826509800518,
  125407549458773330764347849496849952808589438391802716117874770694276357275154080399451401385497455355244553823864141080032802586536285094421690601555046691]

private def model_packet1 : ClippedChartReplay 128 166 19 4 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984798578149/5000000000000:ℚ),(17419356917/625000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(17419356917/625000000000:ℚ),(17289663093/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245972709/312500000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990752096173/5000000000000:ℚ),(11449363061/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999658097237/1000000000000:ℚ),(3910973049/625000000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990752096173/5000000000000:ℚ),(11449363061/625000000000:ℚ),(491477383/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(491477383/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998633205283/2000000000000:ℚ),(195527867/31250000000:ℚ),(976813689/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245972709/312500000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499145450947/2500000000000:ℚ),(195527867/31250000000:ℚ),(491477383/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999658097237/1000000000000:ℚ),(3910973049/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978090843039/10000000000000:ℚ),(2862037257/156250000000:ℚ),(976813689/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998633205283/2000000000000:ℚ),(195527867/31250000000:ℚ),(976813689/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4972792687109/5000000000000:ℚ),(23422302437/625000000000:ℚ),(2193936599/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17419356917/625000000000:ℚ),(-6509265807/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 166 19 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379450907630495599146312956687485297624377761725268859144595893553010328362066995692356491983772507286699774277158792866029636329469487158379883576710170888927761543346367457082407492827813074217075735970453367142014308464022920875353111701303552 (-1387619444900344069024179/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379067991692300941904519734469414305473236712918026423728710393604676878149605773594971312460274243810339184157814186082851859803358749540596883063469651993639371404965215826885841323187032142576469518952312571620046360085888965822211836574773504 (-1387462237158549156319749/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367765915604020733535191674218518261262540415155652855362645571214192995989934779376454060193475480394515203185244860172622695289316058784324028130876947245196339004556893101877420034129675567550366159426897057627826405241351850637656007604781186 (-691410766450859485572617/178250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3378837762865847077506847121200942909353843451716260660222631930261026650973237429103338182244633168755177564850901302209274441293907647146101888434653863855810554385946913330378613325358726190131848783618487855477073138334746352929388749569843328 (-1387367712928386090607839/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376156491749750956241303830884871875695842471869007028670399127464182181823002165019727906404302839530741327312223001919370834422988126968965724429071939708209671468106523092252494498334717370459195918845913683422893510928290951056553298818560128 (-693133364985452806277641/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360095511063973665720374344720393658632800459428131481114434517747183196981051174597079546576456022350406614244015803963336330039122607824358407663099569048518847176542376498505890078213632208301311137045811060627257648591103696972730559854956675 (-689836017787471214535963/178250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378611076422060578889105476701188020467539078394416067814336016351343622586582926751656689479830208788956215205864305140380360466444473742891467438526708026103725111136429926471631949913363223991095684550839474809270309857376665810193727261188225 (-693637310541899558444057/178250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379451689038436933034119294957962979853377105762274163505439017228623171083171950949399901968982506872076062168117596068550731289597398560372901550818708830947197455473877388114680596250339304900935474096886319144203200422911470584339679120535814 (-277523949503201309011349/71300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379266573497130167151402613123704142438518678962334952428832863807340502799771086285233490119352099387237244260029485227579121015093780540737226080584950608260660335354867681625557720231361695267928641046338942553481017277829613505742041062912265 (-5420092947022496838189/1392578125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379218256439423515169300183219336976145355759070594474663832772294632605969121622992968886942357534610104786670194453372249367833112235619110722655994972481123634047272317494373770034777078317776371046858627526938705740750047287841287295303758089 (-346880978721691773433307/89125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379323512089123424791842993664527205531342955959775321525777798143167038923532617270511673999260957742430611046683899033287968758978757476819235966882290909437255421777541747271086742574469859977740683609208189690469672062038751613545824403665164 (-1387567153371685920356163/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372009090960224881190241551437587175917577102211111296294889362063267504367027021196467024879720322901245926730741340350633801814589434394869722458056870753691000495028989568956597616962185677665616476111498430173107893183689206297152936052093057 (-1384563819854475689300447/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378076020357684578734085394788848273497828990691161374445892225392243143957493938899476276200162591086058344101802118221585560887725048601846001764987808214156558195548684377453507153503977406741741804839791779180015872090170402233024499104051329 (-1387054907830816951193079/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376194103518661363255032221020223717639432737210765117869542982926461617066690213245019339542556655883467607253100550728166420958987472658198340167125541726793672541886921642997108343935089103707552205051235902511002495765285478984059320921575553 (-5415164783902788101973/1392578125000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379249200193901402317126836786237123469807168046768268530461023373090617457826339712591354901848094480341203188723934644603733058239357520692547132486434882624162666858456227683463765023943726828314679181181745495338102841368057023480033359458432 (-138753664088604957026337/35650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379338853731705362146122659017097893198008899639934700718804833880541473590189970302573443126628238212522017447744382906971158039571420164448197676872211371907295457594170219742511541971543497510620774785441184085967413020644397645840645683458176 (-173446679901150098689329/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379182494002640619124342208317738092810729668520202811691248290765045627978221827034334018335899761801701350116843721828282305279780676315756761667698382063738189303709159698091752080466734017171317687384598926186138037541693500221227326512947328 (-1387509222778371064753971/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3371464944516798021371455522741282015350491466324498853470784196475996474124467985739942024530194260068590394281408413092023332263224202920953099392181225254507258861963885646898409495368466170142217197820577234401652302856529911459340765725507712 (-173042546956622408715333/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377855012144938754991214244594163587814441553272571475037751523477903132631774170947110665971725290036641229379832656492718054726482968853554902524953923239853455611753925128255999857928667735964649923872929828867746248300303549856990500784410752 (-138696416104191851404433/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378593651024968467253324989309249868077175028415022850909743576206482730645230211838755878330650325220811315836406444700896714145482842845508778333723430352869753162705533987741516932306520455709879108671114383969235137380505973007426240187805955 (-1387267444862842981484277/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379459971962615508355023343017730289459074532216798333693205525611501134467271685799718524180736961731643150126342227052478934982332481488641579975829003944424117733229492358156875117020266357841145019841979295881594758063710644597568081162481921 (-693811580785778113030209/178250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3364340457611511109253997643694672368351477025171647340709413007659128392100995121692290875934143717746838293441184569210132536075379211309579423515423215128033713534983722798267181882066856399085944560631640323615195526695087662453680155012182288 (-345353757947018310643247/89125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377223973138433081843219689191643442705263265846293906912479242648460868263918012028779713410342050483497876900681059548128606972434965783651631320400694705956322385302182365017682245026789743944745993355451902290367753707195367886850243775459601 (-1386705062088606461137467/356500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376493591135650410924889701053609501574398064717664215802399706328785784503784264935000221036040696057194608967627417626033307810632381902106423661840646946299769962671382374477105485736764628871149279122173249961242323426300418108754330802409602 (-693202580614758292035169/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379001051078658682351739251097844807463076984772543726565671964623245922979220070424219820186004263170169521243439398436038418011618715829496513195230280039198093793325882396213307858919490592074896923654805312748762627303768250600456554325381250 (-693717380121128660057259/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360235383085475872069603484176863137562332468213845902549924063740568892809924044418011077948419630632045581886739373467715533574500548306743107411061758070547865592240736836193629740571155788190601619157902883408980311205587986971083396476235906 (-172466184042953776676759/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373444224785314676017823302968174054392565300319525285661044071481875575828256069259357506484216291091637926829582828961632124227106100400460004347667045961641958600401028181109548116955817546713354900206942763805427108689327884365647861830529154 (-55406123521470314238603/14260000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤166) (j : Fin n) :
    Fin 166 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough166 : ∀ j : Fin 38,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h166 : j.val<166
  · let offset : Fin 38 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough166 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379450907630495599146312956687485297624377761725268859144595893553010328362066995692356491983772507286699774277158792866029636329469487158379883576710170888927761543346367457082407492827813074217075735970453367142014308464022920875353111701303552 (-1387619444900344069024179/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379067991692300941904519734469414305473236712918026423728710393604676878149605773594971312460274243810339184157814186082851859803358749540596883063469651993639371404965215826885841323187032142576469518952312571620046360085888965822211836574773504 (-1387462237158549156319749/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367765915604020733535191674218518261262540415155652855362645571214192995989934779376454060193475480394515203185244860172622695289316058784324028130876947245196339004556893101877420034129675567550366159426897057627826405241351850637656007604781186 (-691410766450859485572617/178250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3378837762865847077506847121200942909353843451716260660222631930261026650973237429103338182244633168755177564850901302209274441293907647146101888434653863855810554385946913330378613325358726190131848783618487855477073138334746352929388749569843328 (-1387367712928386090607839/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376156491749750956241303830884871875695842471869007028670399127464182181823002165019727906404302839530741327312223001919370834422988126968965724429071939708209671468106523092252494498334717370459195918845913683422893510928290951056553298818560128 (-693133364985452806277641/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360095511063973665720374344720393658632800459428131481114434517747183196981051174597079546576456022350406614244015803963336330039122607824358407663099569048518847176542376498505890078213632208301311137045811060627257648591103696972730559854956675 (-689836017787471214535963/178250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 166 19 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3378611076422060578889105476701188020467539078394416067814336016351343622586582926751656689479830208788956215205864305140380360466444473742891467438526708026103725111136429926471631949913363223991095684550839474809270309857376665810193727261188225 (-693637310541899558444057/178250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 166 19 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379451689038436933034119294957962979853377105762274163505439017228623171083171950949399901968982506872076062168117596068550731289597398560372901550818708830947197455473877388114680596250339304900935474096886319144203200422911470584339679120535814 (-277523949503201309011349/71300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379266573497130167151402613123704142438518678962334952428832863807340502799771086285233490119352099387237244260029485227579121015093780540737226080584950608260660335354867681625557720231361695267928641046338942553481017277829613505742041062912265 (-5420092947022496838189/1392578125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379218256439423515169300183219336976145355759070594474663832772294632605969121622992968886942357534610104786670194453372249367833112235619110722655994972481123634047272317494373770034777078317776371046858627526938705740750047287841287295303758089 (-346880978721691773433307/89125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379323512089123424791842993664527205531342955959775321525777798143167038923532617270511673999260957742430611046683899033287968758978757476819235966882290909437255421777541747271086742574469859977740683609208189690469672062038751613545824403665164 (-1387567153371685920356163/356500000000000000000000:ℚ) true))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3372009090960224881190241551437587175917577102211111296294889362063267504367027021196467024879720322901245926730741340350633801814589434394869722458056870753691000495028989568956597616962185677665616476111498430173107893183689206297152936052093057 (-1384563819854475689300447/356500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 166 19 4 :=
  .split 0 false packedTree3_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3378076020357684578734085394788848273497828990691161374445892225392243143957493938899476276200162591086058344101802118221585560887725048601846001764987808214156558195548684377453507153503977406741741804839791779180015872090170402233024499104051329 (-1387054907830816951193079/356500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 166 19 4 :=
  .split 1 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3376194103518661363255032221020223717639432737210765117869542982926461617066690213245019339542556655883467607253100550728166420958987472658198340167125541726793672541886921642997108343935089103707552205051235902511002495765285478984059320921575553 (-5415164783902788101973/1392578125000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379249200193901402317126836786237123469807168046768268530461023373090617457826339712591354901848094480341203188723934644603733058239357520692547132486434882624162666858456227683463765023943726828314679181181745495338102841368057023480033359458432 (-138753664088604957026337/35650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379338853731705362146122659017097893198008899639934700718804833880541473590189970302573443126628238212522017447744382906971158039571420164448197676872211371907295457594170219742511541971543497510620774785441184085967413020644397645840645683458176 (-173446679901150098689329/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379182494002640619124342208317738092810729668520202811691248290765045627978221827034334018335899761801701350116843721828282305279780676315756761667698382063738189303709159698091752080466734017171317687384598926186138037541693500221227326512947328 (-1387509222778371064753971/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3371464944516798021371455522741282015350491466324498853470784196475996474124467985739942024530194260068590394281408413092023332263224202920953099392181225254507258861963885646898409495368466170142217197820577234401652302856529911459340765725507712 (-173042546956622408715333/44562500000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3377855012144938754991214244594163587814441553272571475037751523477903132631774170947110665971725290036641229379832656492718054726482968853554902524953923239853455611753925128255999857928667735964649923872929828867746248300303549856990500784410752 (-138696416104191851404433/35650000000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 166 19 4 :=
  .split 0 false packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3378593651024968467253324989309249868077175028415022850909743576206482730645230211838755878330650325220811315836406444700896714145482842845508778333723430352869753162705533987741516932306520455709879108671114383969235137380505973007426240187805955 (-1387267444862842981484277/356500000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 166 19 4 :=
  .split 1 false packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3379459971962615508355023343017730289459074532216798333693205525611501134467271685799718524180736961731643150126342227052478934982332481488641579975829003944424117733229492358156875117020266357841145019841979295881594758063710644597568081162481921 (-693811580785778113030209/178250000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 166 19 4 :=
  .split 2 false packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 166 19 4 :=
  .split 0 false packedTree11_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3364340457611511109253997643694672368351477025171647340709413007659128392100995121692290875934143717746838293441184569210132536075379211309579423515423215128033713534983722798267181882066856399085944560631640323615195526695087662453680155012182288 (-345353757947018310643247/89125000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 166 19 4 :=
  .split 2 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet0 : ClippedChartTree 166 19 4 :=
  .split 1 false packedTree2_packet1 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 166 19 4 :=
  .leaf (decodeClippedLeaf 16 3377223973138433081843219689191643442705263265846293906912479242648460868263918012028779713410342050483497876900681059548128606972434965783651631320400694705956322385302182365017682245026789743944745993355451902290367753707195367886850243775459601 (-1386705062088606461137467/356500000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 166 19 4 :=
  .split 1 true packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 166 19 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376493591135650410924889701053609501574398064717664215802399706328785784503784264935000221036040696057194608967627417626033307810632381902106423661840646946299769962671382374477105485736764628871149279122173249961242323426300418108754330802409602 (-693202580614758292035169/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379001051078658682351739251097844807463076984772543726565671964623245922979220070424219820186004263170169521243439398436038418011618715829496513195230280039198093793325882396213307858919490592074896923654805312748762627303768250600456554325381250 (-693717380121128660057259/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360235383085475872069603484176863137562332468213845902549924063740568892809924044418011077948419630632045581886739373467715533574500548306743107411061758070547865592240736836193629740571155788190601619157902883408980311205587986971083396476235906 (-172466184042953776676759/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373444224785314676017823302968174054392565300319525285661044071481875575828256069259357506484216291091637926829582828961632124227106100400460004347667045961641958600401028181109548116955817546713354900206942763805427108689327884365647861830529154 (-55406123521470314238603/14260000000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 166 19 4 :=
  .split 0 true packedTree24_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree25OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree26_packet0 from rfl]
  exact packedTree26OK_packet0

private theorem numeric310Signed323BoxG13S5Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (253/80:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG13S5Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S5Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[943740827967127861046122471574121430340381742102630357412744858447953490468267952420752076716399048595044238446087524920270797361276319662609462080626986257766703074271521993999655268414373313013155136588296445720222373336380210243639023331514363483424831755236345999434502859430057455852763724963201727868372122483028567861313036453192997621816381122710276141324229790353214201194776317311114460106977783101893569,
  949664185504327694853956962269980181637715682454825482982812294424775119581057115491871585932978340999431346842967521919861831648866351663100196110709388830764287719213822686909767391943101997977456243634883220923957712509884414359659868295276426384190714181952438234431832528086150525821362079262163719240707694724767661112030856099940696411722909477428688466789110679271743399721242982779282494459127606071737646,
  877901243221811223975550896451612717513749720741684393268213396206970431339408573902691834724654106411402338018013142670814407733780161294618891068269808614959857363447137300247093658965353340635880480935133235758464780013076414234111173416160195907502118021691536786270482359136981456756425515458756791520420379364682485003882847417237441480282309184685637119623851423690584416709937108548089863658437155343650673,
  952015455386990323412962455976631284702119837574496804738748148452874072026622041669687742369395965228060765957350249176887851034746016064189571829725290541021687160323163508082537508169209891922956761531751839009454259729788189495934058019427245149231989648508582167963412667033501998355848953971025463796768417813461582582632391019288627582744600462467379383259933236594211889408111066159776392410902624745538388,
  945555350278981666840194734540005873888927738686063906403887612312503113635127445874255939309509432295717551523676863069107942288607046433632696472912675628856533946941009133013060467784369515105020532130934240968124586628107457394344371020561428075368514251344153780229287725369537442945217839737771357916487946745912186676056159447134989071490250997963309053318448490971627602501550504683921969952412974267290251,
  423694337272285590883929375897516384226038118404426824976458883838342144145662242694184843927829791913311536715257070842982371732074749801485557052146963004476690676590328357348219608113081566811228632965301883898255555106030166753140898539638579989458943754987097789901583396200675729383333650474357937007782388241837871451772082212930749555037887059973154082368732477947386644895460659324809183231771449999070632,
  937849723204366925691354359037380162329294706615149234088426452717161708853914222540823016630133056134378603806800536922996593822876087579475415870135135713855574956183696560779933808132966777860729823483208342991081789398146675307705794724512351498151510165252398156933613199405343254052495108732722419433621835272234075547861988248900274658061460236679202173066172967245453377913202185732304201458988909912998673,
  420240893627014093338731955307532513178472607366392106504918820423634752960250872753806804807616278990900099003986714279401227335275304301793395723454650920359777458018857073416090310884477709893447908716689302818525938372831558790757525866504246936046863034631376278326637371673309766162884194419547833659203437897570821594564953254905867216481355371987645094613024798779635285090980844938590238779128819977327125,
  878730595395816242139511316096412088440878525849286263417649916153634114480600484636749477320137825172260421688119330500703098955084193243109953091475369118510226668599763705670006490333971267205263940255088186410587984181254967812532089068278968754133147663873808149449050822692415306660359619244040920478771086625991724618540410767339469580594753913931329398392376510599239757239332122071030070266290886749532649,
  955658835288791199842202077295624475788251714658010243583011386161050235570522733701387288374961295784503145888856761978818632648954620249111161195602955394340741338429053000189462665249181336459352197482148979928863540104242252962835345239084727031335708960416700342826437762174290947785525961377974589754653862506072490261654793206476731417537681307113446746171345956529359885393576182363590663647227150606376798,
  921258594707294946010126553690544818392860179360787787159409015374168258958917643162505974269718197376506268821684977112540721676180344086957831650856695622617814788676819858966286398921161767114470410084890511442533269086817330766658394203427272494812713958550152574411624727896868129077365031169733162251010914733615718313729809188770732336542058109858319609846398292364441317772350752877640110363337014799790680,
  947475072193713684518126928493516392607532094398483277790027649915658342219342543232814843560511166566154319511564203344196406249852596297287915043503994531891678825324394877067300663178321992410466575632114939636900798100478411093805862665329356202905458148636642008499125589512977027207980261831384121211925713163136447781603105059486757628916976554785564679808453062080450448854575362290337002210210547448011441,
  984272980108317881992447229792386164568028554978126566813240641544493180739576522031311078503540173406757419912007526926279405370224434621095494932133781036670886588268368212271653856403940645178955921935495626886657507996603593565252335404645610764790602280824067277278893018798872928755916200119556398625661905050660640262764380520456490551410944298222133508254358159590700904414675139476099706920613683954698479,
  3458412393432951543649030639101292696570210948315805]

private def model_packet2 : ClippedChartReplay 64 210 21 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(998189250921/1000000000000:ℚ),(11190298847/625000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(998189250921/1000000000000:ℚ),(11190298847/625000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9981895954161/10000000000000:ℚ),(1118915053/62500000000:ℚ),(235865029/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499168577673/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(498928571087/500000000000:ℚ),(1118915053/62500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9946502421951/10000000000000:ℚ),(114934973/3125000000:ℚ),(2129390043/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9946587094787/10000000000000:ℚ),(22965826391/625000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 210 21 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400314812227800026422548660278484178651050900476614093311089427625327706635384046276032090876443732068144081867732934370658025651132760308393849462475277120624468122394222333046420421719686742875121195606219955049530061800651370877956728134054017 (-770937635800146521238471/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874795205504909130905829362430410337776932940348228821744689017462649087193079264051855079438967863509341235865174625354565183123812416328024720283623151862301685750703028165153319855472685800183907236885552367389752684908019343890034052387074 (-1542129203830890029855163/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395705208640964006984499428318507849689748681874416143273329871885257834613892899184851003420156563024390649725911178464512528552327688665212289037216887510822706516931019077054057506685877259244856265965112204113354100086851397176266398819242241 (-1539785040368527453426147/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376453687236779279665851703380490835382463414077235953259959040460320669981741140942237581275981337588690219760634925686891928918477477365891541523857469590834312353907654571081991582823222305336802573973603848098254917173836256873059628322738433 (-1531055420150910433502233/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400366176776478520480929788441986169736429020998949939076652936738307982634227605093777820381752035060616605708805862283153427891983466326742487771523261704082403034463966018220514226093877680814304435155745982479516984562832380623903282074439808 (-770949282109452155191479/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391766287490191678104671956533725770443405954553851706147593830970889143395568381024488795632709355061983129716965191817309044744045387312081716606006657451561832956214492646633380285474250352154266615726336919466481450396419908247950337693487235 (-1537998930091763751479813/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369078029772210040202399864476574714055452311093930140528123822066938189281535688415102651982785580628790028019759865925617216414427704602616840692234903568301402967998295143517367514522416633097332499293988685678461389500030210652691711849881728 (-152771091743353759754931/39370000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400010323599986593625937931032928233552966883125635082838077274086878577820334741690351916032274042964751849903919645789280726646985332088344978215364767983171022456609787676609645531567155324514682523213098094049850821477404936454071056206999681 (-1541737203465623375456061/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400813480729040352379862078263573354115361160077165466423046262578665519539752435393737621962633678793002827204387294809404186306368191017691343514172512149121655592314812985865713050779035828668719467115011199490124304597191604221507034075861123 (-154210138785621735499613/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400783422570229511530718240005124082259904673961273781761027006870210520580276803522334373308305033427059598111820129762498689100798392868489759517973335188682044630387519759902621537580247676292615001316475168813527780137943273623981447477489795 (-77104388290518223785887/19685000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400868674176630898736701674770742368057392694797733593714561039237038088698689596232266269678107612380340158792788806355145292340598296063069580645733428293819216579621534958710860107774068377325041509759333073667376993030477832609216961784140044 (-1542126413075773716014613/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400857005151373461811280789680270824646025319638517035574086209809657127949843080974418126851264271829473240068338363423393492391114247517436445308979388237085814753524928353181647520740088244653394252258128677737645085185750142426204608146264332 (-192765137121903973572431/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400813610963697479680716046289760875509431558581494981431430167955448183864508585170169686237813372253403780775139601102616872099675642817223034692876695898859488583784056780044373480264936528946929303051856937620794223126481970173963185972400386 (-1542101429134067825063149/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393352910268177581065103858413194585541830102564800125388569002447701914966004345390588982721221564259153367594526565773738265510464490907054603665049787175189036136298473488696176850651429953425684081848524221854956141777107366710761383863578753 (-192339798550999673730843/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399323023221703125170664852483288467517094473302443994565010175376090528666298121023677893473069379917752524191571340108676498255497022789784254789725138916747381011681991722380331197077338021914362712486620427684731736153133662335195139413520513 (-1541425518062429981334987/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399176300857249020463566306604240391558311962118620767804243000710385574658825829768486929857768443900335528558224939328603147388949424330602883555928262731658171582999479256925111750285674057788033209960995553873750863748663574540242460726268033 (-1541359000246182706484011/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400854113941991082137946054371203441171787341788986221124789839939345628455914146078567054438265628012411498141082207716979851288779488180852264298962831934566660428342583153069826911035788020367045625762836856305087206832750780271364523665051776 (-771059906543929719666861/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400692857389826520588655488268069843673388737822436973844086433233211244756234829085523584936492604226713546194923761185577547105044493055136648155839748317185610664135363814476319082552870138794312146201266534129031447016550656862196939545854080 (-1542046672566931013804423/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400728541685815364443278956658315214973641645054537731977429613387741267946539905564334001309729316950707265703370887141753303883070701294710430343564064907648345278940938361188962264708820415894546078539744476101110369165675719832788139470102656 (-154206288279046763043741/39370000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400756750512497895402415008289229298474291250569887426149854121379385564699867713453089364452618794945313978319706587945693110750913983007599792417990535646814174875798303024855845493932391433038634795055820588178372626821177983962142202091466880 (-1542075656545115856278121/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393206031622134671816011900495488182390711560338420055278700253339346404818106425421612752394126616045603164872245378310982244419239173034767982053527105765735795228891522860548561695428170129846261594960666608703222505456032001675593319096688768 (-769325898026361768740469/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399999435982670225535645104385201414396697394520016188749089234781084254078515385329205272021923843381331012975367468020303845530209183268596184577680052795530938515256128723051512164961127482167443066638790513289051967674842509704512381044375681 (-1541732257645346197596887/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400042986451934970945438455047232322814336317888349763949604211493464767154928689162135182149883994590673749238471222283887457705802869367558979432275237435334873173076270516091991614718682419518129650854808923089941158230542730053287728791507203 (-192719001394137206617749/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400300590603267368195356461632056032581901723787653856926439892646274643813903834293608631903382732487616419905234729729696650530924868849273766571136325814099945826499856100151070806031890150010617096878104296264177932950856541582963051302834435 (-1541868810258832099988339/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3382624179233398906064044739614205374548402558956689034911510913113469436693714228439079073268566712093052490377888374648384377302883913896564238108581744814864120423762988641670411434508497581545499640460761004633919344171121228734494123694883090 (-306770681858345127589599/78740000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3398875068095857260840392745339889929423300433419817219632391885202359997752127778192794717821747728998620650454634186941415042062830866980017547912729406381900261721576189839786191515585416875591388229366792758533332543688197009667471774853976339 (-9632640045657352005263/2460625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3398276639847437855082461728448312357802806712249875144148646792001248000449898522720700264884042855152219806208709455527654465906273412170825919779599698251030640767291178004056511742115952845733652428892763768319768987213373527941435540040786050 (-1540951050608973634971683/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400621436703987389734836728588524420654788872561910915360760738355053302449459983585954572396734793594167593143663687473018875096657492617416528699972834078558337090516261091203756118075356891085582459088920383209517531267360880948847585318183042 (-771007176571301985070989/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381991186707040662132502574299674458849512454689943532871914237903593617299251253894032024028750307964988319436901708099242498679844259796267204912977586841866819822682917702152036022887900839748242303309697678901708717572446022758223008867373316 (-383391597408779867724683/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396407590192514818906374116915607663449650729323034091009629184645837391238644137564672397473517442136807576704631592947527799468169614375035537141992801111549647568723196231274727566573700865182217852551275572954637148467826700401930494963962116 (-1540103541713743788457989/393700000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤210) (j : Fin n) :
    Fin 210 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough210 : ∀ j : Fin 18,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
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
  by_cases h210 : j.val<210
  · let offset : Fin 18 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough210 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 210 21 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400314812227800026422548660278484178651050900476614093311089427625327706635384046276032090876443732068144081867732934370658025651132760308393849462475277120624468122394222333046420421719686742875121195606219955049530061800651370877956728134054017 (-770937635800146521238471/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874795205504909130905829362430410337776932940348228821744689017462649087193079264051855079438967863509341235865174625354565183123812416328024720283623151862301685750703028165153319855472685800183907236885552367389752684908019343890034052387074 (-1542129203830890029855163/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395705208640964006984499428318507849689748681874416143273329871885257834613892899184851003420156563024390649725911178464512528552327688665212289037216887510822706516931019077054057506685877259244856265965112204113354100086851397176266398819242241 (-1539785040368527453426147/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376453687236779279665851703380490835382463414077235953259959040460320669981741140942237581275981337588690219760634925686891928918477477365891541523857469590834312353907654571081991582823222305336802573973603848098254917173836256873059628322738433 (-1531055420150910433502233/393700000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 210 21 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400366176776478520480929788441986169736429020998949939076652936738307982634227605093777820381752035060616605708805862283153427891983466326742487771523261704082403034463966018220514226093877680814304435155745982479516984562832380623903282074439808 (-770949282109452155191479/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391766287490191678104671956533725770443405954553851706147593830970889143395568381024488795632709355061983129716965191817309044744045387312081716606006657451561832956214492646633380285474250352154266615726336919466481450396419908247950337693487235 (-1537998930091763751479813/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369078029772210040202399864476574714055452311093930140528123822066938189281535688415102651982785580628790028019759865925617216414427704602616840692234903568301402967998295143517367514522416633097332499293988685678461389500030210652691711849881728 (-152771091743353759754931/39370000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 210 21 4 :=
  .split 0 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3400010323599986593625937931032928233552966883125635082838077274086878577820334741690351916032274042964751849903919645789280726646985332088344978215364767983171022456609787676609645531567155324514682523213098094049850821477404936454071056206999681 (-1541737203465623375456061/393700000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 210 21 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400813480729040352379862078263573354115361160077165466423046262578665519539752435393737621962633678793002827204387294809404186306368191017691343514172512149121655592314812985865713050779035828668719467115011199490124304597191604221507034075861123 (-154210138785621735499613/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400783422570229511530718240005124082259904673961273781761027006870210520580276803522334373308305033427059598111820129762498689100798392868489759517973335188682044630387519759902621537580247676292615001316475168813527780137943273623981447477489795 (-77104388290518223785887/19685000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400868674176630898736701674770742368057392694797733593714561039237038088698689596232266269678107612380340158792788806355145292340598296063069580645733428293819216579621534958710860107774068377325041509759333073667376993030477832609216961784140044 (-1542126413075773716014613/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400857005151373461811280789680270824646025319638517035574086209809657127949843080974418126851264271829473240068338363423393492391114247517436445308979388237085814753524928353181647520740088244653394252258128677737645085185750142426204608146264332 (-192765137121903973572431/49212500000000000000000:ℚ) true)))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3400813610963697479680716046289760875509431558581494981431430167955448183864508585170169686237813372253403780775139601102616872099675642817223034692876695898859488583784056780044373480264936528946929303051856937620794223126481970173963185972400386 (-1542101429134067825063149/393700000000000000000000:ℚ) true)

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 210 21 4 :=
  .split 1 true packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3393352910268177581065103858413194585541830102564800125388569002447701914966004345390588982721221564259153367594526565773738265510464490907054603665049787175189036136298473488696176850651429953425684081848524221854956141777107366710761383863578753 (-192339798550999673730843/49212500000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 210 21 4 :=
  .split 2 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 210 21 4 :=
  .split 0 false packedTree3_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3399323023221703125170664852483288467517094473302443994565010175376090528666298121023677893473069379917752524191571340108676498255497022789784254789725138916747381011681991722380331197077338021914362712486620427684731736153133662335195139413520513 (-1541425518062429981334987/393700000000000000000000:ℚ) true)

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 210 21 4 :=
  .split 1 false packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3399176300857249020463566306604240391558311962118620767804243000710385574658825829768486929857768443900335528558224939328603147388949424330602883555928262731658171582999479256925111750285674057788033209960995553873750863748663574540242460726268033 (-1541359000246182706484011/393700000000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 210 21 4 :=
  .split 2 false packedTree11_packet2 packedTree12_packet2

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree12OK_packet2⟩

private def packedTree14_packet2 : ClippedChartTree 210 21 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400854113941991082137946054371203441171787341788986221124789839939345628455914146078567054438265628012411498141082207716979851288779488180852264298962831934566660428342583153069826911035788020367045625762836856305087206832750780271364523665051776 (-771059906543929719666861/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400692857389826520588655488268069843673388737822436973844086433233211244756234829085523584936492604226713546194923761185577547105044493055136648155839748317185610664135363814476319082552870138794312146201266534129031447016550656862196939545854080 (-1542046672566931013804423/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400728541685815364443278956658315214973641645054537731977429613387741267946539905564334001309729316950707265703370887141753303883070701294710430343564064907648345278940938361188962264708820415894546078539744476101110369165675719832788139470102656 (-154206288279046763043741/39370000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400756750512497895402415008289229298474291250569887426149854121379385564699867713453089364452618794945313978319706587945693110750913983007599792417990535646814174875798303024855845493932391433038634795055820588178372626821177983962142202091466880 (-1542075656545115856278121/393700000000000000000000:ℚ) true))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3393206031622134671816011900495488182390711560338420055278700253339346404818106425421612752394126616045603164872245378310982244419239173034767982053527105765735795228891522860548561695428170129846261594960666608703222505456032001675593319096688768 (-769325898026361768740469/196850000000000000000000:ℚ) true)

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet2 : ClippedChartTree 210 21 4 :=
  .split 2 true packedTree14_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3399999435982670225535645104385201414396697394520016188749089234781084254078515385329205272021923843381331012975367468020303845530209183268596184577680052795530938515256128723051512164961127482167443066638790513289051967674842509704512381044375681 (-1541732257645346197596887/393700000000000000000000:ℚ) true)

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18_packet2 : ClippedChartTree 210 21 4 :=
  .split 0 false packedTree16_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet2⟩

private def packedTree19_packet2 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3400042986451934970945438455047232322814336317888349763949604211493464767154928689162135182149883994590673749238471222283887457705802869367558979432275237435334873173076270516091991614718682419518129650854808923089941158230542730053287728791507203 (-192719001394137206617749/49212500000000000000000:ℚ) true)

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 210 21 4 :=
  .split 1 false packedTree18_packet2 packedTree19_packet2

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree19OK_packet2⟩

private def packedTree21_packet1 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3400300590603267368195356461632056032581901723787653856926439892646274643813903834293608631903382732487616419905234729729696650530924868849273766571136325814099945826499856100151070806031890150010617096878104296264177932950856541582963051302834435 (-1541868810258832099988339/393700000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 210 21 4 :=
  .split 2 false packedTree20_packet2 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet2,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 210 21 4 :=
  .split 0 false packedTree13_packet2 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3382624179233398906064044739614205374548402558956689034911510913113469436693714228439079073268566712093052490377888374648384377302883913896564238108581744814864120423762988641670411434508497581545499640460761004633919344171121228734494123694883090 (-306770681858345127589599/78740000000000000000000:ℚ) true)

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 210 21 4 :=
  .split 2 true packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 210 21 4 :=
  .split 1 false packedTree2_packet2 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree25OK_packet1⟩

private def packedTree27 : ClippedChartTree 210 21 4 :=
  .leaf (decodeClippedLeaf 16 3398875068095857260840392745339889929423300433419817219632391885202359997752127778192794717821747728998620650454634186941415042062830866980017547912729406381900261721576189839786191515585416875591388229366792758533332543688197009667471774853976339 (-9632640045657352005263/2460625000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 210 21 4 :=
  .split 1 true packedTree26_packet1 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 210 21 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3398276639847437855082461728448312357802806712249875144148646792001248000449898522720700264884042855152219806208709455527654465906273412170825919779599698251030640767291178004056511742115952845733652428892763768319768987213373527941435540040786050 (-1540951050608973634971683/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400621436703987389734836728588524420654788872561910915360760738355053302449459983585954572396734793594167593143663687473018875096657492617416528699972834078558337090516261091203756118075356891085582459088920383209517531267360880948847585318183042 (-771007176571301985070989/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381991186707040662132502574299674458849512454689943532871914237903593617299251253894032024028750307964988319436901708099242498679844259796267204912977586841866819822682917702152036022887900839748242303309697678901708717572446022758223008867373316 (-383391597408779867724683/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396407590192514818906374116915607663449650729323034091009629184645837391238644137564672397473517442136807576704631592947527799468169614375035537141992801111549647568723196231274727566573700865182217852551275572954637148467826700401930494963962116 (-1540103541713743788457989/393700000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 210 21 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree30 from rfl]
  exact packedTree30OK

private theorem numeric310Signed323BoxG13S6Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG13S6Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S6Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S5Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S6Grouped4Support16⟩

#print axioms solution
