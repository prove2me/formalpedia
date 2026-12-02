-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off20MaxS3_Box323Off20MaxS7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:32:58.097771+00:00
-- url     : https://prove2.me/submissions/4c66e87b-df4d-4759-bd65-bd2006ffd24c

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

private def supportWords_packet0 : Array ℕ := #[417949326903898535638805864737971728539615890422193644389340063530334795703474041277565441355585848177959749166207075780975947191468871926120464017168231546337928463774092618494313709545131635708418011797810945436926439228197498047851029761493969893121918440105314978803928454931354977970568928718696289428013943820837167034067942221310564212664992658521319102450710299211621844505372006958988729651550732881307312,
  950213724359804034703471002728320418978236668609636867972545430673507265646824188531797664417917230001805449239529853451892991557534552035607620373753830300537981673880453325933715015179208915510007675567547171220140530390368943822879884939865101854296683773494109280202661427405761820763507963356798949541520090557843911651798806325940237606940999188588941400063502163408566442390662805307043393450548198620825224,
  413527338071183608526468374925167385137599583993087549648169000282648091520525158701045350048957865109401367293385607163634789211795084009692617864862582279823424452843456941432025419945212732969825191401271200992401015581901338269802201376455169984567775646412249991042295030344581318932835090418572919326259449393834428335726304154408930850525948245192165057134940591309026504394461363526500217765186034072026124,
  875161378710262768864651037951900199404598815622561562367752960810872424516277153433741612660570526060798435800638192335645480339189700326583650776024552158194950370441602894311203172964980207682900491282579430800138309532222821654175504971527845031293227404524852497366206203431346221026376847765870444432286670183500117454826209544430198152928967613984647080305054582347140448962831616981789492084247363362202421,
  956154775980228281817436798092769639592245589852919899037004355803184436687185179336869602118079578750015424861719273699316791114620294195351439742582655680093876668539950533158205177152941823855532090708710804776434081583121526305516505546894616901924808954552874138665577662198007615483887375798262841746735408804616136258135256997505184269047902125614744886110223358978506469000608273358066310458342387765144296,
  429688434144373624053386788675389488763324723276880505263325829759347433898052132544874922945100071373082998637165676984322323638601735018509797080878205434386590937716027886252305328499376228838675879619006707793267717666256152224215371957386962774116056798153721732332110743703060353209269668923782429157691300900434738671469467066363389876937244346912315944313465957456766828789514954403824505749496818223352231,
  955028762146369498027726867941745052330649289974531797653771558938138377456742072905655459590949227063533183437476453067025594134036958901622026390124884252704779846847724006140895527363835194542889670756514333240213724533494364414904712001446190879713586380082792036142862978733661303546581824631981614767795234463956242405628302621011146880881295933544319543692586745383851598673887262906310410030447183832293852,
  424423933213678465489606304109053696598618730141007988005803701122359373997101639583283788869439924700456416220395693047468934868944255427700883640090666839617279942559582512046204297659265639332139524184798822273424317197075387024387331595058429130949587883414551073892564130192091421936321249286387937667362315156030649046885636102778771604917038300871966112438526232105801649975895457877067960343790434760091247,
  1656272879954703488282733701832260564913941927836141]

private def model_packet0 : ClippedChartReplay 128 130 17 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968371275461/10000000000000:ℚ),(36303432337/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(36267441663/1250000000000:ℚ),(7197941281/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106290671/125000000000:ℚ),(16606031/19531250000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990351690943/5000000000000:ℚ),(2996415739/156250000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998194099457/5000000000000:ℚ),(2071627221/312500000000:ℚ),(16606031/19531250000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990351690943/5000000000000:ℚ),(2996415739/156250000000:ℚ),(530922749/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(530922749/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996390470659/5000000000000:ℚ),(4142784199/625000000000:ℚ),(4139120831/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998194099457/5000000000000:ℚ),(2071627221/312500000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4988548948793/5000000000000:ℚ),(2396861213/125000000000:ℚ),(4139120831/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996390470659/5000000000000:ℚ),(4142784199/625000000000:ℚ),(4139120831/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9943707062611/10000000000000:ℚ),(24317769381/625000000000:ℚ),(2329057983/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968443256809/10000000000000:ℚ),(36267441663/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(36267441663/1250000000000:ℚ),(-13461345143/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1667529611/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1667529611/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩],![⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1667529611/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1667529611/10000000000000:ℚ),(1667529611/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(818203847/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(818203847/156250000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 130 17 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336050442643557162144337436699850157576377813176450683169831886022453913980841792126890716081475595817685169471842384888747453420069240318783012350949012789672244111849800832366714532505730669830341074959449779126842702152128765328313020806275328 (-298973516424159639348669/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3331927890626566569054651228140895325801220908853578405862953335384080841562727021173169149509737882292983016566804894680065761755513246666421285106732502952499320533749741845989921070698896497571290149797598500148549659375456350314928812177957120 (-746510149835738441983777/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320294106867182132341685605962051363080891236260300353088339137993851743927166046137546959838244476799973565025963631290657313969797929057025169724659235952507285373586672829293518535379384017208153885624474243732490231072590377055558179405324544 (-929879530186711065208179/243156250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336120274466582883952940964936405325296478557574957830121379818662892085751426179853208781837261847924662295275973647497933438234354793867087693920509032884589434882981269151562384632776130073263825774631890477873733749164989570783029850907885696 (-373724729345384080889697/97262500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334987727843317300960783985945620919893900276162617342701544295961115511153806681697228562636294324286440212385745190595615988713833760625270918626187148042889266930019558250902969451060048964299731932973241304291262241701094318580118332320161921 (-1494391408805421606682839/389050000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3335912289719526308497070978158470141192278650810021795221360704050018734894817508968292563268982332516542824117832292611876394010068750257789590941057737803519256595079721454033013532175290196293491449889058842223028586754632972683055704515223814 (-1494805682963930786203691/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335934012860295692878739498312600005698058068486838922529421846751826755400243826752629249344535022422351242617464700400765032177079052345826552532161936139291369818062681448452880496457250955806723231352786110652967097124290616699835432245862665 (-373703864932230647647067/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335906090549858420621430828709275278922395265757201840307125019233071037954230132719007803997229567183094462723077839405850669819840737925005328430575916155699258109053341633901882058370271831308937562235347246084442173356845199258805254080856193 (-1494802920503338329450993/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328678353608586988249887009799964458068138493145930859136116585466640982267030487277631622512601629865178230208152230294427714040393021973828825745454337609391708743416859910991955553536556316876967122063445565902916445452653734798636338134360193 (-745782095121455816118803/194525000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3335142759178881920102745490236764883548084407670499373908395394121572122383735024628684179602204346584009093953777736674086493397802248232780605155810928586810855989841146094116012670883430456598218360551817962027117652828548768873596576371515648 (-1494460866417426739807593/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334706994016920221024258057419076882785081129768642925008655942521129911637677064345358351365780301146538593026061921953570215894680756625245665298222455035918129893188117878554043229145615772802316324284433151757998371350035064609753516159738112 (-747132808101661985615453/194525000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336155724340188841826784575110604482577737455244082129666196266005062577406771372739633320299388941158555294463023600593765252550870153412377386886301656789466443645367527485342348138030205952180284467454921613753834747878652293174266377733288064 (-747457391935203265294597/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335097958456910740356244644785630143387120452859496988596249229069268733751582052509942972131802253829021305379275132563215145819714201726363850717540359264595896846185160207442844959669206580757766426314387789401205654474738255020543727068193025 (-373610197003661840337733/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334012140028538214608183249294546982138862517447703011757024635633135856866604711762422970892060300033012784531617477079920470174209204292989637773588237198224608855491942154693572130555024127148450001238163206738791913699203023078153644800942337 (-1493954235485940443570039/389050000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3319102694179001013837106819403157015902785415019263183472820114353699960240166621556792615417078720329302080825675716250600634330495468890321468147211218243991437118287447434864478713745949142160761809328848170792099960232974376627500730503700751 (-3718183498202088960163567/972625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3332951795499053230850214231370189045772324184309836476532764105751987600457357174335942879567062856098108971519337956287399028936475001042304164586848053474039932737478712768010436372643456191914035986373665700483301452260527896158098204649050242 (-1493479099501809947565699/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335212017969416891312608749304796945217228113504172209925629828320279906503613147987545508811588478363095614095962760303403298433912871823272361842583259403989800492058152091573905520967977042609674057807969451389952461692671459761668260016828546 (-74724595967445067259757/19452500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3316625422629460533886026334799950678381933118490101843158874039463367693033663229244937870763016756405442360181816506787737007030793843241906356786377368363675405086075145716889303848937715995314125555742598799232689264245914117511904852227633282 (-185770418929311435554637/48631250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3335466183925807951204197643725643572688079575269246471756848786763421145355175459092319938962326467445146059148265454458457040600396234423785425177168898183873415086471110977931173783232266551044476057941440540009714183990480330652413806939939075 (-149460577306741557073187/38905000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤130) (j : Fin n) :
    Fin 130 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough130 : ∀ j : Fin 2,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h130 : j.val<130
  · let offset : Fin 2 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough130 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 130 17 4 :=
  .split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336050442643557162144337436699850157576377813176450683169831886022453913980841792126890716081475595817685169471842384888747453420069240318783012350949012789672244111849800832366714532505730669830341074959449779126842702152128765328313020806275328 (-298973516424159639348669/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3331927890626566569054651228140895325801220908853578405862953335384080841562727021173169149509737882292983016566804894680065761755513246666421285106732502952499320533749741845989921070698896497571290149797598500148549659375456350314928812177957120 (-746510149835738441983777/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320294106867182132341685605962051363080891236260300353088339137993851743927166046137546959838244476799973565025963631290657313969797929057025169724659235952507285373586672829293518535379384017208153885624474243732490231072590377055558179405324544 (-929879530186711065208179/243156250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336120274466582883952940964936405325296478557574957830121379818662892085751426179853208781837261847924662295275973647497933438234354793867087693920509032884589434882981269151562384632776130073263825774631890477873733749164989570783029850907885696 (-373724729345384080889697/97262500000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 130 17 4 :=
  .leaf (decodeClippedLeaf 16 3334987727843317300960783985945620919893900276162617342701544295961115511153806681697228562636294324286440212385745190595615988713833760625270918626187148042889266930019558250902969451060048964299731932973241304291262241701094318580118332320161921 (-1494391408805421606682839/389050000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 130 17 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3335912289719526308497070978158470141192278650810021795221360704050018734894817508968292563268982332516542824117832292611876394010068750257789590941057737803519256595079721454033013532175290196293491449889058842223028586754632972683055704515223814 (-1494805682963930786203691/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335934012860295692878739498312600005698058068486838922529421846751826755400243826752629249344535022422351242617464700400765032177079052345826552532161936139291369818062681448452880496457250955806723231352786110652967097124290616699835432245862665 (-373703864932230647647067/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335906090549858420621430828709275278922395265757201840307125019233071037954230132719007803997229567183094462723077839405850669819840737925005328430575916155699258109053341633901882058370271831308937562235347246084442173356845199258805254080856193 (-1494802920503338329450993/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328678353608586988249887009799964458068138493145930859136116585466640982267030487277631622512601629865178230208152230294427714040393021973828825745454337609391708743416859910991955553536556316876967122063445565902916445452653734798636338134360193 (-745782095121455816118803/194525000000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 130 17 4 :=
  .split 0 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 130 17 4 :=
  .leaf (decodeClippedLeaf 16 3335142759178881920102745490236764883548084407670499373908395394121572122383735024628684179602204346584009093953777736674086493397802248232780605155810928586810855989841146094116012670883430456598218360551817962027117652828548768873596576371515648 (-1494460866417426739807593/389050000000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 130 17 4 :=
  .split 1 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 130 17 4 :=
  .leaf (decodeClippedLeaf 16 3334706994016920221024258057419076882785081129768642925008655942521129911637677064345358351365780301146538593026061921953570215894680756625245665298222455035918129893188117878554043229145615772802316324284433151757998371350035064609753516159738112 (-747132808101661985615453/194525000000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 130 17 4 :=
  .split 2 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 130 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336155724340188841826784575110604482577737455244082129666196266005062577406771372739633320299388941158555294463023600593765252550870153412377386886301656789466443645367527485342348138030205952180284467454921613753834747878652293174266377733288064 (-747457391935203265294597/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335097958456910740356244644785630143387120452859496988596249229069268733751582052509942972131802253829021305379275132563215145819714201726363850717540359264595896846185160207442844959669206580757766426314387789401205654474738255020543727068193025 (-373610197003661840337733/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334012140028538214608183249294546982138862517447703011757024635633135856866604711762422970892060300033012784531617477079920470174209204292989637773588237198224608855491942154693572130555024127148450001238163206738791913699203023078153644800942337 (-1493954235485940443570039/389050000000000000000000:ℚ) true))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 130 17 4 :=
  .split 0 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 130 17 4 :=
  .leaf (decodeClippedLeaf 16 3319102694179001013837106819403157015902785415019263183472820114353699960240166621556792615417078720329302080825675716250600634330495468890321468147211218243991437118287447434864478713745949142160761809328848170792099960232974376627500730503700751 (-3718183498202088960163567/972625000000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 130 17 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 130 17 4 :=
  .split 1 false packedTree0_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 130 17 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3332951795499053230850214231370189045772324184309836476532764105751987600457357174335942879567062856098108971519337956287399028936475001042304164586848053474039932737478712768010436372643456191914035986373665700483301452260527896158098204649050242 (-1493479099501809947565699/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335212017969416891312608749304796945217228113504172209925629828320279906503613147987545508811588478363095614095962760303403298433912871823272361842583259403989800492058152091573905520967977042609674057807969451389952461692671459761668260016828546 (-74724595967445067259757/19452500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3316625422629460533886026334799950678381933118490101843158874039463367693033663229244937870763016756405442360181816506787737007030793843241906356786377368363675405086075145716889303848937715995314125555742598799232689264245914117511904852227633282 (-185770418929311435554637/48631250000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 130 17 4 :=
  .split 0 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 130 17 4 :=
  .leaf (decodeClippedLeaf 16 3335466183925807951204197643725643572688079575269246471756848786763421145355175459092319938962326467445146059148265454458457040600396234423785425177168898183873415086471110977931173783232266551044476057941440540009714183990480330652413806939939075 (-149460577306741557073187/38905000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 130 17 4 :=
  .split 1 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  exact packedTree16OK_packet0

private theorem numeric310Signed323BoxG13S3Grouped4Support16 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (251/80:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG13S3Grouped4Support16 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed323BoxG13S3Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[941397909740864626851795997215106348474584906131939367924259770593321617425794809594893461406457856318099830146109140871901064695424040406911221287775118175648229086603885826360319910804803660692237591049031975380905589150854872150956017289570795190238148991952266051973525271004119658343136037720893599981949699604470559605910858451117841685091802700749565106488053625470699710563908783893894489602236065047028368,
  938625169942790508475947824477515195354495856287193914566032353502207332396151447817385756847534443218167139650915489731678992075392747382889415687097942850149188685240002256961106171623038478118843534545369754289062153699804462634451422626375800251275316890099394554901669285222931234701361762541975755329603849243990999575500934190622208621144991300882136095312870820216626630557966629797684440366847086812025190,
  947010276403743740449842539353457822983592535417220251286008594177046488547293548622298424617128196758066710923302457786021176073739723064613947654173906772900509502148857749953288222484297801414741092232030344136603235360316138384013547128597971447826249079907503808543728101985069351004389400165147860024702925980628290103381445931531071915311597909729643440884972478612956635617960536512865642948202871475077354,
  873008237032260127732859733346241967678629882509852723918915380633382970862110992313013521728686220895234558306816366107870235745125262576586016620045343555466730592514445962105959265685242278544749005080862862594906802842492679722584030665934297396918924049997882519488140428793211683753303273931556593474218719015455999551618509822227442507499505063405122469542384761938998022791346162605566036855384805525670818,
  415781790349712094742471411487079203575708638629757974001003858433089289919686290778553791989586894126953958372811385259744644389418338543741187908737326398679275880565259448713790683744233282997731511949189966482188761991648281716101534906377477574671410559451295626060398737257871202226005343059502180721101459173153372834676015257070701366759794520267052454352879972950860762698679728963779559171569655041267920,
  953032710175715583658902008328069110307081381694121273290284013332931222719731824790745619373777186468439918404678007664630159627789079952907740463741189947900167624635087555989041915351503223094162612370187862240228425267182567649687884363408593522511642258273530238917511928614998605378808865564677931516227293900283869069965321101814775628478523419980308845824014495271992726040139624719190271400757730940977456,
  416066842325436973370873067623112353413511007379897462366631480933149363771940019627599097768273639199952216641861145106595418532937845152422268286225589170099436096447000287066059179365063567990754831454383068066910172783750064859888263623358222409162826144384702509451846973715920463966242259125486042531656379683260601735923539708773353872493793414856020483785587546954059853284020251967290018896600070694024014,
  871414029932298182936903292688372387123323752321275135954371348680664017037701600857835099184962029787330730262703911130696438551150053935596593713421778638663394298323873656604636456486633365927787633873486417520950178840367403418853895957976648903037476100280286002684866916436993605685688269906477969979667041085490013476774022099760947878619669759280506461360804329569646575595203680481903216984576564726573456,
  418561110089548211566623310601257911208494687073906073890089297222215506931032077086964898542679890572604774926537055883023739613677789546278679049395956937695296167178461472523943818168091893122381412842097626668425070816550316530213200428007402881145119562100363100790187963657720579553452971538097644684247764458644648139138022752574778632977352017092321371513019597096727481478441118953148072524253234705400214,
  875885260957665149799261184773043516686869728296448633483988574905044084280825195018993159211228309297614532523298225379398860492314581604038439232145319118078036647016695183068049420559587137321642497918274027302204937100144078839892195707250801006082415493971736153441664174425410414786997935321469674723643316511126501703018818498391271266599509037990526681582769067388941110844083907303363892943379562252772775,
  944954392383368878148075597972758506968947674559542826713117792534295312161798867350585046960887801961446495829421376691391864861235277353165897331435543015033524682414937656228770494148682012605956925474759938759446927356226448617497499976556646269992069963583921725504404686036548558212200342118251567019385029988526582755345741188003580361037085384319687572061650055704440287451681808083002632871958762326895024,
  950422225126225773785091569746399949487174240566066779376430750400061865576739196861369997498979219426978299110587105081230110882650064387369678192635593704050008414820172917675682784735135923355563585169079551987983715858651855128809383967242498466348464243650001867595411718251765731456440103709371625190175685090951808923865612846291128531361726578373408201916869699682536140284068893882842093740594992505567312,
  953034969132459084456832986608126040147197004627776633748890406557154230310318458292058696117208901995030464346276015471951769349159556382952849221594639521019594271123928009506093451853516910446474397719749600644515962631159931963620925662720611631645812212162496373254267638389855738831917753442538570561641858852648087248760496870833133214709821897486393558647160693696545962928207187026719180250447893632597320,
  426978913592499159535678297355286410733138574500543803062471435551445499327142951164173772213677183153776045898338733692190684534764539868961230964842133378899590243693623717302252411563649436753287472120641409779663748483387126388464429879251510249814100639512476134675172439715177374970805666727357799285532525407466323095383439571114526176489711004841885137680596888522417550229052579376099965248542467263573314,
  950406056717982758907383756097746569952114117089906748978325441939483085176785010948071444187846713846036555275583811658537226968401898283631099196203950650676029937290033717917343026242015061057305164059049683742951026468233809063004982509138047700513380368788500532227385441137598056893857231739558276342148230312045847580420725471499167399946900071298866749742290268209443509586282447644409492300534201827035767,
  955065489490334583880811648807453041669244412816823324975624393887400265335194691379753209374674892352397459637686048241731180595616312824465748955750234870042868465265899099502838533949506896814182733557855975471253695337433541971946672452564826788717686664729786066178027828723251603297748586525552949063850449609235573165116894431572860210461515525850633881027078669073936605850690973644378549934108859043787557,
  951189742283024351466887317249661233815132331184470933813452357590988744438323374697742240311659624638979843576999054013293559188130373236628469248246423914922623461044259800660417258437164706025443058444747942615587117069933276186828991274168973662388500710784759936184286594749206508268166729184600958364735327901292789870018400394021793145715674380422526980254570873090498430153427267253510271239410280052286871,
  949926192295541882741721573821947937021444879618863660958883816057313880112615925523903817124668179022377801299798466814036361055552357204304882092091199502869568918376354708424938893356103030278678049042372273302900394799026253429130139630324258493497388904244874436905038135410341003524740040632783314583091858677109810905569896246207793565359773919840347140876101619190246218223304544061358074400103425377159093,
  422780225858907463331801849176266346592064109662651731306931681676018741042748693501032388440787487756389559328421234964182419479572012430555277818839917701730360543536589916648755428535124739667834064397572498722241503835306975348679406395355047631490257163568441152932116212964091705945059691785485403180300554776658144294396789513151147733104551778107859760783000855843645025486525680403578507995740307807674149,
  954666370556766285258215483848191307227247944207669286714766386196528837355369872925532635752133469113621098571436102142266559943247594228451226453135723171604079549362840355822449846601191469559941866985935343281508480061373849162439210410739097003957960229541934238471470805667429343753703655785659513215354277598626798495414847004792514628466254272831056302130257079015184541001659487108031551210245583949939878,
  951643954577592278685054597054512428565186206848485331464597494070165645691015179320353219899078832917101671102443615404841081446157831821928974411430696457010393682881399619229515786560764601733998205674414830725217172523042820252016479746019917645394692775944072317132784925580320745918537970977656297554705532235296279620680600271850209510470710088389155589550500642570145714169446183116672778645751421010045082,
  445885397411799507863955575978645157700244275851407538486392394288419617695900626060319275216153282516835103224919852528436018909563650030449944257255958297372124797947834887420472273644069109171049850263073617224718532386003160236257197797578227583587165303757389228642035980420818475393103607398749623510845747180820382959147288878854170543834840514616499349564033320236487761036516764307611180448990267896351332,
  971942270104528623202877176208708751973408376916450968987594077096007266281812912916192262836733898713000151502199524320330026830196889528519187927061022725525710357390660765974164767758084042547742529628146895168193254638052439783159898634546180876094308137492447593652867218039758664546927755406785330519163717877772303790445845242777472348540115854256424656500832169725470203094682309035795015209156521827081880,
  75349991820004885168074400220232439056975222628841945571042542958111849471886788153458051947978003208466074199137664466913229102214118886147755401486712736081196519739458424809056904920703749604596575786186912838433456435237801519489433041744128790171952092285124834627650580593728210648024061927442289300156524702955789419035055158667577508725811543234796945709]

private def model_packet1 : ClippedChartReplay 128 382 46 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3462248207/312500000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9982272968097/10000000000000:ℚ),(10937108839/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(399879/2500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9986967552911/10000000000000:ℚ),(536863527/39062500000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997694503763/10000000000000:ℚ),(601377837/156250000000:ℚ),(2026863/1562500000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2498458979159/2500000000000:ℚ),(622246731/78125000000:ℚ),(405265977/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9986967552911/10000000000000:ℚ),(536863527/39062500000:ℚ),(24972267/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4993306319733/5000000000000:ℚ),(858972269/62500000000:ℚ),(405045463/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9997971/62500000000:ℚ),(12497327/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9993977178371/10000000000000:ℚ),(622246731/78125000000:ℚ),(132002121/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9986753824343/10000000000000:ℚ),(858972269/62500000000:ℚ),(131930293/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4999822292871/5000000000000:ℚ),(405408547/312500000000:ℚ),(399879/2500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(199871072173/200000000000:ℚ),(311114387/39062500000:ℚ),(17078991/9765625000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(624301725419/625000000000:ℚ),(944114149/78125000000:ℚ),(65937919/78125000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4992081643153/5000000000000:ℚ),(1203254619/78125000000:ℚ),(32951621/39062500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(2496582691237/2500000000000:ℚ),(33552637/2441406250:ℚ),(27311517/15625000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999289198017/10000000000000:ℚ),(405408547/312500000000:ℚ),(2026863/1562500000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2493807772719/2500000000000:ℚ),(6642200623/312500000000:ℚ),(45456303/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996764354853/10000000000000:ℚ),(3691415461/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9996100796591/10000000000000:ℚ),(1202649051/312500000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4996121222257/5000000000000:ℚ),(248876641/31250000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(499637987359/500000000000:ℚ),(248876641/31250000000:ℚ),(235920369/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9988827007699/10000000000000:ℚ),(1888282753/156250000000:ℚ),(131930293/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(4996957793731/5000000000000:ℚ),(525871579/78125000000:ℚ),(235920369/78125000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4992081227029/5000000000000:ℚ),(75205581/4882812500:ℚ),(65937919/78125000000:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(2497804765207/2500000000000:ℚ),(359255813/39062500000:ℚ),(58966529/19531250000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9991467260621/10000000000000:ℚ),(622127427/78125000000:ℚ),(730492071/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2497097781521/2500000000000:ℚ),(1244056181/156250000000:ℚ),(2486759667/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4989520845969/5000000000000:ℚ),(10936022703/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9947404994469/10000000000000:ℚ),(4511953343/125000000000:ℚ),(4133543159/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9982272968097/10000000000000:ℚ),(10937108839/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(2493807772719/2500000000000:ℚ),(6642200623/312500000000:ℚ),(49897663/312500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4987438342491/5000000000000:ℚ),(6642128261/312500000000:ℚ),(404665367/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(79671767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(19250824367/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(79671767/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(3366753699/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(2956434229/10000000000000:ℚ)⟩],![⟨(19250824367/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(19250824367/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(108009349/125000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(108009349/125000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(188127199/39062500000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(188127199/39062500000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(3366753699/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(3366753699/1250000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3366753699/1250000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(188127199/39062500000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 382 46 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421690955777593232164065720324108854081947327113694176590029136700211358199840370559818743676210115555424269553307719407599923598634061971114244747472888009713292135366980431405805602157307881575774577895732412504825384298893230178952168924328065 (-519225610781497238323363/131750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3418863300907149551752445386014711886656344594236367172300453980802098832390235947185042491486304903575094359774142220593100946440094306363006129576542022719637279883439417532607946622250358602388744701036140595171369682604058914248897077001875714 (-259398262454758277867889/65875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422050742040723391429782298889966818133971025437143778524608301475035241639438085677082164725792470409249588411732891180818837916108799376623769164560467992804377489471824806857559005331653831888970758984384373606038771164189893363226134583185668 (-519280199350242294067913/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422035426445072603302882725972759096975424674150187614300158879606508844256531652668460046561918263160095406996202459459195376657149158652201019934254032595652091187812829346179478130444500750370069124977239771460614153650519321437690033225863430 (-103855576218313930523709/26350000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414155213872772163052982867554384833909010289655426461241646094024631939570877586886819385203095622787482113873987726025497002619141002082995470713292439363458993671765053492693315549168484437738364407769978312134025408339464202013977268788293761 (-1036164187879851000502573/263500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3419612671122907417435491291562183907127766311161212076772812573911362756867615726222814188907263877052898968605517888392000412993172996509747500885744500352393606487098989570608561400231031118981550863963710015639176439292561998852928567765635329 (-259455119516448523737969/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404910506753280336867983412012038990924319120553490169462800775978164372609248443964384287668772140787445789958187229624744325070468269489545299699177831389675254215950867820511416925607076713815505502401416935650500743320017853797448872234848513 (-206671703824771521582607/52700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421837313485008850720451171083745480902378586610513833245653401864539688691176876367989134324569343718538997678868148504160089305136209439490564778037186132378669668715170305503869426478615043404179034894353114598479111542220469256444622183125120 (-129811955863104759657357/32937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419183782350830452366291578793439350393490091678188989113753419091428056434180961852580779769791761337542065084040544549858865004062430018180318649379708006976075462342841357867009388074462386549578734652055842185849760156640056486393365353726080 (-1037690304575977817441407/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397750856490632727081430690409998069973136867606981323118345046816107203211280253511505927763073160382830446401847308599541525675227842395822085760240777294287456786448382133995947259071675397937009513125234189418487180470755994419962901249970304 (-257796409990582672090653/65875000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421902561048111206232904147575217425619557684622395408408560094892889570634004543411270399890186758608770789137790629164428084868932174417655111783177480095130791507659776539712440477895633303408413000025021114196024270411255033835670368499556481 (-1038515441937229211236563/263500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421715882690922505644941224749590608337131721643726214513264138917117611996356469215228968037703746100024126030931820739293481511009602546146799229804655138511307177435435441446259825073809101968690699646026233204551778681161101827359123168292995 (-51922939191485463073/13175000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422007478087703753945651851853311924624465978357063358151720740608961807187613672228112401363092405739242697323053144635823577584838906173765234113783289729286543156071092711639354654442952094552308794947826878706935902195144874532337054437675137 (-519273643122583087622883/131750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422094891589410054540008101790436697628832418439998226852424518369259553982971884095546059044068660903673526240092947616957717392648691301885740361893545463247797170226931282461277661570659401816496847760950634137953927687723678218277375943241859 (-207714762258448106041609/52700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421824394207045065530170553308223879481889084561782178170447475956581218628827932265392490539967021525993455304798903533691079716145422714503129361317913317167381290048187332652416934896495430324973684749976240671465576388019618814776290662543491 (-20769834413926995885441/5270000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421973695217706059429905912520037249362304495422502448455649838883864642577096660410884007097920179132526567105084732497133315776814965565244544730033102511560778222135030295772371048151640162172371121344339619321023763180088899372021632837656705 (-1038537040500640541374737/263500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422077518286180760909408035714084208990986099978266909312021819216219352452157498303630753133259613230056873832111161235079451343436288949678545370382876882639347049917314356388607808356055955729197120498272680639773806112997760656921404694093955 (-519284268337162590769927/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422098147455832047857071011994037777411746023816957035002471912301993353274444768080601290257817295445877610603838160993703836618442080955358043434142578750638688021917934248522158151257270345980498548370428044596094982246588197167797840862269571 (-51928740777539674021781/13175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422088145434182523037346589931623583644870839526756230754610487469781780504107870055438546031481317674577138157183972335363770364216327425648274121292946737206592750905791547062506178821427535083428981396856310673058797665930041602914754080882819 (-64910735047939998366667/16468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3418241690889803902252488109843892189007408815231794248020958904240547324052963710448180133072886075919675578778905205636375370331577673750808620233101284675161490192581705378436763799219454675305494971847683820785328863416152792804392477830303873 (-64837776053480073114771/16468750000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3421870757744898763746970802211129166045791169995820377239605299794042989207268580392634217968950205306622391930950434897282579292669598235116196145017878143126472316339315269853194530558862696128711414716601579380747383450891908413897102455091331 (-1038505796388358346809743/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422067959062364909793528062126382725526866586211935271789175505755066763940564533230773620808461152083796257752306596652244124267366558342610946130831600428451213579148973578469346958810921431752364322262300508538018360726167322846869328758624387 (-519282817297408455038349/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421906624369406871408588728595736456049360970927821696381524087051879327358551719000903920244654656760562765659625990403243140807736338039999969558886341786924562349002300200014036611638127479582463039032947376555039232092539869169443093171990659 (-207703335256961357518417/52700000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421922929748449024565471661864579488133853893109509298851882040668327400820920771392645148785483913948630262496238481896576613234619807655160534371736256492866374548023607452298711418420804377567479925404525431666780231491059974754690453846741121 (-207704326983398174226633/52700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422107706679648158814496158811233192069192490670402497693845580550945319777157397291134305312487930871460007943735577472518232621328155564342490998023437330602372115000885188814603771225503768022783534087907313815692967659929950402043923464458526 (-207715538366926070560073/52700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421735261607867724425152774600162918131482501962399087820692125174215041826072057616168493028965928529514842366236032081364535598860487229324398412069925383631896414340954128978520940047224745968282056698998038503212105545739888838335559766704258 (-207692932358258854691403/52700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422103330795176118935835114970504251288092570183853697901670251063527722988112252293697504157488999150797073763636512914347366589136775322903062509555502189994806267260988094370778960641255640264731259363496178043859630653490102376700672983437599 (-103857638003903256317937/26350000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422075616860189861826658374945970464835421750910487290583474417832964800299616874263449622344900240960130161806750065498553213325317098073965207586125922890970782365069308403281790203403949463296587211814904847545752284530580288887200023937945729 (-32455249018568277264089/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422090307329487101438696039606349536208943304911613366443500967523577602873049373313376230161645220124153954411665917244800418101498909980589775357054827226563404343526932609381468509959618295348071343797529337729362440172134193650824894888022307 (-519286201450883040220341/131750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422103539170627274874953252064167075766265103480342570466565453315744874787260267217268884594189648173969626314906255860864842653749821381303325886324544937540845414545872589904844005695390201810195268329214011631793760946418248448179617597571202 (-1038576458213985886296219/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422093563195909699473047257454557329566059110701990472376820064026546093040324682504828547630461477895479394066058831682749915551408464050954126568470143123905835115861141439642100958462829279580183908647021764907363357424491607813132389003825438 (-64910837205654790785813/16468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3418380234517805089008200252651879594187714098895554282708971699339649150514137861375743784752358271060736416160213281687236945929409359857029919984556890107445817981485184003600811096468340102385101877429423587337195088993128859067317359740391553 (-1037446450130363678898519/263500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3421975466409039399203750844405244762988711777329650633514880666253645230604995576069289877845102125496902217554476325812900218116552932411981883674890672421096719458994018095639566875303913074853063272904358885865109184817608725726713731082621058 (-1038537570032766892141481/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422034228286229617642259636972103156531489339017661530785472065230349268775017586913027929588173584776612234866941383253708183020185722689625956649882057551272544040875668423246229201636245953759622805337458634928944415853767784745303089913532678 (-1038555417967979738045277/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421988776390974370563505862807642285425038330922960954997822337541705506716923123953090620442797732919552512791186678356581778475316426620599019377435228513674034139231934198080843041209151310016952494480712217952204205439432360117916872048488577 (-32454425187068518660371/8234375000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422075121968493660585655241974980808666713622260987101289518960801027673870321860542687930658374739273519564499263315274136951943218668986927349145074422258724670965604892027198762892306896833212775279238721844508808344986635610801375761700491550 (-519283910999526431870631/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422100856336695634530503059616873505374734966393256722974441700505529022887807184549781930797088699984192928729883781871082989476853830359687617803307852325950703229685397369541497321003975517115278477381498793158968130552266667685721356970496286 (-32455488093590204355507/8234375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422020866210432652622892690104249415521271724781992652787170317268316933701711393760298800370041176257574884247685752052024401569830723073422400226836705688224744856960739040156829085716953138290336950809148162528289140745915105745395263800299649 (-519275688108326395472211/131750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422084290488338555235922749600896946390160041869750205854427302963030008659736732449252935534747707544028203969154179822496255669216536250496874930323294370844233122631807608672106382312684251250815695607574474574381001249825169094827511892414726 (-1038570601406671828958467/263500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421860026409170336075087291693392373832969059254284356497465336621394757822805098151395536519882473705153810826845867042544855103809021489009518579559226990614741672866918416938975872015697331313213920496155406410579645539826687953962643941568643 (-20770050399998405650143/5270000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421951034387406651120534448047652112476693741638780637840368337777730476454304860223958020413288113166479941460697185383714179329377351911224349144602222213398351546640999168615867634660458555160595894425928236371894794261540001538412027317063942 (-1038530146197302738661339/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3415157890496184500572775619244913311130930805014311585549388107336618598571798237954172672583085894617740324253861562364796476042426505730174460307726140909670189032236879865528247448432452585894511733870975715844269895088501704302277511618936961 (-64779280390223598915819/16468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421397875705723234649662512176280553864360634847754049880073532342345277424781663083972546449811080539225009737558168183928143637221725917258888020138924411624690332978565769779183743306582717968563866551391275737361834502977719971508768455393409 (-41534491207896479621891/10540000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420657960526055689400253051871212355648716837585705900731067538302273138077266859505762354870769542491936129490768533556022686957010026235567095358529376802781293721148639253519483474718413373244678328275156670506643301051978683808293675761729665 (-519068864899938656394493/131750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421999716102152730959896900306816659037297342273922557843024306493662980990226475483879103149684950532815194980393032081454721545875794820314925850230173997376372434327378014345624981147002451830968870102263497173797005898471744557734398843207808 (-1038544920591792730699971/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421837443719665034559424488904229336326804780701561800089659089901176009630052109539654000709971253057414500648802216514980635805513125700479435533064550648200909524053228288895352930751436328487334811109114600001636176445550723158634311814914176 (-32452990061349936109797/8234375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422077440145385973702185534495712318781322014715026803041481616380920862515373633083053238132367436633615180032994014532345239359787557534857134758589786087170333120342216257467229404561382778801198023830812505794848950519531021905514383069974656 (-1038568523957308112105951/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422077935037082539788930188086231954386552656062827493227795369942566331941518910902949609548189076308874935505009469240213014866671049705823560052819690098966843204958044659288281694629688382885584927331410817723642253164501598746196674291253376 (-519284325566354044630419/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421967652329626322139596121716307203106143098772321254850643981067346967888779145844508814326249304297886759129132422272243128003974362550489848152227879648806785412304952106931224339507203996729684277496456248649886184999909305941864427059253376 (-207707041146628855491397/52700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421991042474003826485880383970264605190121285003989511799590963244258040021607409832655260006956978616000971410116078238375609029854886820904938582979553304702033397658765836439198852984870914332072421495309082246113524433782256804886150129639552 (-8308338300587377045259/2108000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421906728557132222578838022828914120015379965474905446257019460896204288189737459036537276779018018288644108990818033445007753089311176356335228530819670974319211182594397130397322321218930041589361184873436955862218429189333854162109126203412774 (-1038516721659733782313679/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422029305416198645612979734547181067949919557229243533571590384845420770644004455697379581720368772768039903965233552082017912952182988688254971136693385051990505539442233116318976433509741099557712329973865860556374228954007904994467817745916032 (-1038553912409270725055951/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421988073123827243709154918322703332002368160746338016037097434759893877663492250654655539727639721505570513856411800532152873000515068434699767128602848593781133140851140720854169841912871824191851301801204776794773782431101930071668725177725056 (-20770827822286659771553/5270000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3422096558593018433549851132391081267328575520169941205496514888396526632717727494010433987557888192039601998307055602481676271725017789290545963863111001034517539301263935733455900788879435560134561534500485276007823202038038121279072856679014528 (-1038574317474692510779009/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414260703944854532047233242050444536916279057260395509603483873581918372586575238847437538787368924756251707275781340926888302846991802815076099711690105099927237982166192177183815846516468523374083898171124031463590106672381328589289242759045248 (-8289569694625304116581/2108000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421606120922093760719647961421234766484883611289672259737282180969265822678191197965195935295470940221481030315553998969407636947247620918355445330182638923748305236663086350987693496616060356448147991432787932177484801603441408989563737456324738 (-1038425469347252307447933/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421775842726955212100254415072591335513727282628316411306160664261461419862715742300120456779170077589266334824991676299705301215774874600026511900626495740963718094572073443987302362646319709137961251171052090789336566927963377026503175612141832 (-1038477003141440637531071/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421999377492044728211472654391345373935066314179979866936085248968187518290396227421348180836702391382015450870360277921591762506400920632096174787893522879792095722111745553484722671065464764954913288905639000615135018512171559584626138181013768 (-207708965462654302732683/52700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3409090856910999868897404640123898046199576034473148778915912643218729364730507343400349638700217180663519278199836877565800944851989617476663105735059410673435089713887622024065153109292181020248263204638757745285588036000898135920380020789043499 (-206925443884136268590579/52700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422019407582275326236702251680630981154214321965745917002235240316776266443905947085158206423792156424417117632382695225176110379123602732835081516462553660721736625085215986008505644812567705622272633979538605418060158353173136112345794459656491 (-41542036212319236590161/10540000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3419648459606621902758169415709165099229174274738367053228810730546055663223523737613705713720085271360986040813092262398576882571579605008004885785004416855452739365172028951419715434272643699983215609549317083617661770935481308365218590199201922 (-51891567837688026025293/13175000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420701224479075552802718498043540434368453024858302036791270968602765753574208630308194288607582502494996132648277584182112199040805560496599468503355415763443089924017835245479293755052037226572246733579369473170829216045821884533768523908788354 (-1038150854385505138938011/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420575235471998001563583263293785460639390267921052905428542348027638846426191949328337539388163009034484671726561822944161190158128982856822268612267292537758726621888202016935607532335604368554210274678913243542501258310776837436167913152606338 (-1038112607365608565554809/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3404510608215826894762326878473683496318912668770846501975050852025775896157677509170472322063848301272096156238080916484810623480500080325715945844946821737891324270611500204289551053072682353916298673436234372369798494150205359400006715366858882 (-1033237147553604832864731/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3418125599716649487621127542251491822686983293496003455439634490484858546182709864706514959164948133526203282786309877873423734140954993685807419799899037090625349086582150439643884707930933783397322042552585076795860873846532155495113178043863170 (-4149476628529336175929/1054000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤382) (j : Fin n) :
    Fin 382 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough382 : ∀ j : Fin 62,((model_packet1.core.support (supportIndex_packet1 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h382 : j.val<382
  · let offset : Fin 62 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet1 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough382 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421690955777593232164065720324108854081947327113694176590029136700211358199840370559818743676210115555424269553307719407599923598634061971114244747472888009713292135366980431405805602157307881575774577895732412504825384298893230178952168924328065 (-519225610781497238323363/131750000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 382 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3418863300907149551752445386014711886656344594236367172300453980802098832390235947185042491486304903575094359774142220593100946440094306363006129576542022719637279883439417532607946622250358602388744701036140595171369682604058914248897077001875714 (-259398262454758277867889/65875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422050742040723391429782298889966818133971025437143778524608301475035241639438085677082164725792470409249588411732891180818837916108799376623769164560467992804377489471824806857559005331653831888970758984384373606038771164189893363226134583185668 (-519280199350242294067913/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422035426445072603302882725972759096975424674150187614300158879606508844256531652668460046561918263160095406996202459459195376657149158652201019934254032595652091187812829346179478130444500750370069124977239771460614153650519321437690033225863430 (-103855576218313930523709/26350000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414155213872772163052982867554384833909010289655426461241646094024631939570877586886819385203095622787482113873987726025497002619141002082995470713292439363458993671765053492693315549168484437738364407769978312134025408339464202013977268788293761 (-1036164187879851000502573/263500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3419612671122907417435491291562183907127766311161212076772812573911362756867615726222814188907263877052898968605517888392000412993172996509747500885744500352393606487098989570608561400231031118981550863963710015639176439292561998852928567765635329 (-259455119516448523737969/65875000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3404910506753280336867983412012038990924319120553490169462800775978164372609248443964384287668772140787445789958187229624744325070468269489545299699177831389675254215950867820511416925607076713815505502401416935650500743320017853797448872234848513 (-206671703824771521582607/52700000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 382 46 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421837313485008850720451171083745480902378586610513833245653401864539688691176876367989134324569343718538997678868148504160089305136209439490564778037186132378669668715170305503869426478615043404179034894353114598479111542220469256444622183125120 (-129811955863104759657357/32937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419183782350830452366291578793439350393490091678188989113753419091428056434180961852580779769791761337542065084040544549858865004062430018180318649379708006976075462342841357867009388074462386549578734652055842185849760156640056486393365353726080 (-1037690304575977817441407/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397750856490632727081430690409998069973136867606981323118345046816107203211280253511505927763073160382830446401847308599541525675227842395822085760240777294287456786448382133995947259071675397937009513125234189418487180470755994419962901249970304 (-257796409990582672090653/65875000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421902561048111206232904147575217425619557684622395408408560094892889570634004543411270399890186758608770789137790629164428084868932174417655111783177480095130791507659776539712440477895633303408413000025021114196024270411255033835670368499556481 (-1038515441937229211236563/263500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421715882690922505644941224749590608337131721643726214513264138917117611996356469215228968037703746100024126030931820739293481511009602546146799229804655138511307177435435441446259825073809101968690699646026233204551778681161101827359123168292995 (-51922939191485463073/13175000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422007478087703753945651851853311924624465978357063358151720740608961807187613672228112401363092405739242697323053144635823577584838906173765234113783289729286543156071092711639354654442952094552308794947826878706935902195144874532337054437675137 (-519273643122583087622883/131750000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422094891589410054540008101790436697628832418439998226852424518369259553982971884095546059044068660903673526240092947616957717392648691301885740361893545463247797170226931282461277661570659401816496847760950634137953927687723678218277375943241859 (-207714762258448106041609/52700000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421824394207045065530170553308223879481889084561782178170447475956581218628827932265392490539967021525993455304798903533691079716145422714503129361317913317167381290048187332652416934896495430324973684749976240671465576388019618814776290662543491 (-20769834413926995885441/5270000000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 382 46 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421973695217706059429905912520037249362304495422502448455649838883864642577096660410884007097920179132526567105084732497133315776814965565244544730033102511560778222135030295772371048151640162172371121344339619321023763180088899372021632837656705 (-1038537040500640541374737/263500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422077518286180760909408035714084208990986099978266909312021819216219352452157498303630753133259613230056873832111161235079451343436288949678545370382876882639347049917314356388607808356055955729197120498272680639773806112997760656921404694093955 (-519284268337162590769927/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422098147455832047857071011994037777411746023816957035002471912301993353274444768080601290257817295445877610603838160993703836618442080955358043434142578750638688021917934248522158151257270345980498548370428044596094982246588197167797840862269571 (-51928740777539674021781/13175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422088145434182523037346589931623583644870839526756230754610487469781780504107870055438546031481317674577138157183972335363770364216327425648274121292946737206592750905791547062506178821427535083428981396856310673058797665930041602914754080882819 (-64910735047939998366667/16468750000000000000000:ℚ) true))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3418241690889803902252488109843892189007408815231794248020958904240547324052963710448180133072886075919675578778905205636375370331577673750808620233101284675161490192581705378436763799219454675305494971847683820785328863416152792804392477830303873 (-64837776053480073114771/16468750000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK : packedTree17.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree12_packet1 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree11_packet1 packedTree18

private theorem packedTree19OK : packedTree19.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 382 46 4 :=
  .split 0 true packedTree10_packet1 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421870757744898763746970802211129166045791169995820377239605299794042989207268580392634217968950205306622391930950434897282579292669598235116196145017878143126472316339315269853194530558862696128711414716601579380747383450891908413897102455091331 (-1038505796388358346809743/263500000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 382 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3422067959062364909793528062126382725526866586211935271789175505755066763940564533230773620808461152083796257752306596652244124267366558342610946130831600428451213579148973578469346958810921431752364322262300508538018360726167322846869328758624387 (-519282817297408455038349/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421906624369406871408588728595736456049360970927821696381524087051879327358551719000903920244654656760562765659625990403243140807736338039999969558886341786924562349002300200014036611638127479582463039032947376555039232092539869169443093171990659 (-207703335256961357518417/52700000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421922929748449024565471661864579488133853893109509298851882040668327400820920771392645148785483913948630262496238481896576613234619807655160534371736256492866374548023607452298711418420804377567479925404525431666780231491059974754690453846741121 (-207704326983398174226633/52700000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422107706679648158814496158811233192069192490670402497693845580550945319777157397291134305312487930871460007943735577472518232621328155564342490998023437330602372115000885188814603771225503768022783534087907313815692967659929950402043923464458526 (-207715538366926070560073/52700000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421735261607867724425152774600162918131482501962399087820692125174215041826072057616168493028965928529514842366236032081364535598860487229324398412069925383631896414340954128978520940047224745968282056698998038503212105545739888838335559766704258 (-207692932358258854691403/52700000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 382 46 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422103330795176118935835114970504251288092570183853697901670251063527722988112252293697504157488999150797073763636512914347366589136775322903062509555502189994806267260988094370778960641255640264731259363496178043859630653490102376700672983437599 (-103857638003903256317937/26350000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422075616860189861826658374945970464835421750910487290583474417832964800299616874263449622344900240960130161806750065498553213325317098073965207586125922890970782365069308403281790203403949463296587211814904847545752284530580288887200023937945729 (-32455249018568277264089/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422090307329487101438696039606349536208943304911613366443500967523577602873049373313376230161645220124153954411665917244800418101498909980589775357054827226563404343526932609381468509959618295348071343797529337729362440172134193650824894888022307 (-519286201450883040220341/131750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422103539170627274874953252064167075766265103480342570466565453315744874787260267217268884594189648173969626314906255860864842653749821381303325886324544937540845414545872589904844005695390201810195268329214011631793760946418248448179617597571202 (-1038576458213985886296219/263500000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422093563195909699473047257454557329566059110701990472376820064026546093040324682504828547630461477895479394066058831682749915551408464050954126568470143123905835115861141439642100958462829279580183908647021764907363357424491607813132389003825438 (-64910837205654790785813/16468750000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3418380234517805089008200252651879594187714098895554282708971699339649150514137861375743784752358271060736416160213281687236945929409359857029919984556890107445817981485184003600811096468340102385101877429423587337195088993128859067317359740391553 (-1037446450130363678898519/263500000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree26 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree25 packedTree34

private theorem packedTree35OK : packedTree35.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421975466409039399203750844405244762988711777329650633514880666253645230604995576069289877845102125496902217554476325812900218116552932411981883674890672421096719458994018095639566875303913074853063272904358885865109184817608725726713731082621058 (-1038537570032766892141481/263500000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 382 46 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422034228286229617642259636972103156531489339017661530785472065230349268775017586913027929588173584776612234866941383253708183020185722689625956649882057551272544040875668423246229201636245953759622805337458634928944415853767784745303089913532678 (-1038555417967979738045277/263500000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 382 46 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421988776390974370563505862807642285425038330922960954997822337541705506716923123953090620442797732919552512791186678356581778475316426620599019377435228513674034139231934198080843041209151310016952494480712217952204205439432360117916872048488577 (-32454425187068518660371/8234375000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422075121968493660585655241974980808666713622260987101289518960801027673870321860542687930658374739273519564499263315274136951943218668986927349145074422258724670965604892027198762892306896833212775279238721844508808344986635610801375761700491550 (-519283910999526431870631/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422100856336695634530503059616873505374734966393256722974441700505529022887807184549781930797088699984192928729883781871082989476853830359687617803307852325950703229685397369541497321003975517115278477381498793158968130552266667685721356970496286 (-32455488093590204355507/8234375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422020866210432652622892690104249415521271724781992652787170317268316933701711393760298800370041176257574884247685752052024401569830723073422400226836705688224744856960739040156829085716953138290336950809148162528289140745915105745395263800299649 (-519275688108326395472211/131750000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422084290488338555235922749600896946390160041869750205854427302963030008659736732449252935534747707544028203969154179822496255669216536250496874930323294370844233122631807608672106382312684251250815695607574474574381001249825169094827511892414726 (-1038570601406671828958467/263500000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 382 46 4 :=
  .split 0 true packedTree24 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 382 46 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3421860026409170336075087291693392373832969059254284356497465336621394757822805098151395536519882473705153810826845867042544855103809021489009518579559226990614741672866918416938975872015697331313213920496155406410579645539826687953962643941568643 (-20770050399998405650143/5270000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421951034387406651120534448047652112476693741638780637840368337777730476454304860223958020413288113166479941460697185383714179329377351911224349144602222213398351546640999168615867634660458555160595894425928236371894794261540001538412027317063942 (-1038530146197302738661339/263500000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3415157890496184500572775619244913311130930805014311585549388107336618598571798237954172672583085894617740324253861562364796476042426505730174460307726140909670189032236879865528247448432452585894511733870975715844269895088501704302277511618936961 (-64779280390223598915819/16468750000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree9_packet1 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421397875705723234649662512176280553864360634847754049880073532342345277424781663083972546449811080539225009737558168183928143637221725917258888020138924411624690332978565769779183743306582717968563866551391275737361834502977719971508768455393409 (-41534491207896479621891/10540000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3420657960526055689400253051871212355648716837585705900731067538302273138077266859505762354870769542491936129490768533556022686957010026235567095358529376802781293721148639253519483474718413373244678328275156670506643301051978683808293675761729665 (-519068864899938656394493/131750000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 382 46 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421999716102152730959896900306816659037297342273922557843024306493662980990226475483879103149684950532815194980393032081454721545875794820314925850230173997376372434327378014345624981147002451830968870102263497173797005898471744557734398843207808 (-1038544920591792730699971/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421837443719665034559424488904229336326804780701561800089659089901176009630052109539654000709971253057414500648802216514980635805513125700479435533064550648200909524053228288895352930751436328487334811109114600001636176445550723158634311814914176 (-32452990061349936109797/8234375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422077440145385973702185534495712318781322014715026803041481616380920862515373633083053238132367436633615180032994014532345239359787557534857134758589786087170333120342216257467229404561382778801198023830812505794848950519531021905514383069974656 (-1038568523957308112105951/263500000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 382 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3422077935037082539788930188086231954386552656062827493227795369942566331941518910902949609548189076308874935505009469240213014866671049705823560052819690098966843204958044659288281694629688382885584927331410817723642253164501598746196674291253376 (-519284325566354044630419/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421967652329626322139596121716307203106143098772321254850643981067346967888779145844508814326249304297886759129132422272243128003974362550489848152227879648806785412304952106931224339507203996729684277496456248649886184999909305941864427059253376 (-207707041146628855491397/52700000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 382 46 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421991042474003826485880383970264605190121285003989511799590963244258040021607409832655260006956978616000971410116078238375609029854886820904938582979553304702033397658765836439198852984870914332072421495309082246113524433782256804886150129639552 (-8308338300587377045259/2108000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421906728557132222578838022828914120015379965474905446257019460896204288189737459036537276779018018288644108990818033445007753089311176356335228530819670974319211182594397130397322321218930041589361184873436955862218429189333854162109126203412774 (-1038516721659733782313679/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422029305416198645612979734547181067949919557229243533571590384845420770644004455697379581720368772768039903965233552082017912952182988688254971136693385051990505539442233116318976433509741099557712329973865860556374228954007904994467817745916032 (-1038553912409270725055951/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421988073123827243709154918322703332002368160746338016037097434759893877663492250654655539727639721505570513856411800532152873000515068434699767128602848593781133140851140720854169841912871824191851301801204776794773782431101930071668725177725056 (-20770827822286659771553/5270000000000000000000:ℚ) true)))

private theorem packedTree56OK : packedTree56.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 382 46 4 :=
  .split 0 true packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422096558593018433549851132391081267328575520169941205496514888396526632717727494010433987557888192039601998307055602481676271725017789290545963863111001034517539301263935733455900788879435560134561534500485276007823202038038121279072856679014528 (-1038574317474692510779009/263500000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3414260703944854532047233242050444536916279057260395509603483873581918372586575238847437538787368924756251707275781340926888302846991802815076099711690105099927237982166192177183815846516468523374083898171124031463590106672381328589289242759045248 (-8289569694625304116581/2108000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421606120922093760719647961421234766484883611289672259737282180969265822678191197965195935295470940221481030315553998969407636947247620918355445330182638923748305236663086350987693496616060356448147991432787932177484801603441408989563737456324738 (-1038425469347252307447933/263500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421775842726955212100254415072591335513727282628316411306160664261461419862715742300120456779170077589266334824991676299705301215774874600026511900626495740963718094572073443987302362646319709137961251171052090789336566927963377026503175612141832 (-1038477003141440637531071/263500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3421999377492044728211472654391345373935066314179979866936085248968187518290396227421348180836702391382015450870360277921591762506400920632096174787893522879792095722111745553484722671065464764954913288905639000615135018512171559584626138181013768 (-207708965462654302732683/52700000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 382 46 4 :=
  .split 2 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 382 46 4 :=
  .split 0 false packedTree53 packedTree68

private theorem packedTree69OK : packedTree69.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3409090856910999868897404640123898046199576034473148778915912643218729364730507343400349638700217180663519278199836877565800944851989617476663105735059410673435089713887622024065153109292181020248263204638757745285588036000898135920380020789043499 (-206925443884136268590579/52700000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 382 46 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 382 46 4 :=
  .split 1 false packedTree8_packet1 packedTree71

private theorem packedTree72OK : packedTree72.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3422019407582275326236702251680630981154214321965745917002235240316776266443905947085158206423792156424417117632382695225176110379123602732835081516462553660721736625085215986008505644812567705622272633979538605418060158353173136112345794459656491 (-41542036212319236590161/10540000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 382 46 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3419648459606621902758169415709165099229174274738367053228810730546055663223523737613705713720085271360986040813092262398576882571579605008004885785004416855452739365172028951419715434272643699983215609549317083617661770935481308365218590199201922 (-51891567837688026025293/13175000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420701224479075552802718498043540434368453024858302036791270968602765753574208630308194288607582502494996132648277584182112199040805560496599468503355415763443089924017835245479293755052037226572246733579369473170829216045821884533768523908788354 (-1038150854385505138938011/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420575235471998001563583263293785460639390267921052905428542348027638846426191949328337539388163009034484671726561822944161190158128982856822268612267292537758726621888202016935607532335604368554210274678913243542501258310776837436167913152606338 (-1038112607365608565554809/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3404510608215826894762326878473683496318912668770846501975050852025775896157677509170472322063848301272096156238080916484810623480500080325715945844946821737891324270611500204289551053072682353916298673436234372369798494150205359400006715366858882 (-1033237147553604832864731/263500000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 382 46 4 :=
  .leaf (decodeClippedLeaf 16 3418125599716649487621127542251491822686983293496003455439634490484858546182709864706514959164948133526203282786309877873423734140954993685807419799899037090625349086582150439643884707930933783397322042552585076795860873846532155495113178043863170 (-4149476628529336175929/1054000000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 382 46 4 :=
  .split 1 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 382 46 4 :=
  .split 0 true packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree78 from rfl]
  exact packedTree78OK

private theorem numeric310Signed323BoxG13S7Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (51/16:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG13S7Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S7Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S3Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S7Grouped4Support16⟩

#print axioms solution
