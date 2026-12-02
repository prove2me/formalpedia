-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off21MaxS0_Box323Off21MaxS1_Box323Off21MaxS4_Box323Off21MaxS6_Box323Off21MaxS7_Box323Off21MaxS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:59:37.241495+00:00
-- url     : https://prove2.me/submissions/56872fdb-6491-42d7-8580-ffe3706299c0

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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[943579067016812331190097949295020227987534699017566956572440237076344549264946293077139212645832352840096120375827904454634398468598368513184375304450725930230845649711513046391129381371686965458187288355527156443915302699941031808021346776047869521280306407504564286955888942135919871922648795903970039720138015218595790832603564632261281470129792227010341078098138426715880256757797122677991893343236254665668597,
  950641430291108869675092760903827253471672461117333657898618464997175641589331280101658597371881459444623554495567687445728665208156081321070646445116570130648995725324159486637903261922162222573617129964508138263004335561736469591557788679417203866211129609324538049863371744717453129819718812751534595062291587921737555231006796447544760217511600463562981228557784118266894806666092159392708896256150974936699960,
  948364461196370061714724939638100533371247646426787497264164830562142295481577722860635317223297182161427264749107997028500235672685244923440797973777473504835461073021978446972283311450200737799496647124839926797401024977595093390616924412849574855116008113682531780114551615993871956003121113289102061971780617538340462562644105871925067536798057042602588482421561743614254113939603660136965245872864520337298405,
  862938376807793312170849431930624182016586462187318207153215964638430666438359556919168937369534878586433130297492685292051300158350640566063444811864750092478629379105419779156135641885685244715540366114456325415469063804934577754356215865847491412427120794790629665883773893572074994641614678502797668137532903092402173844006630983551863007196815525072423398782094203807595433805919444527997665513419580558294124,
  964652853914397784810828195199322976787232331206863421643466848039466701714216856600701186941263554051494398096405956711828472103147103160332460059621477158338490842988650506219816664513216701756181622954177547077656887412848497452019066656264237470012856753884633182329989271974195675373344514571464333483661322301285975997517497253489276325604068788803028247665617385401584384079798705822608475636690322592986628,
  918964050196029678698440033598696168156175335694536809863121731731432993843308946419220962674019296856069577215874943434337722375773321171867441168392233263864989034932138164866798461985176249347955115630062662492015916553172545349870863654928316374258830288645336724543546201618722242020422194662435782679295079031844475334475657787850789308863939419208093772845796739099589100168980813562624716196721184529142344,
  20326344966975060070227534]

private def model_packet0 : ClippedChartReplay 64 97 6 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 97 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269834220209540365546613636963727921853517274634669361139343851007171524851157649962393060434774957026863404748242994605262441996074790067574667091005964310867464229230576310864395070035280811870384268354916238166534871676332818973882588734587136 (-235380482047540151/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268629914290326948423504518794598444456315628903883378095706845040261496499719951513667977570222092371857889224498578123517281650033354663177484094845132836856967640435778127317189831233656599779528677755544597907616438975767191647905808969007360 (-188235030381414961/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268692374831772413947001044444501559931650273193378681354719609673673995574711806280768240678185730378206442223498744683041438259128198058978687111018557262187556132592213506809713496808734785985061801180246852254476363134416940653167442414465152 (-470596575124157949/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267280995808100414937569570259476583133284043499499899377501352789427693597955184482882906422157489901221826372480983800295964938737938403571033843980691078752001792061844871752417905081128769959744653397875067323619801611985155989746792865820800 (-940786757430839637/250000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269299919506174645623132659972896307785932946556215125806321216069730580450388700028541708665109654363953822128010678501080413079562905000288146836254568228185907971539654800972624398529263664063107795889791753802758878769698527396105537015677184 (-470684039392711356941/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267832409345381823419321552421682448652105409365571265099346779685633596669904069416858341000761062696434888785420999846208201302474637872589591758154970360155519177891850177356410276999833912741306286056070727970077597970749038084559719960051968 (-1881891036113645493/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268336078857446467131632123707187394070382865370900727612084187267630073631570237478397035564326156849649041583045946122969694551233648787995457414965202720511768867400522393610690023073077986482199022573041026205696180683946678299278491252449408 (-1882181107666471191/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267350957865782658670665088992264898460778215729735756227228775764721840764332244802767015631372655494598646909064558035879621786304604457459628163071362890861104803749106257620060282227170781205648850260654397434422276318318677869806454047936640 (-940806909945601347/250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3256512230639793543773645392302630010087573512822980987167435986319029053472326609654619702187836448459807043708684744230292625406692918657027669077535293521039689024907495163754947802120350161748680447519298480769957007590383991186492177408676098 (-93768596455177825251/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269243606040534514010161773782157958907431632982469440485174481714912325358219988890181995781596749256352482962643241582339252772533886940790207824458351109446326533111710071270546088104093435193495332742995846866173176291189482444916479937781890 (-235337966789290101/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268871369344204887641509338393688983832554312331742378812322863253368950676385035029371524838997000732699801825426279758673467694234673964217559624814037182024254063558717431458122432047747822970233410400925392993801781739589101363989324633366658 (-117655587734253849/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254003181833971516203056894345049144195192588162028078707706948245351943111037864118305603786697563367732705937975555652169023215789005349535046868394003852456894862896776604029444838019904593256419468148559040232402055428593731876078548594622724 (-1873927027208321511/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3267969207828981452317635719459284299416913735018386639210256673985413906424873634251083781969638907889505604800615789083697035297279079629945882554526029339518345953256401144542330491357443308020854273578768270162647703479634586398079318461677829 (-1881969857672675687/500000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤97) (j : Fin n) :
    Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough97 : ∀ j : Fin 33,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h97 : j.val<97
  · let offset : Fin 33 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough97 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 97 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269834220209540365546613636963727921853517274634669361139343851007171524851157649962393060434774957026863404748242994605262441996074790067574667091005964310867464229230576310864395070035280811870384268354916238166534871676332818973882588734587136 (-235380482047540151/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268629914290326948423504518794598444456315628903883378095706845040261496499719951513667977570222092371857889224498578123517281650033354663177484094845132836856967640435778127317189831233656599779528677755544597907616438975767191647905808969007360 (-188235030381414961/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268692374831772413947001044444501559931650273193378681354719609673673995574711806280768240678185730378206442223498744683041438259128198058978687111018557262187556132592213506809713496808734785985061801180246852254476363134416940653167442414465152 (-470596575124157949/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267280995808100414937569570259476583133284043499499899377501352789427693597955184482882906422157489901221826372480983800295964938737938403571033843980691078752001792061844871752417905081128769959744653397875067323619801611985155989746792865820800 (-940786757430839637/250000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 97 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269299919506174645623132659972896307785932946556215125806321216069730580450388700028541708665109654363953822128010678501080413079562905000288146836254568228185907971539654800972624398529263664063107795889791753802758878769698527396105537015677184 (-470684039392711356941/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267832409345381823419321552421682448652105409365571265099346779685633596669904069416858341000761062696434888785420999846208201302474637872589591758154970360155519177891850177356410276999833912741306286056070727970077597970749038084559719960051968 (-1881891036113645493/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268336078857446467131632123707187394070382865370900727612084187267630073631570237478397035564326156849649041583045946122969694551233648787995457414965202720511768867400522393610690023073077986482199022573041026205696180683946678299278491252449408 (-1882181107666471191/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267350957865782658670665088992264898460778215729735756227228775764721840764332244802767015631372655494598646909064558035879621786304604457459628163071362890861104803749106257620060282227170781205648850260654397434422276318318677869806454047936640 (-940806909945601347/250000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 97 6 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 97 6 4 :=
  .leaf (decodeClippedLeaf 16 3256512230639793543773645392302630010087573512822980987167435986319029053472326609654619702187836448459807043708684744230292625406692918657027669077535293521039689024907495163754947802120350161748680447519298480769957007590383991186492177408676098 (-93768596455177825251/25000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 97 6 4 :=
  .split 2 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 97 6 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269243606040534514010161773782157958907431632982469440485174481714912325358219988890181995781596749256352482962643241582339252772533886940790207824458351109446326533111710071270546088104093435193495332742995846866173176291189482444916479937781890 (-235337966789290101/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268871369344204887641509338393688983832554312331742378812322863253368950676385035029371524838997000732699801825426279758673467694234673964217559624814037182024254063558717431458122432047747822970233410400925392993801781739589101363989324633366658 (-117655587734253849/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254003181833971516203056894345049144195192588162028078707706948245351943111037864118305603786697563367732705937975555652169023215789005349535046868394003852456894862896776604029444838019904593256419468148559040232402055428593731876078548594622724 (-1873927027208321511/500000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 97 6 4 :=
  .split 0 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 97 6 4 :=
  .leaf (decodeClippedLeaf 16 3267969207828981452317635719459284299416913735018386639210256673985413906424873634251083781969638907889505604800615789083697035297279079629945882554526029339518345953256401144542330491357443308020854273578768270162647703479634586398079318461677829 (-1881969857672675687/500000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 97 6 4 :=
  .split 1 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree8_packet0 from rfl]
  exact packedTree8OK_packet0

private theorem numeric310Signed323BoxG15S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG15S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed323BoxG15S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩

private theorem supportGridValid310SharedP249D80N128 : supportGrid310SharedP249D80N128.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[949397202450255954641888074967558023163599457510835125440216112691640123633347109345566008429476909845945507033922901175795924413990649419946027234363375100492696843006053189645145423046227785137728250138570713255914118927106202073827953498906126822294547440464165680151545057212504717380413618942342385236653716295776675607830419554002791036110905888543109604922740774493192160638826832580868913838686823627863984,
  886009210828741665595706899315285848663848877429308783950502763416701329898817875936178836003532291258518891959526169609025055427388301944674372346926215456479493581119528628660815346706999321251936632386025090016738446960245935843235449252563703265603294731804256652351908800261083650091972551089536252049503115498514254228198405594899465353599569109783113204331570061875818521424876477308297213297822063998938647,
  949412924333342470383314142473913670801677743575492364604804195080042228085387620080432164671923548841683103123390488310260416214694013127751604422648609024665123864710175530585523076821259800113668841068639155302728958424241739687167050839220053082986120152185795357570183253321934868529877949116670960189701060128271425247388488465916080446575828292250247496886040099774630867376842800563965069102783973710292969,
  933467619635196186080341969717414123883416129626454643400776532733892331859261376636792816426121069875171925920178682322447371376547589827856062772155924579130984141265333445236177760753413916378618769930557674148842675552708517411886895267720379846479311312537479387120437947937971361197801493751749171439908188829386152612096833585929888725012306419207169239588182426724323528019441066113913517126759255263189235,
  896422716044726700099788639469354618039931053152538017942307064377645623998810207480335924324390170083553057577265989602107056701872041926607019044329989430495654229628313822356207375844543565625929106566992926209982438272708344113870261967598479113400554436119830060519937422729993136012228841776933310374187488759710929162253058292565757211080980520993732401152332538068314340451043206602025539866986605609532317,
  151118665705119221731000275811312568449112639269161656695864341600148453687002254260850492282509832425694301269082198435200361173960393304438561177110380070086283044667909178240146159913006124265018203349750070211640151386546699063743765473450971535985666967426955194629252501401583125928761106779595114434821950849453949920728498167276699957982260535815308511294]

private def model_packet1 : ClippedChartReplay 128 94 6 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5038600107/1250000000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491715424549/2500000000000:ℚ),(4772112739/156250000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4767089921/156250000000:ℚ),(-701621451/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(4993078677/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934100874643/10000000000000:ℚ),(4767089921/156250000000:ℚ),(18917133659/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 94 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280947273716807154184020155849770436380836705132433353597015900993850659938357975793152220647335507874158782842956890505261900687138898923778008463363722641269266929862554417182091455082775132424107559829521832958001495087440244439178741272887552 (-3638832376870819506049233/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279760992274107430046766005829225795475843866099118974297869407205439005318497697107371597357471304077634314805889786946591721141852682267251163801544036024778306075026016003121460023468976481799335385938846806862697023199600456166765825802977536 (-7275033466107298835177483/1925875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279823296533964834997093204850253855041546498755276579477896172239492292905967319543340246688445035175426694740493464322146097268521767271516471826451710703016877531608947712842353626096386546571091947058483735173453931800659457491685266373664896 (-7275171774475375745322471/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278744224260818804344289020259838623163035640569392960325680978666583033457499259863403985690301976548106222725013143854867153258479431809149357813885302748156756151788278049308770811104874119343933443300112935016453167707688822376384603619864704 (-7272778286705514132862659/1925875000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280202383573246704630271748313610019581417209031593176251983951864997367958556842485568853344986263911898927643450743083601046012187131837383840776213290945601284811591007147532280300004127769327945680406038103081550027593715045397144100875616512 (-1819003160788026783974307/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279055615325448673584060465297110024762229410776255709628809584238905607471583687718826008730025507431500350816139302798241851735813650733509164234593855856826944055505984171558412569369155216880975487646078721197981402081455711962558150189072640 (-7273469083492385036852103/1925875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279512973393522491970462667629262752903925481841262506104196164584182894422516510141563856734656348570127303952714663067725106774852080630990106500375979886763503374216847302208775191480609422981030342403306966132188135597995737690499789145071744 (-7274483559101662073062659/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278689681986512510655502320115674297868614917500260180104739776256741023326442727263276061739192445468186523301501727320059600507436484369715285004210504058905155447410744310248674588793749445118530498958674825398176201577832714877126921283997824 (-1818164289700925940883061/481468750000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3268111241745788334469668181173703163311189466996452191120369915443422444019959352866590544430948075414928418139061574774725325241451538854307810302740082343828677967655822047355171096677790107609836647007261663201294487257678672537911381862203650 (-1812298125294889167945927/481468750000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280358977724694076955599777397980819118078263691796799728927666106417977799700936114326977862574925415737613305001823504735959911493590487921794942555068686639050273340954917893333208324482377730275211506381989538182245127029720502105487795290242 (-7276359928187662352126391/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280022425324352916358179257937481101023774983207284474710494400334897553116609727725613740413790068992640381191475470612202180756912535506345884635923547065681891237810023687991279638107359151760309011912494197523512583648461025542739501563150466 (-7275613455546613450397499/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264670884908530350298962912944859320704465483052649078510026206940467840894578052248255687906569570902174836971131905896716822883566037378428975831389523529048712306569772120288824700796440103062214918080560280163743123519734085697594696697200900 (-7241561310806018615278899/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3280658934186447741020409350596946683085251073343854607035041283637052030557421632275106156618405385234815684733823189314194499013846170048399779508896748244671013556762112960884395617218917008786776982529750333376953737611078106511865230966472965 (-7277025339967958639010643/1925875000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤94) (j : Fin n) :
    Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough94 : ∀ j : Fin 30,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h94 : j.val<94
  · let offset : Fin 30 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough94 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 94 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280947273716807154184020155849770436380836705132433353597015900993850659938357975793152220647335507874158782842956890505261900687138898923778008463363722641269266929862554417182091455082775132424107559829521832958001495087440244439178741272887552 (-3638832376870819506049233/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279760992274107430046766005829225795475843866099118974297869407205439005318497697107371597357471304077634314805889786946591721141852682267251163801544036024778306075026016003121460023468976481799335385938846806862697023199600456166765825802977536 (-7275033466107298835177483/1925875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279823296533964834997093204850253855041546498755276579477896172239492292905967319543340246688445035175426694740493464322146097268521767271516471826451710703016877531608947712842353626096386546571091947058483735173453931800659457491685266373664896 (-7275171774475375745322471/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278744224260818804344289020259838623163035640569392960325680978666583033457499259863403985690301976548106222725013143854867153258479431809149357813885302748156756151788278049308770811104874119343933443300112935016453167707688822376384603619864704 (-7272778286705514132862659/1925875000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 94 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280202383573246704630271748313610019581417209031593176251983951864997367958556842485568853344986263911898927643450743083601046012187131837383840776213290945601284811591007147532280300004127769327945680406038103081550027593715045397144100875616512 (-1819003160788026783974307/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279055615325448673584060465297110024762229410776255709628809584238905607471583687718826008730025507431500350816139302798241851735813650733509164234593855856826944055505984171558412569369155216880975487646078721197981402081455711962558150189072640 (-7273469083492385036852103/1925875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279512973393522491970462667629262752903925481841262506104196164584182894422516510141563856734656348570127303952714663067725106774852080630990106500375979886763503374216847302208775191480609422981030342403306966132188135597995737690499789145071744 (-7274483559101662073062659/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278689681986512510655502320115674297868614917500260180104739776256741023326442727263276061739192445468186523301501727320059600507436484369715285004210504058905155447410744310248674588793749445118530498958674825398176201577832714877126921283997824 (-1818164289700925940883061/481468750000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 94 6 4 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 94 6 4 :=
  .leaf (decodeClippedLeaf 16 3268111241745788334469668181173703163311189466996452191120369915443422444019959352866590544430948075414928418139061574774725325241451538854307810302740082343828677967655822047355171096677790107609836647007261663201294487257678672537911381862203650 (-1812298125294889167945927/481468750000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 94 6 4 :=
  .split 2 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 94 6 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280358977724694076955599777397980819118078263691796799728927666106417977799700936114326977862574925415737613305001823504735959911493590487921794942555068686639050273340954917893333208324482377730275211506381989538182245127029720502105487795290242 (-7276359928187662352126391/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280022425324352916358179257937481101023774983207284474710494400334897553116609727725613740413790068992640381191475470612202180756912535506345884635923547065681891237810023687991279638107359151760309011912494197523512583648461025542739501563150466 (-7275613455546613450397499/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264670884908530350298962912944859320704465483052649078510026206940467840894578052248255687906569570902174836971131905896716822883566037378428975831389523529048712306569772120288824700796440103062214918080560280163743123519734085697594696697200900 (-7241561310806018615278899/1925875000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 94 6 4 :=
  .split 0 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 94 6 4 :=
  .leaf (decodeClippedLeaf 16 3280658934186447741020409350596946683085251073343854607035041283637052030557421632275106156618405385234815684733823189314194499013846170048399779508896748244671013556762112960884395617218917008786776982529750333376953737611078106511865230966472965 (-7277025339967958639010643/1925875000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 94 6 4 :=
  .split 1 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree8_packet1 from rfl]
  exact packedTree8OK_packet1

private theorem numeric310Signed323BoxG15S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG15S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP501D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230402979873, 10230402979876), (10462475211877, 10462475211880), (10696203222509, 10696203222512),
  (10931573847225, 10931573847228), (11168574218894, 11168574218897), (11407191756856, 11407191756859), (11647414156524, 11647414156527),
  (11889229379511, 11889229379514), (12132625644241, 12132625644244), (12377591417017, 12377591417020), (12624115403513, 12624115403516),
  (12872186540672, 12872186540675), (13121793988980, 13121793988983), (13372927125094, 13372927125097), (13625575534808, 13625575534811),
  (13879729006331, 13879729006334), (14135377523865, 14135377523868), (14392511261460, 14392511261463), (14651120577143, 14651120577146),
  (14911196007286, 14911196007289), (15172728261220, 15172728261223), (15435708216070, 15435708216073), (15700126911803, 15700126911806),
  (15965975546478, 15965975546481), (16233245471686, 16233245471689), (16501928188175, 16501928188178), (16772015341640, 16772015341643),
  (17043498718684, 17043498718687), (17316370242932, 17316370242935), (17590621971290, 17590621971293), (17866246090350, 17866246090353),
  (18143234912925, 18143234912928), (18421580874713, 18421580874716), (18701276531083, 18701276531086), (18982314553977, 18982314553980),
  (19264687728922, 19264687728925), (19548388952152, 19548388952155), (19833411227821, 19833411227824), (20119747665324, 20119747665327),
  (20407391476704, 20407391476707), (20696335974145, 20696335974148), (20986574567559, 20986574567562), (21278100762242, 21278100762245),
  (21570908156615, 21570908156618), (21864990440036, 21864990440039), (22160341390686, 22160341390689), (22456954873518, 22456954873521),
  (22754824838276, 22754824838279), (23053945317576, 23053945317579), (23354310425043, 23354310425046), (23655914353512, 23655914353515),
  (23958751373278, 23958751373281), (24262815830404, 24262815830407), (24568102145081, 24568102145084), (24874604810031, 24874604810034),
  (25182318388964, 25182318388967), (25491237515076, 25491237515079), (25801356889594, 25801356889597), (26112671280363, 26112671280366),
  (26425175520468, 26425175520471), (26738864506908, 26738864506911), (27053733199290, 27053733199293), (27369776618576, 27369776618579),
  (27686989845856, 27686989845859)
]

private def supportGrid310SharedP501D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP501D160N64[i.val]!⟩

private theorem supportGridValid310SharedP501D160N64 : supportGrid310SharedP501D160N64.Valid (501/341:ℚ) (501/341:ℚ) := by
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

private def model_packet2 : ClippedChartReplay 64 93 6 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP501D160N64 (by decide) (501/341:ℚ) 12444236521247226303839879479933461410187576470512213452477564533180145519206797500220098182907562692996754116656715070797153646518407590893988114615001121749856456024706053565140158651503447816433656587568596145618131963677433714466365823111472151737519451182733488897768795116935754163473119220592466420204566754291703585023419951574327380288149760250799137506699914043812208680900687965519011789049163137081405309129851332114825937635666781355787095994060791867374813728273756994849554582329673517974119331513110309838191283963450577556811136652270593610276486257228474160829496174239235010071328491731435982888608659180759675190884557460744290410975401807080495101264843424051345754992505536779271289064995278118556609940105081045540109695692611802195196693194456168432682388305059651633346799372804200962454734335114975878394854146956156718255482903408137568837008029070436606841112103045461722432763061084134571111232138225904358275151368045917184515872136313252136078765821592236440549695264656769162543620250979681630959863249394331503611104000962425114422925259222826441987054477637818391204929895279028332490333416019316195829462932120405108740585243426117495802074303993331905232482871019274710269737512325120733057823422054320656291791393672616338478971764229548895221493267584263312556049714363640329780366699569565775337567616461905871085037593017324190324030446495857880491159426811916912751710797456366596589192823862634296661646347592606679561709801375671712156672322707910464575388107522363951541181656237750558291842422895578959579626907115400460478971426368115082280507576296453398155907798631678428755958182475043171679861383006263546225594977086153520327253668624458218004555623107713655405904259592923264594669230031203987481858407960198525550093943916127132065140664081358768201735405189174283453500370744048981097871306729900773478209643879456772946502843360338046747382764927960766985388177973392705671523761319408759227953331886563374936936548276598034274156470961394588222655464454532558154854520461328013673192209551121019591785516533267863084713853833706092110309129537486227134952975272106901147992950391929463360486639920644273704613227001618274536989135227657336494637687430918929283709225259628401529088033676123343211020050482731824273118340387644021859280647083273691356733137175737394200649437472424524303371189751587599793174840808383627598627670856766329208412319929714 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 93 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314190242921027606914371787700779889431353769712178696597691822747832681183771903267881595689491101233181208780705815867726377832636267723575658954075654442864328286882640040620134018475652426250636109426179779506377806607434611342088926698950912 (-59166222854398660076211/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313114843265206312312481543139550332070523141108652089800389685782929915033797986999783849683238835903260715812351305760772156248926054030400851588125524395598425313989060501163179787664541783268983699638905194050828947264555525442805232270209152 (-29573512038891293781069/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313498019672714757882512668727578882920465277580159303914494643355129790088199987937931794531574324752881694742442738332332109214088271275662208461130151737728583465460894008865067369534405834688349145467735320947178034766003205681879456066064642 (-59153862539230551670329/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313702592271761005214818697312070436411480718924792744080936031650211246022428164967391875182751119037729539885379417104159673746483421606061019934926357061592622669629990488178835754612638855022733308341059932078446705933498666680654260718817536 (-7394689691696919377927/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312377220215500091536240639195630493771770282846169711066529270764045504574116934886282365436599502221855896932263592817737922114389979482168564424840944650505995093150408220313464265241458786504397966536417642362265170453424958261423419465158912 (-29566926990344052188333/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312783890955111727124892637224135112552780356179898373014332956352913656253293873257932592286102664355053843809122178796563596266520761190775498955125143748536877797273792340080192453590538239601888180163359939860938251202468413634207250739273856 (-2365644585905087946393/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311669603230741982404689238016891114429118464853939321665841643332181966191628103045389829214856494549957652619531814629994241705036167761135672474669298282409897984339217526729309029009330760683548676512409092670706597145122787853753564306407552 (-59121223595003492507691/15500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3299305776078683103529983363126793063512663087247067681130787983653181564588700640539202421268971801691865351950326246971535087389324938395805558469853965029356262982713401424243451377379108810889361608251775696005228942388176553174475779319632131 (-58900498254399243780951/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313569023607652207449631031227298242558151878059649021494500496169486387862163318710543117260688645690044499181602959898118423728704798190171666274663188303407242040268288910242694378793744739448985196791739169355273073228605414194535621529387138 (-29577565089010681999227/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313351297308259727258025046248414035900339273875372502779218028982375566896368884306930134473052065066820427105430250036905323592601059974137138682083579713852882043966213069003249072377932171197185770611636007273065453925196521229002894173696130 (-59151243376639948688799/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297337695990659698578938809409593525384838005252796032005446318661199592545074950942451138624185064020754760449653847574142125336951271478854928397510908001549722810472376582798008856556182141240048790430890830447286029384937307748452260238610692 (-58865362549862529277881/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313954127488082031199744573708296561819271096971803697285032910399272592225955925145122440562684734329416744245460999694479749098994178218698643751580069824063307648918592144370067479636622244990018629600801546545609602560919193404314009075208453 (-11832401239983640893037/3100000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤93) (j : Fin n) :
    Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
  decide +kernel

private theorem supportThrough93 : ∀ j : Fin 29,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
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
  by_cases h93 : j.val<93
  · let offset : Fin 29 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough93 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG15S4 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (25/8:ℚ) (501/160:ℚ) (501/341:ℚ) supportGrid310SharedP501D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP501D160N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG15S4 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S4 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet2 : Array ℕ := #[401527367000212896321211453597994543697115182949020860032426496366756771033248996487864447968839087020475405803307131969739480886584385992405970102029859668773969195895469127458481221610876073549763369221882469410035333782903030648940472194225252036797215776579553406415187078259729070888330078577081338040613371181440080895772725275960712788873621337190415154343103432254269905856858497464768580952445901539961378,
  951537153462236856864812430213383772267734208623415923575074436317869961930372991606216561425541476159423801432924472506779626792171525013580626801703698566383195082197980943745241582975082515202604811137900772885837991705430563097391250580989630897423313126238722900335985700478716068271417419413718272539915479106432465436906139968725390218219913776716562923222179349298241822284826751116263490450221601382233715,
  948241971039608295379770324397107553917897287399363091513939201056004790040975155357952701758791241689738837465877591662123119185339240961776553472380878009099103758694305674279589296162920587590488012324698251469163279304670717411902043869436706477574289976109668218507186238346740689017156852738924319062885708354429394690294617656516629240902966261891127598424436637779102314386782818450404097195385995363452226,
  954153442426213547797893457104699608939241567038564398550385119419175236985354648542711246089608773289810603465392779869397445710206041007708987408121890842303435240110820676114513637424041769483475802503990974882621289006328804770233303599851234017881470571653015000509721216695264632441020345519683915259649396211047345287936313372024040438370366837429029223791491715968820975625244661979305649076835408986818672,
  952651813695214350278147641093610599974393731511282115283146400875223744831481301521958638438823530859476776488674677872996336820825681750364874471540697315694838137418887645957605823493229026293287897780962731748277544888078388358791925784663627727740465921284509511550854849839286021252108878847244998661207503071248358076335713680152520598565547666792787403648406914296753818731468992784557585585514208053123661,
  949851027630390610041717980604318262825209455285314961786599332928897860240113095210578856772834355388276504174639136713925101684910138580601450139476347065905329098616071760791497152188996011482307455984139591111219788881182155885946451225555313130581632857779539394015803323138964204790411827117976443953219220585066576249497252884695181866245507650309491972849678354093380188027637244182349374528957133780607432,
  4374352729218328340382851292131974548815473276613140099809920198958990110376110830910492356010941352252870003818064642921127939195952447522409503355771037902679158510877702122572204]

private def model_packet3 : ClippedChartReplay 64 103 6 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968371275461/10000000000000:ℚ),(36303432337/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(36267441663/1250000000000:ℚ),(-13461345143/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(36267441663/1250000000000:ℚ),(7197941281/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 103 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336109022192227748765687843404938892613248345215401558811480554605892277676550791297899284392645011281471493115161481864487765333922110064995858835187252661120619474122200970243319221916800032234012194032063307593790410882944045176713747816718592 (-747446913511326750948199/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334906904215250141093762614337277777551088612488186885517549652729974560239188897091303331867916768745005119832509239169576126408201920211413735265462450750341993570858711777709772483968941253411806579514100535102879300163032357583412678117761280 (-298871033618834128845861/77810000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335061935550814383820427101261436658616734841727758958571822053237848227869629727680372844931581261075055811273649805394434553187858880150172956304924169653175047790699725937336479193224362871810203444147750821324134069068385703914296657733763200 (-1494424667691883587569739/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333850492772403447408157410803639391928900703314980852415915763771059122934889231556248840024961227653986657020520805755833394812819485975294996540959179452365305460438347611890166914026455282646858760689071200888363227225088590972587565455384704 (-1493881814116823103259701/389050000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335410834196628404162574019898302171476978677695081823466375791452276299746018354174518317293479334868119856365479140273146185364425399083239473157485207717450716815616563539783763784204071235202093027774815531500247415413037577086049509646999808 (-186822624864529563810867/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334476452627289740137853028279725007265293530976020374909689937441452339227342661486939694893051416900241230795451015039045932276054217811628341161049825208899936676968771459164764942105521219520755758454763218017719527002830205668248083155067136 (-747081149829548987706893/194525000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3334782087320084476927404370057958675216656261584698434227681900932054614599131040485306074295764055106594155755126581928304493895927128580589601008028755160173320269891563369031862159902265077013330743273497224090431727753108800643904560564625536 (-298859853082297049810709/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333681031436855579841462156110671692731560462667005206193106893216886040466219243129058966435327179522603836982831146523345454547908840824662122173963978783514538285246773823668295231494587997819182921888628619129444149902455507636642300694904960 (-1493805859435206299598711/389050000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3321738487352910713414266483669380164053217110807586408633897592480038151723359815457119485511650426755027465068011002681401550624359023605045878623795633816451351000720414920641436016016179865407444296192963766023609934622884359733653653656903938 (-744227268246005274845127/194525000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335644761687338687105977540793621254079126051278420644483346131353364528650228969884665563645484163522517093805596836405954023748788343339480056303052764180353525235344290949524948057192102497445956428185448064189649503496386508277153725659996290 (-149468583170262282244377/38905000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335409401615402860221304966665075361409911342336686883494366616690097634837223112953326174897807781168279383787566026585829618975774244287477870943009457161336764362126956818392943883475798477321659082303441262709377108178704308100292242263425154 (-373645081021731910645617/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320304421452007593459805434660470010086566834332357423849081023723719269949294321782274919892675693728618008104294319802737057271090577819732463353160911730637251350155774697826654395888367182409403800265046357878529022076255447936971673353093250 (-1487811881551094786887431/389050000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3335499367716384288107105860924810679908630163013788374828267969375738724709974739316389351997233812125774324450955678603301118857960507598136945749120746174493068401908334678353990030689678579714746238317355337340888097298489300386810213703819525 (-1494620667949657395785349/389050000000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤103) (j : Fin n) :
    Fin 103 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough103 : ∀ j : Fin 39,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet3 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet3 offset
    rwa [atIndex] at valid
  by_cases h103 : j.val<103
  · let offset : Fin 39 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough103 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 103 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336109022192227748765687843404938892613248345215401558811480554605892277676550791297899284392645011281471493115161481864487765333922110064995858835187252661120619474122200970243319221916800032234012194032063307593790410882944045176713747816718592 (-747446913511326750948199/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334906904215250141093762614337277777551088612488186885517549652729974560239188897091303331867916768745005119832509239169576126408201920211413735265462450750341993570858711777709772483968941253411806579514100535102879300163032357583412678117761280 (-298871033618834128845861/77810000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335061935550814383820427101261436658616734841727758958571822053237848227869629727680372844931581261075055811273649805394434553187858880150172956304924169653175047790699725937336479193224362871810203444147750821324134069068385703914296657733763200 (-1494424667691883587569739/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333850492772403447408157410803639391928900703314980852415915763771059122934889231556248840024961227653986657020520805755833394812819485975294996540959179452365305460438347611890166914026455282646858760689071200888363227225088590972587565455384704 (-1493881814116823103259701/389050000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 103 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335410834196628404162574019898302171476978677695081823466375791452276299746018354174518317293479334868119856365479140273146185364425399083239473157485207717450716815616563539783763784204071235202093027774815531500247415413037577086049509646999808 (-186822624864529563810867/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334476452627289740137853028279725007265293530976020374909689937441452339227342661486939694893051416900241230795451015039045932276054217811628341161049825208899936676968771459164764942105521219520755758454763218017719527002830205668248083155067136 (-747081149829548987706893/194525000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3334782087320084476927404370057958675216656261584698434227681900932054614599131040485306074295764055106594155755126581928304493895927128580589601008028755160173320269891563369031862159902265077013330743273497224090431727753108800643904560564625536 (-298859853082297049810709/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333681031436855579841462156110671692731560462667005206193106893216886040466219243129058966435327179522603836982831146523345454547908840824662122173963978783514538285246773823668295231494587997819182921888628619129444149902455507636642300694904960 (-1493805859435206299598711/389050000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 103 6 4 :=
  .split 1 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 103 6 4 :=
  .leaf (decodeClippedLeaf 16 3321738487352910713414266483669380164053217110807586408633897592480038151723359815457119485511650426755027465068011002681401550624359023605045878623795633816451351000720414920641436016016179865407444296192963766023609934622884359733653653656903938 (-744227268246005274845127/194525000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 103 6 4 :=
  .split 2 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 103 6 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335644761687338687105977540793621254079126051278420644483346131353364528650228969884665563645484163522517093805596836405954023748788343339480056303052764180353525235344290949524948057192102497445956428185448064189649503496386508277153725659996290 (-149468583170262282244377/38905000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335409401615402860221304966665075361409911342336686883494366616690097634837223112953326174897807781168279383787566026585829618975774244287477870943009457161336764362126956818392943883475798477321659082303441262709377108178704308100292242263425154 (-373645081021731910645617/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320304421452007593459805434660470010086566834332357423849081023723719269949294321782274919892675693728618008104294319802737057271090577819732463353160911730637251350155774697826654395888367182409403800265046357878529022076255447936971673353093250 (-1487811881551094786887431/389050000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 103 6 4 :=
  .split 0 true packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 103 6 4 :=
  .leaf (decodeClippedLeaf 16 3335499367716384288107105860924810679908630163013788374828267969375738724709974739316389351997233812125774324450955678603301118857960507598136945749120746174493068401908334678353990030689678579714746238317355337340888097298489300386810213703819525 (-1494620667949657395785349/389050000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 103 6 4 :=
  .split 1 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree8_packet2 from rfl]
  exact packedTree8OK_packet2

private theorem numeric310Signed323BoxG15S6Grouped4Support16 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed323BoxG15S6Grouped4Support16 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S6Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet4 : ClippedChartReplay 128 91 6 4 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) 3929827523407685658112417085941956084895604659852568842616060995439282018846368199290714434160247559419097441212592581451586952206194238536500653169096954167570715041848649369420996345909709696617988303158474157696561053201959539955133312699823317681327931005769240659713931793580403723439036161503656284033994539878162516986921309180074964347722610145230585062424844102023586927106560761109444659998411526341311006556134325390789993870067590426081919299742131684960208406974507364861505132480392815335585768804952764151663653342257098150519944497783024442379430491289170827990230805238131070457179263685020941053784912578749605514654934311462820764595894169723029490960956141783622226076951743806643062569500827416423962421155875864196936638159846690191446863470971903126194982350247528738330619312045592172675559785803688242411169712382354962215690577601335143885661682780076344559334136470179064434170264010020886727171524787390879159852620161422803126315284129216040230742348635283221176482364117944729094711295411431474938088000329275730142122614514821404906322196274601542489224418951943045832482283559828666252931827978725472866452204601050021018843249128902242197789267795519072479255272610741053832721156097293658362494911931686186156330659712965064907664359649880530817858706235607169035391409283422236662092835584954906821464355235031018578438425797802978283656504712040917303671496189028166262648834166009417585843216515900385442422913594541143801391130302606566885309259770304141645780650227281733164818031220450741411163849094936835038423890557833269363744475533574136842010620769699804707862729689860528335412298191373075673546251061625895545286341944778053273027896409583753587715188761563650637566377273950278019332775453640042260000180419343444912230175075113530983530815229571804504414641134036049242466924364860564754591164527258527367126246431967711031373490078865561151461370759292970739027498487737114680536857225259260024112356745923797377941561178290544137997590273581600146441281239033763534020409826400503450357989650210862463673887806707036398834881168753757176099912751707724379334431075495624051801747282528806234948513352199553338181974007359535322422099961455566787655716670983869412861422108273954213867888858451979452241086541708578967438927755900394176367686709264648804858841304419074202718458984561813395650175152990464 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124608314743/125000000000:ℚ),(2246251281/78125000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35904814659/1250000000000:ℚ),(-26698954653/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(2282727117/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(35904814659/1250000000000:ℚ),(35631781363/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 91 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347016435176262234590005266392990527632388492912224286791521329093240629125012244893731855203579582436337606936234410056630158063620934416853904249076209721440265155787770256635466283270172134788834331727656810753483373182171232259197506668994816 (-15027690174111162395616323/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345988779545656875341800356118105826898401027006405314040445947830122659200518780938368870773882041957063020106249161018045516648983920690762788660409052616153503189973467142204386377511646434188537974182584452212038972201551830601821562198257792 (-15023076170016546444025827/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346806522956283008171085320967729441206874093688320734413606383722221945868695263047445014085737351761393390508568249470497184772514445818482079125728568514966776697925218179778595553944257925797146869994976153259734577406175235241210626272141570 (-15026747891929451731689323/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3346346768570521923618480334732565307490872430426822486185798948630111127876526600254762256273775342587279586095051926796019274388111076691737320183701519842849203532491765504363900932927400966525179855072229523328490236433186549322354756929986816 (-7512341777273941452937059/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345562573607511714789833089169499073899544288645453864729251347838649333326562932673177378018811881433293779051485000976153085580408938715343333052191609849964112531947098220532108786700840619270465534303087419134512200221984634938342788658110720 (-29338208029257841634709/7613769531250000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3345726226477362240186694390967436463003925471155758328807487509565722603324860216823276790743919584016851039799546047569640380325640719443637117486998326074619980282029130441349068848741618343251844810146390264622897122110130554066509483675996288 (-15021897324079948874753643/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344786765756404602128346625718358591188335005783960937399873943209244182272702218236377192639083164406198994780772458187061900710762896475668857371684870963357568288250874397711052820378835896862985604351034919867856433925040139588795433303134336 (-375441978331914967657863/97456250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3330880986313673106215918289202518761790312355399379312994771170373088337087081965125272809625089861764530086344328292229727937373642039161128144663019483553841036459973206584517875564088166696686403111242355982481133254568207039338914592808771842 (-3738811008220005431513337/974562500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346717807108007943572983273993421533721067169003721218869561388803196447381676734778329169732036120774469307031030676563812096393547163502174674796606335923641670903934418342485985251310602161561732507927511521172452198076491813108189667397238914 (-15026349363683822942106969/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346627997288615251336112412070145134863635783907437848636346541782041798404246027414289233474275443281875568504843262799249065716214927270679532651892111262836286058280550836429922788276666595440647498616415050290920825986066849061198676044345474 (-3756486531292922299296051/974562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3331250409941414005959867090112316597150161975223777246417582468423437391025061602647759222289144846422332121823898955102943984334732270149415661485959213598265511626846671209115471369511611740187527047978724510861979321509654938028831935589785860 (-2991380578230140933255979/779650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3346170951783717599516161345582357702714896986849234472466288314663663449180695117964511682916543793366020351960499432900803810217055695737955545380513902710798863621653548591870871897373155135256137542458304764557938592236191760371995267188924677 (-15023894028980180960502133/3898250000000000000000000:ℚ) true))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (503/160:ℚ) := by
  decide +kernel

private def supportIndex_packet4 {n : ℕ} (start : ℕ) (bound : start+n≤91) (j : Fin n) :
    Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet4 : ∀ j : Fin 64,((model_packet4.core.support (supportIndex_packet4 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough91 : ∀ j : Fin 27,((model_packet4.core.support (supportIndex_packet4 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet4 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet4 offset
    rwa [atIndex] at valid
  by_cases h91 : j.val<91
  · let offset : Fin 27 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet4 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough91 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG15S7 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Signed323BoxG15S7 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet4.core.signs i (model_packet4.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S7 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet5 : ClippedChartReplay 128 82 8 4 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) 20282493949109833973156528809466806263902409876071595505481023260755385277600522402489064977258744614993462931108570759320809701145691845040841315380675252551400392524994096152831995914745911728976934954820167854809825428938417328656365407755675290138184011877178839770964011685246175559052416942127633961542804986251113520664646985485000389867099769765796609374219430235719775193885740880621993325433873563699578891601516290435422416963893574657875734573534389354557078944210934857484563903814586169451634103850224791810759067615749123681132760560503778692577662239222864687075709648298697357942035809197434419061360595439536169751495439986878354579269295520768146274856794101501076061733151199284095957637333230486304223161220257192386687142957774932152782664835071647345501842147142150595389490197547754369607578944037483300241987183645199412242893074149591600500082819564814026884018277744570372539222633071491920223492012567894833383915204907169343416593916222520987247430936859667260130728685694267889984950356613079192014566441823000063315607851614743332172780744792531152505479802745643006416341979100137933640200790615043165586581344940013699959922480561888667691220983103316140307195158929955279818620875968477550828863135418616319972388564947403471567686826620912141841865339252700639454501175406745454660156733053902279210946653117912836479905149704781041770619014355320669548793720081598115482653313379113449493800747521270295834078523505163279541193943020481406043229660998029908684430830233975053391726534798110953871421892240244844077364348701392971120402568022190478089823346242564463616900855418715398247192971541092115251556422881747787898648530274230805543073606258132198834038664125885156841011602715285272541403339753431599398628150801933037874873112084921051636198247941620943426404508808833847026788313046181467626368876501956889961247020351178228245965223895201852385860449437132337854316994517575065585986100503713278740254096671585280449766385033193916804177749611683679827236829797599631696263838265624268166881000455356024088223223920966900885460617257966424782927284815508998763043493766279280 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62691901/78125000000:ℚ),(501480979/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2234660681/625000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999306749811/2000000000000:ℚ),(1983893077/312500000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984622573543/5000000000000:ℚ),(35224174277/1250000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8797621897/312500000000:ℚ),(-1641009117/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(886266733/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(39755268909/40000000000:ℚ),(8797621897/312500000000:ℚ),(34926626879/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet5 : ClippedChartTree 82 8 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3367146128871870915324553714897579126447710462925830948413610289009015270420930141593167524116990711709680679772684130354029486630030033236144230492844124079640683460837510585481916301373294657974194610630367937672658206840106464560205922923217025 (-607127279203423458404583/156550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368666514303362020432662447305991594848137177599817580641025202017300433380271140701733295217757295029906912068126258105539956417358548469069270218385826979680543726167326079308642043482179606685909315606302021627864055554061316350836338139517186 (-6074014153954510749918579/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368335483852472927060068192599646211660155511080036985259714504316871057584132254825248340144444091266022675851816802441455208446364155300873508749328932895147829306458190922040359357907630522629466322555380391997438803717612628345279085213773952 (-75917716349996012041689/19568750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368677974953168570837431458037147223326908652900816546353424362157463360779186216843347501665843363063553546345483721712919480217027590048148702232052820674465862913005809679851756804141286972738750308895879006712044263220270860019891791091912964 (-47453397245675757039729/12230468750000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3368585612534500471195525283068270394745365594088337460877545218538453252343480291583717032009349817445358962243900843047292151560547965617554930518958909305527207028693299332435423005782670711231226211424453225659620784407168132075239574164132097 (-379616766634328728275903/97843750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368073451722805754011933410156319131764600433675532753626719823656717637503664364737819900453341374689254402837250363941368391843576308296668678468297008737678038455505181313638646465058349974048326142796947127690443184942083524767521996255551619 (-6072944832063278372981269/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368196575567431680454175839369667020753088009499775891820075392158928620609716931657862033951629971399631746131054798589866266372149483459579701111281921520721764407727333981690605962784005456473535771272764486852548083804816823634456703914397956 (-1214633359048359461746779/313100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353942678886827270728029354514492951140625988659844048335010111154007854510376572857491876676290288272572657455801694928853590949521359795955366145737794784798307671160859243070062487809147946441513920544057507511326287961278401955773982026944772 (-3023732827215442493353959/782750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368470615332464633714786299301560573215880957119226353935802112386998641666929747465404918754805867196836631177150862602814087753415277531782570421008228963812009223173938845976216058261913899437547723071102953832664163635629193666151807052128386 (-1518415249033926518903541/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368235984574607337850550296828312854078884696832594460125403823657158520046613369452957493640120094037672011116207609473294155417672392369820013325937203546722187233528725576192423302231601881350959157670262638346388882668894577537725793761943682 (-6073237953036325614125889/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3352164350693895971628167170913766567914660261630267537775648335704510628235308383754456474883404881760760166429007974874269132410010850466247921672086604158148023198275057864628072789822035880138008453636295175061978365686290631911770149872128262 (-1208851847354565235284543/313100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3367837753040762936745949522089745468965399736561611911241322965839946503174010649784096608035087016439945255996936980256274361359600961990807515444042214697415704617277606903663890252626270438022586548031286853371383410993954052937145658691473671 (-3036259955289506996955981/782750000000000000000000:ℚ) true))

private theorem cap_checked_packet5 : ∀ j,ClippedCapPowers.Valid (model_packet5.capPower j) (model_packet5.caps j) (101/32:ℚ) := by
  decide +kernel

private def supportIndex_packet5 {n : ℕ} (start : ℕ) (bound : start+n≤82) (j : Fin n) :
    Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet5 : ∀ j : Fin 64,((model_packet5.core.support (supportIndex_packet5 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough82 : ∀ j : Fin 18,((model_packet5.core.support (supportIndex_packet5 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet5 : ∀ j,((model_packet5.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet5 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet5 offset
    rwa [atIndex] at valid
  by_cases h82 : j.val<82
  · let offset : Fin 18 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet5 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough82 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet5 : tree_packet5.check model_packet5 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed323BoxG15S9 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet5.core.parameters p X model_packet5.core.orders model_packet5.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet5.core.signs i (model_packet5.core.orders i 0))
    (bank : ∀ j,(model_packet5.bank j).eval (chartPoint p X)≤(model_packet5.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet5.core.orders model_packet5.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet5.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked_packet5,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet5,asRow,Row.eval]
    simp
  exact tree_packet5.sound ⟨hCore,cap_checked_packet5,bank⟩ ranges tree_checked_packet5




private theorem physical310Signed323BoxG15S9 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet5.core.parameters.k:ℝ) (model_packet5.core.parameters.A:ℝ)
      (model_packet5.core.parameters.d:ℝ) X model_packet5.core.orders model_packet5.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet5.core.signs i (model_packet5.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet5.core.signs i (model_packet5.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet5.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet5.core.parameters.k := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet5.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet5.core.parameters.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet5.core.parameters.firstTail:ℝ)+(model_packet5.core.parameters.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S9 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S1Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S4, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S6Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S7, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S9⟩

#print axioms solution
