-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off12MaxS2_Box330Off12MaxS11_Box330Off12MaxS13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:26:43.854253+00:00
-- url     : https://prove2.me/submissions/22043671-fed0-47db-af66-f9a439999299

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

private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]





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

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩

private theorem supportGridValid310SharedP499D160N64 : supportGrid310SharedP499D160N64.Valid (499/339:ℚ) (499/339:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[883872128957131182355361348751572070422852126322533730113755006596025559758124035804046615267994781505700577092028490610881519113012680936931854423695519609235928596757518053579766084086158421603342329585797376752666314271405284893645134869710379982068714067613227843776486872113025478060523566152636292232996599565536678325847717269259938011767790515935277395117753383647910508314217397055933371194823712241696939,
  912104193614525473433114104733140489341627506336626471341562848112321817258305310944369303434319240562187014499348751789117323411757203577566029084539483299136897938310723971090188286884332055524904187309774112536422167713078414430188348382694347723179618613035629275554200414735942454764275584299935809054539830367634883695409756418695665878264327169986453060472241326861875645128962766997719678971573358211415111,
  982474491269532964606379344027273098609049810224617682115382457920124732687264002797200628385730469652989577995036903595497655553018463300522782794557629233315289142911615669912958437656847824152061302479374643512151765536015802743414843553802547459879952980014731463537957796304644224040623545746988479822066124091250138852054203650980483540217209709615094240664339844578591536034109346500590107516361017215619712,
  388199950620295646716369970500672741207294090234102834350830482843388185572485365751720536087313005436118303816124457997441121512016819484778099930609052217816335387535936401859661792904444892217360779215329039268551627529776743419774425953733284995981447260110505761889119954280588505103099132973556513915757936312582719043635316150757552797086627486845284638897669645786745878356238889261831240044391517108033711,
  891266652923740469393816039125994069814283005730931189018790673366687875739785345440814201675373871606013703051585152452132709548628557132619885544516509829982978754484739389694633136881411193208957498479846533159898277008173790258961710446411983214286233309055736451678284441637659533022641183522780884848746805412707835818527813423819217624052327938342596777430492329392414117808262897945765870106890241750847371,
  7662624747768114526998519156694505884562295709528598505595579555426600075441590633920477944178215195625]

private def model_packet2 : ClippedChartReplay 64 84 9 1 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(397087/100000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(604713/20000000:ℚ),(396671/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(396671/100000000:ℚ),(604713/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(397087/100000000:ℚ),(855163/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(854273/50000000:ℚ),(604713/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2483602867943/2500000000000:ℚ),(151021/5000000:ℚ),(151021/5000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(604713/20000000:ℚ),(854273/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(855163/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 84 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291570540726433890228818245178584043098522829284694632117589267008413411119577700378000688069979884307981334342277224237149386936344454711875819768755986557965177478826629243691805194270045992461511767616303906010578907419359266373146912634065152 (-4877279713056978007094169/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290549266594016789831962648688521943626953633993282547360254030909016554760747997909631135103477776297271159825072081091924427260757282035257054628252810910737800431168867945241544919399079211121382460447153145923331848773297789850469372362903808 (-4875766485834382345039833/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290678980312281486392593478834652300144014779609538174682344616563043922289339579230036050100627641902069288343577865278930836034040623688601665041117914792768877275178275986254302244939460688030827774165541420132764200446877692553994830937477376 (-2437979286715232966764723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289877724609218285823211946124682158642069324103269324189997234427043564052019677783311239750584007294591171299161553499501987519565644390527371205334853527393490771231257997619928078026826722851384735502322673236448352544061785500701602946633984 (-2437385727240663950860387/643250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291349975311521547307702827385346200311417286943709253214439714095727797811406864708584485248311367979041143311319030395539334150238576423749325264350701073663588199808167856082081960237878606607927161977902482961535435897093085821982976859033730 (-4876952865193850733139833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291074138308223840200368619837140836040600151768373564870691327672067387579269759028640293856330341907994709400356428636776877376975593127570403216821374626559783510369957846287996790672311655616214226714636037433425147553550641666778668853289090 (-487654424978065367162511/128650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3281950653607367130922415965173012623079433448521331021541977532470578962790556997435173854797234162692690128664843709069738762334169311315854717555531327237902090797187875934885960024523383844460296837979129172225571820285992703321114291072176257 (-4863025551274267780339833/1286500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290363135222386481908277036067699916879288210362398988149481862609854299877954336670141388800195903222955702048072656256428221731306667819773021337270219777047821135422449941674910075454212129598513010504016804906433287319654529315170646524403840 (-4875490693478005613689833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289877568327629604187279909080870263682315299567292263555860516730714410129852778959693433231450117250678430181858311103340365429724696378704218605599776795703066080062217438545733673343433355274144427995671543465951802032664864839064957620596864 (-4874771150870784828985497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291397537008218945079042234459317335088601759852570494137361080765987426440583833093559170618628868437193112848322309960748176750545832603883331308851434811445987305275736416067589603171662089953748683071634898404725825713341215915164354152190080 (-2438511734287987526864301/643250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291695253433874358776218745903840882333701061713704629887554363485340301943914936597950601473717378864360285102526942947196454007583420985708651074033288098252009107626495005534372560979572567532943027237068008999511139525195399143247425353945216 (-4877464593098220865435497/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291113755690850709419702803237946681883878451992677902592163171158982101204558186385835348291079360522537299913367541566056063168599721039005235621700331596272131172262956781347819685650207018032169622459409358759935973189245480247242531823562880 (-1219150738555538815787289/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3283156209779287159921708181190078206806756636377045791588313361838597468619456410554463322103209260030402914044309123513879536013662737497305552718910187648138659105947710133512069286990806068577548241449776642571607196451363933599184325636411655 (-4864811797900153719835497/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3291577000365415918205024075295702261947718899333590804110532629926204428387310425094920876746910836749322263360106073355383723254801929218719551815394827429909387587671907404987501666430479710201014892460536370396170676309476916110949384506462472 (-4877289350858006290639833/1286500000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤84) (j : Fin n) :
    Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough84 : ∀ j : Fin 20,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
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
  by_cases h84 : j.val<84
  · let offset : Fin 20 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough84 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 84 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291570540726433890228818245178584043098522829284694632117589267008413411119577700378000688069979884307981334342277224237149386936344454711875819768755986557965177478826629243691805194270045992461511767616303906010578907419359266373146912634065152 (-4877279713056978007094169/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290549266594016789831962648688521943626953633993282547360254030909016554760747997909631135103477776297271159825072081091924427260757282035257054628252810910737800431168867945241544919399079211121382460447153145923331848773297789850469372362903808 (-4875766485834382345039833/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290678980312281486392593478834652300144014779609538174682344616563043922289339579230036050100627641902069288343577865278930836034040623688601665041117914792768877275178275986254302244939460688030827774165541420132764200446877692553994830937477376 (-2437979286715232966764723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289877724609218285823211946124682158642069324103269324189997234427043564052019677783311239750584007294591171299161553499501987519565644390527371205334853527393490771231257997619928078026826722851384735502322673236448352544061785500701602946633984 (-2437385727240663950860387/643250000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 84 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3291349975311521547307702827385346200311417286943709253214439714095727797811406864708584485248311367979041143311319030395539334150238576423749325264350701073663588199808167856082081960237878606607927161977902482961535435897093085821982976859033730 (-4876952865193850733139833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291074138308223840200368619837140836040600151768373564870691327672067387579269759028640293856330341907994709400356428636776877376975593127570403216821374626559783510369957846287996790672311655616214226714636037433425147553550641666778668853289090 (-487654424978065367162511/128650000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 84 9 1 :=
  .split 0 true packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 84 9 1 :=
  .leaf (decodeClippedLeaf 16 3281950653607367130922415965173012623079433448521331021541977532470578962790556997435173854797234162692690128664843709069738762334169311315854717555531327237902090797187875934885960024523383844460296837979129172225571820285992703321114291072176257 (-4863025551274267780339833/1286500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 84 9 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 84 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290363135222386481908277036067699916879288210362398988149481862609854299877954336670141388800195903222955702048072656256428221731306667819773021337270219777047821135422449941674910075454212129598513010504016804906433287319654529315170646524403840 (-4875490693478005613689833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289877568327629604187279909080870263682315299567292263555860516730714410129852778959693433231450117250678430181858311103340365429724696378704218605599776795703066080062217438545733673343433355274144427995671543465951802032664864839064957620596864 (-4874771150870784828985497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291397537008218945079042234459317335088601759852570494137361080765987426440583833093559170618628868437193112848322309960748176750545832603883331308851434811445987305275736416067589603171662089953748683071634898404725825713341215915164354152190080 (-2438511734287987526864301/643250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 84 9 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3291695253433874358776218745903840882333701061713704629887554363485340301943914936597950601473717378864360285102526942947196454007583420985708651074033288098252009107626495005534372560979572567532943027237068008999511139525195399143247425353945216 (-4877464593098220865435497/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291113755690850709419702803237946681883878451992677902592163171158982101204558186385835348291079360522537299913367541566056063168599721039005235621700331596272131172262956781347819685650207018032169622459409358759935973189245480247242531823562880 (-1219150738555538815787289/321625000000000000000000:ℚ) true))

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 84 9 1 :=
  .split 2 false packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 84 9 1 :=
  .leaf (decodeClippedLeaf 16 3283156209779287159921708181190078206806756636377045791588313361838597468619456410554463322103209260030402914044309123513879536013662737497305552718910187648138659105947710133512069286990806068577548241449776642571607196451363933599184325636411655 (-4864811797900153719835497/1286500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 84 9 1 :=
  .split 1 true packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 84 9 1 :=
  .split 0 false packedTree4_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 84 9 1 :=
  .leaf (decodeClippedLeaf 16 3291577000365415918205024075295702261947718899333590804110532629926204428387310425094920876746910836749322263360106073355383723254801929218719551815394827429909387587671907404987501666430479710201014892460536370396170676309476916110949384506462472 (-4877289350858006290639833/1286500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 84 9 1 :=
  .split 2 true packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree12_packet2 from rfl]
  exact packedTree12OK_packet2

private theorem numeric310Signed330BoxG11S2Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (249/80:ℚ) (499/160:ℚ) (499/339:ℚ) supportGrid310SharedP499D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP499D160N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG11S2Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet0 : Array ℕ := #[924296476726994039381033643110663962114829856602074027378293061168047597417235581609354187876613173397213005926853015181918187554105416721366225955099679918773845430750894040434569761425898270932480697918872583003057337568468603012802233202931253309667893687412576209996777636012309125998360562226292274088108569579714719014158325329982935686677330833345828871128687590131770658647224411333302572835664210898302725,
  381813101731333775672361139957382743484602236796128127288760592843036552509532350891308921882131607964648343760342999472891283262209981908518137718154487575392225368588631918605467152571624725860114639042746138771795185602769327850241898922424581582162518137808337038835731941338056461181736102683481666724619763301481469945440805364650117272880065696065688147708300775271622048048314509799744035743557979200838388,
  389136480626532509655353118193568646495592857833767725110341593783797765249659508504122830808950167550032508027048894476486123394128646952957406039766404922167477327155629459556907965766068313482860588369508790083494628406244689335398452162983976790222773323350551283694301094617606485397989739827866571569098523505446566871116054121017074875494050214734506134477255681811190238013238295748350662359878059848533660,
  355484914250110584205043120251140308681386397965052243938937659494633716039263496431028091801618412206237165981845450208848008367935075022271273135873309113340285329391638352418599508417480661525169166994414225481656060333487881651615605140664621497345398308612467908950678685677710175823164514844052661667911472132556957286058721846582523491509005510212597446271741072630874968364096787866221810539605307075937273,
  402405088878117538254373613408029975837587433155376874308037597802026495035738353541092914083834966459724192688744190268388916726127924460551880727226674340353548131125205051396916998374502941989699062672887033948216199459454890430015576976627528582664446386831295249115219971529875664322795100289634990232144005730856986539531951741954851034594352926221260002197552350624163091291723672826755551714581978766390313,
  913477882824073116289161811332609096039362832959471344931997734515884189735373674076146026742190925454210017564197397454631006900134896554480189244620912221896987742659306169827266302137189503004415892678573284259880647116210026988439720493807508133380765438200507576987987070784083036277039219179317719084560389694421680771539359549139152740315530988075983391734552017378788284166841725486581841206103992787163142,
  4793848494921639115534270343262481874069940903817347350380337254301687726565628939914534242584166799267310197923557452114585658069541574108287811360677662144745820305968928828204984415231856199688932134984358346299356206047143910627635773834604660949996066132197855245232703563814254357123712538576358333239132344203936301378289451952718149826330935190585154895685433985248180700039460529]

private def model_packet0 : ClippedChartReplay 128 111 7 1 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(173501/50000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(2761817/100000000:ℚ),(86669/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(1552957/100000000:ℚ),(2761817/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(86669/25000000:ℚ),(2761817/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4969844993951/5000000000000:ℚ),(2759239/100000000:ℚ),(2759239/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(1554409/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 111 7 1 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390167552889114155645798195557918987943597711915613786664290561689927464220438813877126620132232762348413367807057600638431194207320323637155137618118503395411537181011016497165308222569081645822371317005967419069093691334959497816895904645157120 (-5114159469967888585428083/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389478481319497371580757553420973019663315203855793897732044396162564243033901197460054609248237455117304925628578966404831471455226883719068986270081852948667223271807342516325182416851144203118247507479084841879256618363600217528266141409775872 (-1022623992855163055839787/261950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389647838467320031314625351308568510446303080954295583994645903065289854594453487966242414168194678067021841856289705440297487865847918881784860793553251356285146437206391886472027001776547171846340232186647841332973822783030159863976356013183232 (-10226750995882700843730213/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388908756789457497107491132227105422934270291955398837565004381953622880323164132388343579487921226001470044223902449083651127716818733995207997052879861301991075261963064105219275973667496983874774808642698809684813214294393518359415096224813312 (-2556130338039148057448991/654875000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389247523178965140935829861047566793718369537935061524375630214105126013532038048731574827438961990878698509293441358114445317687385933740735163967952175867471145978900121539434311584375888437940558965113866797713793359050436568053393705099743360 (-204510865057265743227/52390000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388753959876274864581980879440591450140572869482227599844070254557658376093614491294897052993157714966554056267896716048492747590904739406877939289800787447850621782256509829111645006652934421225238293319415716300004547337220300774068108807192704 (-10224054142346024921771917/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388614817168851836278618022270392156420117662265417074356083391855741276583666400475959118425046985299667027909537013884561676898630801822226021188826031970972075029249732751505058528510732891513906869228384997351303708733522529965705658713604224 (-10223634419455899749278083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388302332133104728350927156219445250964269070037488476856466938133780106850907217371181722703603083636406367813020376450229143611750083996567576228258190233212509005995440586621537992506776173684107240692079439137416457851044968062497422580867200 (-51113458193759340003/13097500000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3381496998277997685303324743897526516351490456700770533625709047193217171360954989235382723262744362788428883464238741264094273819147933083554138477516080133969842970582875436898779968627880917265789830884520021024875449939601749430480707264483586 (-102021594777798098223/26195000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3388197050436472606592713281580145247106991245474112883904154436866462362871894865266896558190817567839674595983158613232345105131845029740342047539581932541157251824486294054957217091167692590682071073671251123740471864408871860978192533417476226 (-10222373990125459087078083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388197050436472606590891453695103401407716551803706741148019246811048548136199971866636833917272026685338224862212410069703708752828850745614715608222143094520774108424011859103314819293866808069075943209909817416078255832669287026341397926629504 (-10222373788939493947979949/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390109311950551722083175195310597323022040430583881855174826499181282644601867143107339142349305544155135634820465458864780018799672998862237300070597450011386793534642902425476854503534085015629276557695780553094324333265649663418143390198755458 (-10228143173529972290428083/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3388010241844626318288031147327714043502977069043870910968342508218724654158147821836593803388506272469294628861643620622934836097154580438900442995506540346912419472340195518793508862013152460409069541152065116705734341568310090720700141583720578 (-10221810395647224109225953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388010293938489075164165610747417890990839595073415850572416232017811603520565729707158220644622134300450615428626011611963556361965406732108015716822179594865056938345811953885331180104781068258318373474353194559459300674138184630146327810670720 (-10221810524890265980675953/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390029217636563256582523002039345919799828584980620284657338753882294696027786529579077660240615079172830867284745094541445186663252309524508291194064254651284858616409615546888412010555290319366468099447704649704956072524067662827425695747313794 (-10227901739328281871174047/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377959251964315057212647940918418029231719043918189771499701243444962752352596770979393887113466749418716879702866093008387197353836234847061116116549642596024665180646819574867810131663995911705091699372135688499207024924218942328744774633267330 (-10191485997737527753825953/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3389783516932870923184307863368873101884469631209616333702896406026838598038806322381808270036883224570097230597596101814235187954223441209756537724233666431075228109577479265525059188969296418717280677431349757995054589902181163620207731006017798 (-2045432077960945569/523900000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤111) (j : Fin n) :
    Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough111 : ∀ j : Fin 47,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h111 : j.val<111
  · let offset : Fin 47 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough111 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 111 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390167552889114155645798195557918987943597711915613786664290561689927464220438813877126620132232762348413367807057600638431194207320323637155137618118503395411537181011016497165308222569081645822371317005967419069093691334959497816895904645157120 (-5114159469967888585428083/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389478481319497371580757553420973019663315203855793897732044396162564243033901197460054609248237455117304925628578966404831471455226883719068986270081852948667223271807342516325182416851144203118247507479084841879256618363600217528266141409775872 (-1022623992855163055839787/261950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389647838467320031314625351308568510446303080954295583994645903065289854594453487966242414168194678067021841856289705440297487865847918881784860793553251356285146437206391886472027001776547171846340232186647841332973822783030159863976356013183232 (-10226750995882700843730213/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388908756789457497107491132227105422934270291955398837565004381953622880323164132388343579487921226001470044223902449083651127716818733995207997052879861301991075261963064105219275973667496983874774808642698809684813214294393518359415096224813312 (-2556130338039148057448991/654875000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 111 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389247523178965140935829861047566793718369537935061524375630214105126013532038048731574827438961990878698509293441358114445317687385933740735163967952175867471145978900121539434311584375888437940558965113866797713793359050436568053393705099743360 (-204510865057265743227/52390000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388753959876274864581980879440591450140572869482227599844070254557658376093614491294897052993157714966554056267896716048492747590904739406877939289800787447850621782256509829111645006652934421225238293319415716300004547337220300774068108807192704 (-10224054142346024921771917/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388614817168851836278618022270392156420117662265417074356083391855741276583666400475959118425046985299667027909537013884561676898630801822226021188826031970972075029249732751505058528510732891513906869228384997351303708733522529965705658713604224 (-10223634419455899749278083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388302332133104728350927156219445250964269070037488476856466938133780106850907217371181722703603083636406367813020376450229143611750083996567576228258190233212509005995440586621537992506776173684107240692079439137416457851044968062497422580867200 (-51113458193759340003/13097500000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 111 7 1 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 111 7 1 :=
  .leaf (decodeClippedLeaf 16 3381496998277997685303324743897526516351490456700770533625709047193217171360954989235382723262744362788428883464238741264094273819147933083554138477516080133969842970582875436898779968627880917265789830884520021024875449939601749430480707264483586 (-102021594777798098223/26195000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 111 7 1 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 111 7 1 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3388197050436472606592713281580145247106991245474112883904154436866462362871894865266896558190817567839674595983158613232345105131845029740342047539581932541157251824486294054957217091167692590682071073671251123740471864408871860978192533417476226 (-10222373990125459087078083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388197050436472606590891453695103401407716551803706741148019246811048548136199971866636833917272026685338224862212410069703708752828850745614715608222143094520774108424011859103314819293866808069075943209909817416078255832669287026341397926629504 (-10222373788939493947979949/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390109311950551722083175195310597323022040430583881855174826499181282644601867143107339142349305544155135634820465458864780018799672998862237300070597450011386793534642902425476854503534085015629276557695780553094324333265649663418143390198755458 (-10228143173529972290428083/2619500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 111 7 1 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3388010241844626318288031147327714043502977069043870910968342508218724654158147821836593803388506272469294628861643620622934836097154580438900442995506540346912419472340195518793508862013152460409069541152065116705734341568310090720700141583720578 (-10221810395647224109225953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388010293938489075164165610747417890990839595073415850572416232017811603520565729707158220644622134300450615428626011611963556361965406732108015716822179594865056938345811953885331180104781068258318373474353194559459300674138184630146327810670720 (-10221810524890265980675953/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390029217636563256582523002039345919799828584980620284657338753882294696027786529579077660240615079172830867284745094541445186663252309524508291194064254651284858616409615546888412010555290319366468099447704649704956072524067662827425695747313794 (-10227901739328281871174047/2619500000000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 111 7 1 :=
  .split 2 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 111 7 1 :=
  .leaf (decodeClippedLeaf 16 3377959251964315057212647940918418029231719043918189771499701243444962752352596770979393887113466749418716879702866093008387197353836234847061116116549642596024665180646819574867810131663995911705091699372135688499207024924218942328744774633267330 (-10191485997737527753825953/2619500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 111 7 1 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 111 7 1 :=
  .split 0 true packedTree4_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 111 7 1 :=
  .leaf (decodeClippedLeaf 16 3389783516932870923184307863368873101884469631209616333702896406026838598038806322381808270036883224570097230597596101814235187954223441209756537724233666431075228109577479265525059188969296418717280677431349757995054589902181163620207731006017798 (-2045432077960945569/523900000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 111 7 1 :=
  .split 2 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Signed330BoxG11S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG11S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S11Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114042283633, 10114042283636), (10228489423879, 10228489423882), (10343339727117, 10343339727120),
  (10458591519709, 10458591519712), (10574243147615, 10574243147618), (10690292976015, 10690292976018), (10806739388944, 10806739388947),
  (10923580788939, 10923580788942), (11040815596690, 11040815596693), (11158442250702, 11158442250705), (11276459206968, 11276459206971),
  (11394864938647, 11394864938650), (11513657935753, 11513657935756), (11632836704849, 11632836704852), (11752399768753, 11752399768756),
  (11872345666245, 11872345666248), (11992672951786, 11992672951789), (12113380195244, 12113380195247), (12234465981622, 12234465981625),
  (12355928910800, 12355928910803), (12477767597277, 12477767597280), (12599980669918, 12599980669921), (12722566771715, 12722566771718),
  (12845524559547, 12845524559550), (12968852703946, 12968852703949), (13092549888872, 13092549888875), (13216614811487, 13216614811490),
  (13341046181945, 13341046181948), (13465842723172, 13465842723175), (13591003170664, 13591003170667), (13716526272284, 13716526272287),
  (13842410788060, 13842410788063), (13968655489996, 13968655489999), (14095259161883, 14095259161886), (14222220599106, 14222220599109),
  (14349538608475, 14349538608478), (14477212008035, 14477212008038), (14605239626902, 14605239626905), (14733620305090, 14733620305093),
  (14862352893343, 14862352893346), (14991436252975, 14991436252978), (15120869255708, 15120869255711), (15250650783520, 15250650783523),
  (15380779728490, 15380779728493), (15511254992647, 15511254992650), (15642075487826, 15642075487829), (15773240135523, 15773240135526),
  (15904747866757, 15904747866760), (16036597621927, 16036597621930), (16168788350684, 16168788350687), (16301319011792, 16301319011795),
  (16434188573003, 16434188573006), (16567396010927, 16567396010930), (16700940310911, 16700940310914), (16834820466911, 16834820466914),
  (16969035481378, 16969035481381), (17103584365139, 17103584365142), (17238466137277, 17238466137280), (17373679825025, 17373679825028),
  (17509224463652, 17509224463655), (17645099096351, 17645099096354), (17781302774138, 17781302774141), (17917834555744, 17917834555747),
  (18054693507512, 18054693507515), (18191878703296, 18191878703299), (18329389224364, 18329389224367), (18467224159298, 18467224159301),
  (18605382603902, 18605382603905), (18743863661103, 18743863661106), (18882666440863, 18882666440866), (19021790060090, 19021790060093),
  (19161233642542, 19161233642545), (19300996318748, 19300996318751), (19441077225917, 19441077225920), (19581475507856, 19581475507859),
  (19722190314887, 19722190314890), (19863220803766, 19863220803769), (20004566137600, 20004566137603), (20146225485773, 20146225485776),
  (20288198023867, 20288198023870), (20430482933585, 20430482933588), (20573079402679, 20573079402682), (20715986624873, 20715986624876),
  (20859203799794, 20859203799797), (21002730132902, 21002730132905), (21146564835414, 21146564835417), (21290707124245, 21290707124248),
  (21435156221932, 21435156221935), (21579911356573, 21579911356576), (21724971761759, 21724971761762), (21870336676511, 21870336676514),
  (22016005345219, 22016005345222), (22161977017574, 22161977017577), (22308250948514, 22308250948517), (22454826398157, 22454826398160),
  (22601702631748, 22601702631751), (22748878919597, 22748878919600), (22896354537023, 22896354537026), (23044128764297, 23044128764300),
  (23192200886587, 23192200886590), (23340570193903, 23340570193906), (23489235981043, 23489235981046), (23638197547541, 23638197547544),
  (23787454197615, 23787454197618), (23937005240111, 23937005240114), (24086849988461, 24086849988464), (24236987760624, 24236987760627),
  (24387417879045, 24387417879048), (24538139670600, 24538139670603), (24689152466552, 24689152466555), (24840455602504, 24840455602507),
  (24992048418352, 24992048418355), (25143930258240, 25143930258243), (25296100470513, 25296100470516), (25448558407677, 25448558407680),
  (25601303426351, 25601303426354), (25754334887226, 25754334887229), (25907652155025, 25907652155028), (26061254598457, 26061254598460),
  (26215141590178, 26215141590181), (26369312506752, 26369312506755), (26523766728608, 26523766728611), (26678503640003, 26678503640006),
  (26833522628982, 26833522628985), (26988823087341, 26988823087344), (27144404410585, 27144404410588), (27300265997900, 27300265997903),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51D16N128[i.val]!⟩

private theorem supportGridValid310SharedP51D16N128 : supportGrid310SharedP51D16N128.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[918567108345404905177556795335714181664702652302188053595867839020485697971681075532199323597545585116634377130241019066082529589336914328257621236243439612961339490052993970641855924428595456745127281953768774179477665056634144733487473739417658237753748591131488140550722267750682148185805143433509344710015831182867707808026578076500048663033459762311930311427673410731187964790684346313478375486835687666395164,
  878503638811756699802226019078526899494053679100756181205611883052108629900856794969803317751763490643030619453324639784192092836147504418524718280788203170934986561276404363749411855486738576362089290184865802882220895749446169487646560489321505783838463819929814318378541740742728257856019873858906693963398163254912916652896174493183767183855849874931814014136332683258216670873459696377281402580589089137737315,
  980886532390392105079531987162022236979063572930839254447262739688616709332097735386649547175885589455763175616825248982824966623971656586764279678990773584387198797667931717561038607436872463320996403313616802945578669948023564761108492403587739117001115158392556260350368528351046067211922616429208785647794715974127748821858190127144937432926267671703981343668047948372042634380926330213255948397547098167057239,
  918937841203869686135381900670916900347015217452484994520139027899751350766503594881198015755203293034846508213895936402181693415495072450829599848286667074338453886351757548254396330050637259274099998709526407117667342092231464217459582719056849077219405090163738894436185838665971177077670474606966848341157385905266775760916550974658973840954836406299838153755071059654280367541165379095433145578199488491225831,
  911934761050227218640051289660167137335216350660688089863413789250970284858289372984754744337974558640460835596369724925669376970379976907981745171327603997058655186060503153579810080105379249353792418295367625388512112342206303065383837456813707925246549368674178557049765402463772344640695393866619427602324000568648780456973805394602020670102759730332705297730495052134681615282415306093437873350307710599598379,
  870727305198546728544611519306002963173779789814564226368654601951169181383569870457597408874411570280808591664663155889810338375044771927096363574156779643937401639737734646245131129249491004875714024953986547738324998815985076489447959862597223508180624126739798488146578352533641313388143170701653397867281062190528024393321498638839006300101694994560872769968142672566654114033109612098656691979447438705658565,
  887132155150729050796201192119006530817742237240121068490253877993676799281185863759151055439465585136918844050570479669479977467050720260316754701551243540641046708114199486700647224096750685192107566535825607448146950865776866222214954644231986396904996992416751731279049762564096646197736593484982893721649031170206487619871388718173789208043292526579320321990124021190599008579424895566204279465636233712426719,
  3664552625382501964942747076068963053377274224449305515583795151081991865752361945730861126220585874518443386427807136631717198635560187911412297485528552847401494776056674232396438]

private def model_packet1 : ClippedChartReplay 128 119 13 1 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(336773/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(18571/25000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996718883403/10000000000000:ℚ),(599263/100000000:ℚ),(336739/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499179720107/2500000000000:ℚ),(599263/100000000:ℚ),(18569/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993438477153/10000000000000:ℚ),(299601/50000000:ℚ),(299601/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(2706829/100000000:ℚ),(67293/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(67293/20000000:ℚ),(2706829/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(336773/100000000:ℚ),(1521801/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(1520413/100000000:ℚ),(2706829/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(1521801/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9940806454709/10000000000000:ℚ),(2704361/100000000:ℚ),(2704361/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(2706829/100000000:ℚ),(1520413/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000589/10000000000000:ℚ),(1521801/100000000:ℚ),(1521801/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 119 13 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411189484219091381042629974059984835667797332080216872389120539367426145606064217225829828467286681543859257699332888723750148139557103033892437449234676613776742935123259508456693014841689656138317305578344689525179894225407875939709581126775040 (-6199405241464107355866837/1577900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3408823485160399743991573511860081981954202249403334025102110602619484797655746191080739832465938884202621560690235904596365755016656810857595943530180794840819432625351634675902495784898525073017547808290436359078844377843651427406143343029321857 (-30975526780553611605223557/7889500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3408586874835758020642852560305840376007395854357405287711795827891353465135881848502198784563102204240288318933236787469630306370789721286641836979768833235028973689518466029714581309037503931375669516991282362508106863454986035696793645461819520 (-15486688330344961416615327/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411458679254887555704046485621341470363805417504434869698757249201635973511245747711367111505435200608311647859248804333703458365080972450461230188120534497996058573747968574079125091279106952664602597598498156281039425941070879991609369720762628 (-30999472676667264563831679/7889500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3411057348136208823804788134732642880927649764427627631296198982719154112314760490317900223606227660238450144096700387995914295290338998478435997778588345173568886001902719770252209448136820966572149764015624538035883458979056823745757951218135296 (-3099582524814966239377279/788950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411138354092795542695706400407528606112094483240245867486392404058566157689281940059181593110247659161849497230617217552097880547297576472562501846232162725657693101351478338032451797601386689968471247830818564173544814751526584305039133777309952 (-6199312338429086070756837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410509086277623961902727933061777539356422630840621427123450864634296655962390245874799108647383280821306789112095381974652336876371762868312150045230365528847790922062663127534289275370638507940421496804641893801350576847081233379298733090648320 (-3099084366650292789242279/788950000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409946159996673270282426723419862748782798285593885738189735300397594395672336737738454318759466136988978643158939690051893116789679787965082042694546392832000274199229180865895909848231136224005463747873558546010908157570321049614631080527847554 (-6197145699247568175696837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409530034220971164603825353977186167454005780734473986218036414503522222548518672606440295925112321510609006638862480086572915099019692985581030412718036433761823695640038607160666955240857835720623698649252727544802335991644632140110327742898306 (-3098194666703088518172279/788950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409715644653974229406298997220870229992065903819998599930905802737310083059748156508433104345900542165304266442234977978258953003381094388253841355279988519055896995524394184898197111225857583745632444978915626875787207027660105399277701954162818 (-3098363336551232782332279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409400476784295119390983545340618444787164848086786281572774613234220060605754814900806728876259981410295720070517466927071092781977555275243239473303119474588145086662503270465332775387224706737100378372731573339374575278618501346397982112370818 (-6196153898782269668766837/1577900000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3395818174182352362084287941090449136554459268162762574808328805866396244559063020095636486944494100174780998690940309177019524469735807885316206185930951689282001478298741514531938946238574978912124979475031988920123126507175265529554340224938247 (-6171469895282953932036837/1577900000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410828109093147027974287644663609613726858848749903070555583985681903701697638505422369602619439458794705368160796624403549762879392061274004888821135226245649349620205696858122480202632962606175830802016984300098047223173709593598249359608885376 (-6198748500618296930826837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410450636963610710193925916736454487896183953852364688040616134224674091474134989394061163544136378989031698543206568946100126609452173074170346080373745426265819412059064044691736254410121749207074654586326646712519892344114807446066293510074496 (-6198062507252324296266837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409947592577899209341027770117786493043987067886339939683985846625048147979812369871082742135425197980013128653351884897786268705438835663311364203581964431081259658122786241257500547717823800737421597591285298710070052069256127016556096046100608 (-7746435367002917566391049/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409534852903276465628455532171923532737577966750233274870220664583270310964198532906344471464869829475082538149186079724148833143465829400064490058557630544323106234973709660826496349479219269736148850118689184135157753204042161946513614367465602 (-30981991954040921164725591/7889500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410301023389773611779694626380039211907630262140371962402895714186660092805608334740008834943606844503515365395713693110307045093759233483612423755866860041565394113146699642692264269335342493433574266049034289267740111871378913974006329008746624 (-6197790630657833051646837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409977963299886689093344038962726785199331045684838285947724037990988454439590867290577724727411318017587162684411537742726137721929497003138012479641720767158590351897612443146250979869223511193581240976667091370008563454035954913037899689324672 (-6197203531001551843866837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409715644653974229406298997220870229992065903819998600216058341338697284224821381864687253046119376382764727720913983885036280380222057775230255010050683129480516006965840109122646561222945743407866208144610194418889102640509974747373015836438656 (-7745908636370012534778549/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409419126387161862116450964204511811638491908570997405750412387995856935935467107963477693644852020218971786548324371570679208021941890888711842947846701780101275256146508739044456025669992759998712863499024821165694118377671405526614760582115456 (-30980939626980761213625591/7889500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3396464085986674604103089731876821660461014426843407825690258516189438590213894419483095063831943049748512190042893844365441445990595136327298967285118517452559043086267566007313115642131515334307161227774392069802350391375087349782442434281845003 (-3086321873878758763932279/788950000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3411384211078076785686131497754260997137282259678469558516815127165102549577193528293532355203088123367103706854398695622035653487921108389716232413983933912263658064868774945422112883127046357379751180961489218788509909828761916884169967532224780 (-30998795690271175506251637/7889500000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤119) (j : Fin n) :
    Fin 119 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough119 : ∀ j : Fin 55,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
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
  by_cases h119 : j.val<119
  · let offset : Fin 55 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough119 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 119 13 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3411189484219091381042629974059984835667797332080216872389120539367426145606064217225829828467286681543859257699332888723750148139557103033892437449234676613776742935123259508456693014841689656138317305578344689525179894225407875939709581126775040 (-6199405241464107355866837/1577900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3408823485160399743991573511860081981954202249403334025102110602619484797655746191080739832465938884202621560690235904596365755016656810857595943530180794840819432625351634675902495784898525073017547808290436359078844377843651427406143343029321857 (-30975526780553611605223557/7889500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3408586874835758020642852560305840376007395854357405287711795827891353465135881848502198784563102204240288318933236787469630306370789721286641836979768833235028973689518466029714581309037503931375669516991282362508106863454986035696793645461819520 (-15486688330344961416615327/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411458679254887555704046485621341470363805417504434869698757249201635973511245747711367111505435200608311647859248804333703458365080972450461230188120534497996058573747968574079125091279106952664602597598498156281039425941070879991609369720762628 (-30999472676667264563831679/7889500000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 119 13 1 :=
  .leaf (decodeClippedLeaf 16 3411057348136208823804788134732642880927649764427627631296198982719154112314760490317900223606227660238450144096700387995914295290338998478435997778588345173568886001902719770252209448136820966572149764015624538035883458979056823745757951218135296 (-3099582524814966239377279/788950000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 119 13 1 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 119 13 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3411138354092795542695706400407528606112094483240245867486392404058566157689281940059181593110247659161849497230617217552097880547297576472562501846232162725657693101351478338032451797601386689968471247830818564173544814751526584305039133777309952 (-6199312338429086070756837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410509086277623961902727933061777539356422630840621427123450864634296655962390245874799108647383280821306789112095381974652336876371762868312150045230365528847790922062663127534289275370638507940421496804641893801350576847081233379298733090648320 (-3099084366650292789242279/788950000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 119 13 1 :=
  .split 2 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 119 13 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409946159996673270282426723419862748782798285593885738189735300397594395672336737738454318759466136988978643158939690051893116789679787965082042694546392832000274199229180865895909848231136224005463747873558546010908157570321049614631080527847554 (-6197145699247568175696837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409530034220971164603825353977186167454005780734473986218036414503522222548518672606440295925112321510609006638862480086572915099019692985581030412718036433761823695640038607160666955240857835720623698649252727544802335991644632140110327742898306 (-3098194666703088518172279/788950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409715644653974229406298997220870229992065903819998599930905802737310083059748156508433104345900542165304266442234977978258953003381094388253841355279988519055896995524394184898197111225857583745632444978915626875787207027660105399277701954162818 (-3098363336551232782332279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409400476784295119390983545340618444787164848086786281572774613234220060605754814900806728876259981410295720070517466927071092781977555275243239473303119474588145086662503270465332775387224706737100378372731573339374575278618501346397982112370818 (-6196153898782269668766837/1577900000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 119 13 1 :=
  .split 0 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 119 13 1 :=
  .leaf (decodeClippedLeaf 16 3395818174182352362084287941090449136554459268162762574808328805866396244559063020095636486944494100174780998690940309177019524469735807885316206185930951689282001478298741514531938946238574978912124979475031988920123126507175265529554340224938247 (-6171469895282953932036837/1577900000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 119 13 1 :=
  .split 1 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 119 13 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410828109093147027974287644663609613726858848749903070555583985681903701697638505422369602619439458794705368160796624403549762879392061274004888821135226245649349620205696858122480202632962606175830802016984300098047223173709593598249359608885376 (-6198748500618296930826837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410450636963610710193925916736454487896183953852364688040616134224674091474134989394061163544136378989031698543206568946100126609452173074170346080373745426265819412059064044691736254410121749207074654586326646712519892344114807446066293510074496 (-6198062507252324296266837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409947592577899209341027770117786493043987067886339939683985846625048147979812369871082742135425197980013128653351884897786268705438835663311364203581964431081259658122786241257500547717823800737421597591285298710070052069256127016556096046100608 (-7746435367002917566391049/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409534852903276465628455532171923532737577966750233274870220664583270310964198532906344471464869829475082538149186079724148833143465829400064490058557630544323106234973709660826496349479219269736148850118689184135157753204042161946513614367465602 (-30981991954040921164725591/7889500000000000000000000:ℚ) true)))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 119 13 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410301023389773611779694626380039211907630262140371962402895714186660092805608334740008834943606844503515365395713693110307045093759233483612423755866860041565394113146699642692264269335342493433574266049034289267740111871378913974006329008746624 (-6197790630657833051646837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409977963299886689093344038962726785199331045684838285947724037990988454439590867290577724727411318017587162684411537742726137721929497003138012479641720767158590351897612443146250979869223511193581240976667091370008563454035954913037899689324672 (-6197203531001551843866837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409715644653974229406298997220870229992065903819998600216058341338697284224821381864687253046119376382764727720913983885036280380222057775230255010050683129480516006965840109122646561222945743407866208144610194418889102640509974747373015836438656 (-7745908636370012534778549/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409419126387161862116450964204511811638491908570997405750412387995856935935467107963477693644852020218971786548324371570679208021941890888711842947846701780101275256146508739044456025669992759998712863499024821165694118377671405526614760582115456 (-30980939626980761213625591/7889500000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 119 13 1 :=
  .split 2 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 119 13 1 :=
  .leaf (decodeClippedLeaf 16 3396464085986674604103089731876821660461014426843407825690258516189438590213894419483095063831943049748512190042893844365441445990595136327298967285118517452559043086267566007313115642131515334307161227774392069802350391375087349782442434281845003 (-3086321873878758763932279/788950000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 119 13 1 :=
  .split 1 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK : packedTree13.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14 : ClippedChartTree 119 13 1 :=
  .split 0 false packedTree8_packet1 packedTree13

private theorem packedTree14OK : packedTree14.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 119 13 1 :=
  .leaf (decodeClippedLeaf 16 3411384211078076785686131497754260997137282259678469558516815127165102549577193528293532355203088123367103706854398695622035653487921108389716232413983933912263658064868774945422112883127046357379751180961489218788509909828761916884169967532224780 (-30998795690271175506251637/7889500000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 119 13 1 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree16 from rfl]
  exact packedTree16OK

private theorem numeric310Signed330BoxG11S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG11S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S11Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S13Grouped4Support16⟩

#print axioms solution
