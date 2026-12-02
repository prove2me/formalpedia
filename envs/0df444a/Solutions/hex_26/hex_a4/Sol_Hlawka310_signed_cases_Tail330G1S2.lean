-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:16:32.861201+00:00
-- url     : https://prove2.me/submissions/1fc48fb1-858b-4d08-8d08-6d8bfec9b6c1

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

private def gridExponents310SharedP12601D4000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114665625749, 10114665625752), (10229745385610, 10229745385613), (10345237572372, 10345237572375),
  (10461140498868, 10461140498871), (10577452497581, 10577452497584), (10694171920277, 10694171920280), (10811297137633, 10811297137636),
  (10928826538883, 10928826538886), (11046758531475, 11046758531478), (11165091540729, 11165091540732), (11283824009510, 11283824009513),
  (11402954397907, 11402954397910), (11522481182922, 11522481182925), (11642402858162, 11642402858165), (11762717933547, 11762717933550),
  (11883424935017, 11883424935020), (12004522404250, 12004522404253), (12126008898385, 12126008898388), (12247882989757, 12247882989760),
  (12370143265632, 12370143265635), (12492788327951, 12492788327954), (12615816793079, 12615816793082), (12739227291563, 12739227291566),
  (12863018467892, 12863018467895), (12987188980266, 12987188980269), (13111737500365, 13111737500368), (13236662713130, 13236662713133),
  (13361963316545, 13361963316548), (13487638021423, 13487638021426), (13613685551201, 13613685551204), (13740104641737, 13740104641740),
  (13866894041108, 13866894041111), (13994052509421, 13994052509424), (14121578818621, 14121578818624), (14249471752306, 14249471752309),
  (14377730105543, 14377730105546), (14506352684696, 14506352684699), (14635338307246, 14635338307249), (14764685801626, 14764685801629),
  (14894394007050, 14894394007053), (15024461773354, 15024461773357), (15154887960836, 15154887960839), (15285671440096, 15285671440099),
  (15416811091888, 15416811091891), (15548305806967, 15548305806970), (15680154485943, 15680154485946), (15812356039138, 15812356039141),
  (15944909386444, 15944909386447), (16077813457186, 16077813457189), (16211067189985, 16211067189988), (16344669532628, 16344669532631),
  (16478619441937, 16478619441940), (16612915883639, 16612915883642), (16747557832247, 16747557832250), (16882544270930, 16882544270933),
  (17017874191399, 17017874191402), (17153546593787, 17153546593790), (17289560486533, 17289560486536), (17425914886268, 17425914886271),
  (17562608817708, 17562608817711), (17699641313537, 17699641313540), (17837011414310, 17837011414313), (17974718168339, 17974718168342),
  (18112760631594, 18112760631597), (18251137867602, 18251137867605), (18389848947347, 18389848947350), (18528892949172, 18528892949175),
  (18668268958684, 18668268958687), (18807976068659, 18807976068662), (18948013378949, 18948013378952), (19088379996395, 19088379996398),
  (19229075034734, 19229075034737), (19370097614512, 19370097614515), (19511446863000, 19511446863003), (19653121914108, 19653121914111),
  (19795121908303, 19795121908306), (19937445992524, 19937445992527), (20080093320109, 20080093320112), (20223063050709, 20223063050712),
  (20366354350212, 20366354350215), (20509966390673, 20509966390676), (20653898350230, 20653898350233), (20798149413036, 20798149413039),
  (20942718769188, 20942718769191), (21087605614650, 21087605614653), (21232809151189, 21232809151192), (21378328586302, 21378328586305),
  (21524163133151, 21524163133154), (21670312010496, 21670312010499), (21816774442627, 21816774442630), (21963549659305, 21963549659308),
  (22110636895692, 22110636895695), (22258035392293, 22258035392296), (22405744394895, 22405744394898), (22553763154503, 22553763154506),
  (22702090927285, 22702090927288), (22850726974511, 22850726974514), (22999670562493, 22999670562496), (23148920962536, 23148920962539),
  (23298477450873, 23298477450876), (23448339308618, 23448339308621), (23598505821706, 23598505821709), (23748976280844, 23748976280847),
  (23899749981455, 23899749981458), (24050826223630, 24050826223633), (24202204312075, 24202204312078), (24353883556061, 24353883556064),
  (24505863269375, 24505863269378), (24658142770273, 24658142770276), (24810721381429, 24810721381432), (24963598429890, 24963598429893),
  (25116773247029, 25116773247032), (25270245168501, 25270245168504), (25424013534195, 25424013534198), (25578077688191, 25578077688194),
  (25732436978715, 25732436978718), (25887090758101, 25887090758104), (26042038382740, 26042038382743), (26197279213046, 26197279213049),
  (26352812613409, 26352812613412), (26508637952158, 26508637952161), (26664754601520, 26664754601523), (26821161937578, 26821161937581),
  (26977859340237, 26977859340240), (27134846193180, 27134846193183), (27292121883833, 27292121883836), (27449685803328, 27449685803331),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP12601D4000N128[i.val]!⟩

private theorem supportGridValid310SharedP12601D4000N128 : supportGrid310SharedP12601D4000N128.Valid (12601/8601:ℚ) (12601/8601:ℚ) := by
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

private def supportWords : Array ℕ := #[974372927324094105401443682014516079227193658012561113103796216270910313185218129267846312046280916429318429288858653998324402683353614264388993911082851885379439190009797979555504684083496232907133428071586311320134290490955622029988778494418079720947421965426185727446133646827870188442639462862474939319704597017435875325398575257430126584577340399430435245211253950333121474534648758506268881206569083973743888,
  436571803193978929830988900518536355838691268989638515538208164988787688865006282979318344044835550549371266912455702027446549921387705243075494276489435364525769637444083054103058768833719347277387241583624945711142382619283797019569056066824437923384677580898721253851133922044305865576384719182034079323552741716865130403082178472215802412198333804604683203724386315752389407069136691492777778778067688976963801,
  1007967649816450464675454255167700458285579216343592500890301290264910971815892450693125504997669353248153473338450595006021605385344037592399517389797940185755035323312879557017695735823643168752531448378880114811024725151696135490541348788098740461545340852495854013355635841474752768282225510075161227152994864605950681414198524810919562681911097074653523559484252351701173923296384240161358358213379097983936694,
  765632867979904594093614339778925557693735270939855395452302613659036032899624803603043048241460884636913110093998782373327489518028952299267702306664092956636054407576973656302870770192829984535457221063514355941552358551134373672932862720218105212753971393798625730825618071403167883961215148885502131955745555349302712789428620799554909556510328370902208885048022536779115141777477665888827607583972675600611373,
  945186436263418909562797663560680803710578309365070968631841516108192639323297157597277617040682506667218665260195823841796747522777608290026640773053410023516475369604430463029385076160008660344999049145254511768835719926020717189900764688534637673248242488217483318976133465991443825457467210059736644884620227732024075037298001402050232049531872821473086463003123649750724562490158677500048956443892061114441133,
  452355359140140026952565710640146726852325888006770342070701470547129203078645839539421939039982738895113655039177702758127197537503625431172274854467448335337253253032786527012898336118390220958296480577211588755885038496240073823793017602122755991203684511658452722987692124607424297146529978906682652199104696239014557749339806491742512476983563084361555129211093498663767721120042980920416007924373067679010417,
  1029746784895229128397891627141720780575214849844163802844479448573174866882554326360046288181538798557912452155075206085002797148695449027349742898852948776972869011485493487494940189703257419924592405271327277904972542118687256905177874132725769515517007047069720719120976522578303980889954961063680206578577495469805574126680099996038490099422500355172131481349308850991522987855124808525534829649385257691514366,
  988956263317879134882847383367651328229443825361896704039680247809199037604625644893115447295444081771736680441050523547158137011821183236641038518558275727344924659768350411189991638807524689902018717658818298791315328639524567074644265730185329159563714243611118110379493382372496317294898239362593133905716793091405581882676954551524555748315080979548442646709353579719232672996008499501297118456327368141954428,
  945432609010107012321607151106631795456685814258458509083526024557833598330318834732725382169322050113853336927057442068030348342659905469772347530412568502800998669174740423505988681470089360302759465465325870172003550326044684472783116154062342217849412418455786284111523077135536363303447063732178737012631379214004495012166208486388436136655934102749464441337752584946454453237152672204056012933804051277057502,
  542590581503238726678597029064503101097838541389294320664917228561877116254591539714374566771551600715064201923494902636525727362325838357784086963386068039129974826633387620846729236400165246924494763019499266815038613144949534223848996857692613552847750785380093839715291970222152367196365688752315393572691970449573119962599372852560970938332790049094363577050837539202165101552466367196096220991585883228717326,
  936633138626216062739962654723303223136720939932163044094875064803199571905632834613775374742616495672725776059491422875170872555923040066779916044990170584760075522035140141362425650832594165147928648626319041397813297262454901763669505926932069142980808677742806450924397499889486023823070202370133578283179707213391442719884796610694898163105010179868032566981869521564939748264456404299854260712114951451867308,
  392009166830694016721986711156240543135142041396689478833111061503558745663731223937414056890697772540929811154638409790789483215998816833255495643762027089194017409086748800901512993431133296029871557853333620634239011467774280511210912906964793730210380726176459115762855612085241724692289316605644300293433573308122824069106103822895637302855628531070708696278468503795085843451823264558985069399239145674758334,
  723489134208498151508513489191861504734945695851141674018088185228770996292147480691836949985722783000482030201204236116601408319125722240811982620731972343974231803504446797445777727491303233687083869174696255672362209089887140851244943184682501910604419405343026117813210332406416670448714427124499948881250112939300484731830772260805991426024114615886392297478343897602566366077150048896313839843341693436112348,
  736873208754493330665656669671254180137308712108506089903155152026285215104911995644832010806890355592234127044390904080635241366470531169255240366295049624880880780125315939429515075217122287719250707921606593530570003815560390034123334048034967818556455217872931275909136996480705145949839239386395933524238130093191322350644235917152062024253897184578040384605359251211905256732594009942937752546350600702114991,
  1073782667221527299309463820845265221894855599018123209947847627707901071142176135513687579333641736650988256161769462195711712213891952765219920667708607173538576739582183187968007080220122627299407592505144569281050265186656099877971915680526192950172580575797102923735415977868279271169279868031946910651952077363749913022295334018488789275658151092780519768246921876681717927382286763121429475456645926950143056,
  590656493036424020908300586492723810064408754636198652256666328974393883263810297233586477803645075792269522543311735688546475071353256440319622691812169671095680134858932792021482348928415670250281973378799021372429305645323091239204285792187674691405736539476043939630567620799418217981361031611646105458461841004775097629814840945848316969698326958858680111304806696611766715819855715162238261702165463784907997,
  1034694206439207450629715133109869567208911578084207975733446129128436959643616675028322134542677492047227135657175607403730402971600854322964036970060504544389625755413181557786898643708269748565544601375969923854121291449238759053139402625050785150477937058043815834940631719197901257425771422867615855312964761835787726637791518118546525665852195768968531581708779494328818747785195893778385515366642417403210271,
  795836790589980217465535475387152283259043970225365725498686248885957662978335763641416476360741648962812493764263635304916925478654585837358397992183909639819161801812877364893453895433529777593123768673613322556074491795468338477129112765528532808677215259406545710541402775818410228529754971631275021828889606145604117695255902921045016133690353888497548107865110328811410804403536769330234435232650840848801638,
  667546272716908847546182635709963278761454278902744832964084981382867334749468102272871292289789725504795712700584385659819608580709096804888600455677783325921513150170015132951528072899279750756761322672233044654183003655416170714237012742870592369077906567463812604228267415501422732661071041354537711799640452458417838608525444772866096285433194091052642251540233093742776925470680809205092370155640835352774119,
  1172480098947054428577357900162309255065773269401667448088980269193726618258021240251427259690757334791895126825876781820598109039344348185450486516641954499448179121778033980279118289540804420952639715262758019044283843173021099485653252422305806161623393914480346423921343074314738975277981703026517881365209756639770646118011573878128322753947303737116258287225090698829003289084170506775159080179493626588477787,
  709413783090765361620726026182951728581850495385189668080274900468683828034496081994139730832183129528263934557495637152439734100428703009326829584236960462587605513403695846203877868916256401518163668171611844084540926366698624929201526541538911271016817246127231366178882055939859393323551871847809461173281417111458725532013426769196624129158201981610301290922453026182861757089583954895862862080012438123765719,
  724156985672337339994421519097272902179019001237527298606999791277624792867212575460149435598609548873459821971419848556044967725796351471190321913153924254083770926617618133960459428356213107721062882675203723106623535708337998986794010388019655202415683155067909697979420672556498188204260088879647235562256375994745542368359383166647882258856685880549749512890145354468506589892188967723282691625661006211298073,
  649357079011407678756302622894868028425273339927334579298190741584991001911679346421175075505184878332426122138669905897622219718005053474585621699094687997423064958708873775669620409583438274219598196395081749637753388325842938887476207089318846367868720472950056700285280079702298536467123965626510269537604154178952718006316564329823377855132657867030556279141718265040639285537309794197691000856317017167941141,
  730954077424873333766834289141045480677971245051649473123242082237514300473305072281309988303371695937446267650135751728763413949749824072144737748720617262691741671649545163543406256518930425339325087801563356857664564883165314309455518888115178526279446561509699703491158842955067441638573739510001128720494390519793978183956288620280449972609846622191441575272765576211618153819391497971383837654452541368500554,
  1050650603542724876479480586268617113080645378846646770286983125824085693450222835818663773535602202335955869347589276669624924128444635406101235725275415799542721353072674772065378912547455714351874984927342217602447694380250020894326311563085201105709770129852740179313450986248433276960057021072975471600897508636004923004564039509184937037583290608908234981590389971291752115625321424204768464298069019079719882,
  680629413160278546473416313050604588405325331235599376763547341176509251176850062535626716952395733168663047619874483518736254685400746580131818991619492672442823666840359494050044950706270719143069331192790352097917494781648041493653924025994139779797446950078905167644620399984175779514080166087387784296016915733559666369194084617401293981722900494643602511858051748529145546290332674645968880044705531682395746,
  552140968382311393564466115950706841765682970850812371127086985533834588507013686563917674715195569129251435686060428369045068954458378111629847273330950463397943452923913164689067501674052314599441775817316212326110442980555781718639921023606998862886043289346528500938916463388118432866586331183401937541352339534772596558325698924601662816446041943774024107524780113114322289180485443778847517045536329990562423,
  1083737478740681043891099985635055943309110698483601228280229180678103514713429714157891903086271928440118506445222786690803793566884937525134398425355531541907041143459497476810927640022601259996670912084438592555018735931001300194834541616330401189914330863265235309832728106598057991241279966603784352035311306801701133524115702194305496386643774527847793899756361258250908408153277808084067338358296326375581161,
  778221307009593226583216362383581414075064990196522302869713520945793803425472008528142401209677448087407178379767866405934385513393520201635530586027799009651876089088528209839373772898846325491502304940584779893061719554011902034308318387625699248478034447535550352396020067970896278376923743881075045833105971101184911803237737759820765634380903292559206083142235909323703191174341311276051804986419112589883805,
  826638303958806555368204265988160182744256016008842627381386763509086542166746911568183362084510872715361329989033531015951999693641643180111179415533090634822026718072919779508233809511067227339963494958752101368428361062911385546910046592510029128472133159829003009024619781594676209970175108464590970498870629854154943294392421507688583744832635445278630197495001207370238511432478455047357378442506854979885281,
  1085858145246849595798786658306345448659683466203891547089983700800350339011807841032809938004014506461703192636050089973786460967782476564973316335705870574001474731826471910996144209654496014788589676073917667254248401255574630294941261042367723088435041523243986898639576091100003830367237093127980367986097323071103035562760251458799015608890037968959427052514497293109498893742831474159047396782341455013974579,
  910408049762183518691702502395620551930310651135423583861909923073147608414716650854960147316458324023977916596313141381864158464398462054774013348461725583276149791253684239286509754788843273858075022501846162556240647142266429960992844997393939333639944262658116562816226715017911404987890712268787950473141633572990584931174820221890962638445251821717976254258140400209469469564783706566731981269764210292913038,
  1056737747669483542384106920722626328711954924927681331727889215122065533614671695915171233638899496522785712961951292080790933418405565868903859083235635380561657308729770741643866401583188886607689834758574643591217223008668491580659851395019927003409496761404160714890429523933347524656895388244902828505808192385803755431530127694844119747684826619153955349912338669521821496583913253820024616590331068914885494,
  550887298025197151659560434722299616906865128613364968720924901388529246009407041140832281620475521747689268907513906394783852310438676506514950752940254756009194476018904846793165914684844646495150730049653188626018500737845097867493705247860217861410221671657864130765053253130210312835827475274929395658527781553685534207792487428730702333986497757516524404020130553534856920891066544350787524670323239292915471,
  1021949844259272816194965404064767821157066099735940829018112632553048613138648724852029410345955406780912350316365259967027684009252674841647006031462180765419529856725550510848729780151137937975516791676796530959925050296163497818922724014555106969770552635721505787143413671418936679930505816903941381031989762014306801842903367687209365133660847849983246103423457508548274937300922245859065191507417623840151033,
  787244056579872799961683750983245872399316721203423558856320705507109155028771462467675872582028199336271363131933983879676129814615853355807316974065148939855379097890685451947575651287975166998999975303726796686861186483932113154114486903446052507759349512422415629172743376716813911040212870948994375191593176417875358688722475316420061212826258099089167238871872468392697233900882721529312996539775733545864109,
  949050774566886034100770291330260026869385128976237478497405855637587001036727380132829371496200693542279242953729358337010647290003386629495112741452728887320108538214116474467588966907406317293864504594480265459802563503394554998939359396148537997367742433383636384929198032140143910501971631512266304196705663325967950256934566532044533742208919737550636187367281071985611281336536105365693362255919954697801728,
  1102558545547858209005183326541575439431058102782289083213540362155249441630143439370397422137277642453239532668500082709337355865044967393012334622116112287500556094308009818502278806497044367368139088349898194844111320668928334669255185822958004581316087010767853629338997375903756033223102351355675334927884709137631525152957201055768918376961215410708212084254307421090867015506299824556191910475215478010305615,
  923450518479619852922631257446248420192807558021269132981121983510018928021959194515829797017026709421810844825850395255480600105423595957312418452590487990600524537790664019221689138932494961159332417742598199190052596475946457261610925509960695844727608754670241346564959247853807682408377358519710821171079850511410240967630871326560967073187060117061580660502637282408139999508632306562251799842752487707989102,
  1090085590936854578172029839538848509968561093350191714094346258826419821138244724896006217216321416664767503990258972910137886573086111819237564181969958577593771918610273317197070210916686893130963642103589575956515171556871781244901683374730288921680630017640867051426977039812027537253780776564930841562525686833998463997786242674140475946222970891119602214777148758036750737688655390228113408425577836119264765,
  774953048481971290408504828089913483531611247914348774615412207637616863740157390283324226408542614720328337492201889150912540439054353705564237640855186888172489234843264108845728033888400274100508621869776830428711895937205364478225767106216099613566307438640227184317649668933328466750161181288887696936576408382051376741303793060646759844512232568454551159719775007192028960257541955944845571144564093923381493,
  427594303291167583268980143277819185870525474992570485714540390864122307459951578538250067340792018974830639303279358451482908249391788499435858733605396772298878773574120178814812712620426682289375450285568613921484293658491284830056251370067417948971198332268823337443766066860623006745128368563478415265224516334312122865814024318863700093794246167091694033986371714559500046714536751393899529432587547776179241,
  26749475414441210251331129673433123661229460323418544866096809210735179363962069613435977874380290494797928416000961282957332382418742810273749698452683988356540705493940249164373675714427402647178167581850757714615041144238232984959]

private def model : ClippedChartReplay 128 681 40 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1203153149/312500000000:ℚ),(961539471/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10457919119/625000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967793548717/10000000000000:ℚ),(925476597/31250000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730436049579/10000000000000:ℚ),(155697813449/1250000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(296376424967/312500000000:ℚ),(308805242829/2500000000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(667659178671/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1027935167467/1250000000000:ℚ),(2129745963639/5000000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(998077149103/1250000000000:ℚ),(1058519445889/2500000000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1027935167467/1250000000000:ℚ),(2129745963639/5000000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10457919119/625000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9730436049579/10000000000000:ℚ),(155697813449/1250000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890109881407/10000000000000:ℚ),(377361478101/1250000000000:ℚ),(11319642597/200000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701017738579/5000000000000:ℚ),(158779305933/312500000000:ℚ),(56132748847/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216529229841/5000000000000:ℚ),(1012478701833/2500000000000:ℚ),(56132748847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1430584163899/2000000000000:ℚ),(1012478701833/2500000000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1430584163899/2000000000000:ℚ),(1012478701833/2500000000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2482973267013/10000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8751124410099/10000000000000:ℚ),(400525723319/1250000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(716819519901/1000000000000:ℚ),(1328694517001/2500000000000:ℚ),(11319642597/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1962496752483/2500000000000:ℚ),(377361478101/1250000000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726268073/5000000000000:ℚ),(158779305933/312500000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523755148263/5000000000000:ℚ),(573112410367/1250000000000:ℚ),(53754734147/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758788438621/10000000000000:ℚ),(573112410367/1250000000000:ℚ),(193424258821/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121897836971/10000000000000:ℚ),(158779305933/312500000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4124447741729/5000000000000:ℚ),(1058519445889/2500000000000:ℚ),(26167096433/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206521541429/250000000000:ℚ),(1012478701833/2500000000000:ℚ),(39672779791/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8768125759269/10000000000000:ℚ),(99423041281/312500000000:ℚ),(259430093/19531250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3598177510447/5000000000000:ℚ),(132165456153/250000000000:ℚ),(26167096433/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(716819519901/1000000000000:ℚ),(1328694517001/2500000000000:ℚ),(259430093/19531250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(867353292029/1000000000000:ℚ),(377361478101/1250000000000:ℚ),(249784013021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255443712053/5000000000000:ℚ),(99423041281/312500000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807459668659/2500000000000:ℚ),(158779305933/312500000000:ℚ),(39672779791/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486369052153/5000000000000:ℚ),(132165456153/250000000000:ℚ),(249784013021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758249477213/1000000000000:ℚ),(1012478701833/2500000000000:ℚ),(53754734147/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758788438621/10000000000000:ℚ),(573112410367/1250000000000:ℚ),(193424258821/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1962496752483/2500000000000:ℚ),(377361478101/1250000000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8751124410099/10000000000000:ℚ),(400525723319/1250000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(3009782603/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(3009782603/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(3009782603/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310035054099019851099240768488873774899489860263705761426580296913557142781465963536317889420801257321308421883118422221722293995064685143448224033686825976687683816599537585854953262818231236980347997597855484984528525004882718797869926904438913 (-134316211952255728971206547/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314189409419223686990334073946238498025875888897918438074917197032851530790748634359701391441136873737271536036773032212751348212958047132254230534094594722255657545403778913051372904576599091683518684478311000561606153274526284541921676582990082 (-134484789007939680826371447/35231500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310035054099019851099240768488873774899489860263705761426580296913557142781465963536317889420801257321308421883118422221722293995064685143448224033686825977399478337357218053930877947095919699678789980463649453912811995447681611689833247802597505 (-26863242496369579197637281/7046300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314189409419223686990334073946238498025875888897918438074917197032851530790748634359701391441136873737271536036773032212751348212958047132254230534094594722255657545403779077064003243854791340358199159466409752202742236790297570138688050962641154 (-134484788831408958487378161/35231500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301273517556598210874445041629255303671955759473976049600139296218742903155735604670938525101882259477072853570414903312990686186148198343370905497755618573102149945987180006470292615630734792767395220397747821069526750079357436224782980161220865 (-133960680738812230741996329/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301273517556598210874445041629255303671955759473976049600139296218742903155735604670938525101882259477072853570414903312990686186148198343370905497755618573844636373857724797747773385862154979386076415935785957544100768316630525830530335063945473 (-26792136148229564377607439/7046300000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3309293732385057916371563247151759143366304516843531643352066215238073676712160615199183949042844075287271233412267282257971973819664957615920569387749111640905308946997768859004824854686925097691969556630409157611216905377877473742144553906876675 (-33571531825812645011230347/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309339027998724962813828508957473329938713496127493165387452650825293391772019128888901158628538377812700125348972901854760112044599222271294214160072420120963415938104488585563054457974590069959169722428006513731763117906634793786599710679642371 (-2685759431786432044302879/704630000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314268409762094685077786967205380010465525021377248492052364696378624454638111040577962705386906268972911766127972774234377442477462108711179737841935437131841604044768589211913451175970163415041792232236059777661857632235801487813065266729443456 (-134487994602531803848746747/35231500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3300044128442467274284228362057106672107645755107437995915246262169539666353336841528566312208103591633599141925899305747904737952349764206907666698195333080861675330749195847853234485520138102511382645022124978344619631944777121897220829654036740 (-13391079551522110298327457/3523150000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291081457495940919604099526603525131380718083264869442555178598807601549770475809661606640109297303380954909983019561265372527005795889414145200211041510557094625628121795289532371596048985322470347924948770435846966338583753795588733235867169028 (-133547101620293959422211011/35231500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309579493269210715067271115201102333494027397906314967047681113198400965424910823152080163926728528712882517608064398145160832091678153694502963228032577710742046621578140172791123479840280191352669304645990949862532790714905282476694497292095618 (-13429772643330698548195797/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3305029537155231712050017665033100749178709981898015667683084342837918175385764405196435370335278066502808635223413155305671655342267958123415840658131289599596723223317475399572267610727204326034570195554231942012248314099493516452941024805781634 (-8382068474406254100233463/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257762795909135223624761952612274126061716750546969135317993826761006613984275362119648556245117759865139675264213749152572138113731793241292992277654854539965610955422045173563246667750077368420889406725627050146712170766573219698736929626403077 (-26439016791784425944194257/7046300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262938581643344063223719166875469771843373376219201701078287955061604347034917566946073809521705413212450471929752962537178154828670090209579172048772824314792965470729981837848834645077093925789805456089990242698431257734599611742001029076267138 (-66202553027025431378423403/17615750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3250066344437708792352069116342723764477920271426812169068862323809304807055731712493091566909233777749032995383213140478329311844514201353041059489366814197754857162184562323399670973836096974630117120254407880543504190706248364758725348991271042 (-13188277217292524276029863/3523150000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3314685316945737550667632044421544120575987441087544940970060910915934161268503299232139197196832411899086122000807718823783936832458465932171435614531048640978917407786660773375883192681051721597361981245378992537381655684502748926697131955204358 (-67252456767126641539498101/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3285688440354035950660870907576625794996042461627671408965139796355051383363033029193850160331483538280811380185167273788749501071606317767977973170316740906228855556026684822474754102621010888917814163713027156412020609606301517806002395525689606 (-8333016727001239032280887/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3238152191508967023306449459146501367332059574084583245502478298401205689812396472635054062655721797009303936212425438111391281237749961957334179177654563323370099991695151205986154090124592236463599176073217892312824651004244312855144730200322178 (-131399312668355018597999619/35231500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314309329491289764242961817528170928992903167154229074823957564963331827424534096799098349993452470115664689871310726133974157242419294290840651319453597717980164758347327537773864830029493065701671865828915976936048281327635312663054207196082443 (-134489656948810607392419651/35231500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3261228574551418348649104127747026481628382016908934960028240836148239821037987274006350836385220760299094613806850971196747232117858163438696410172131069664507268613833272422488917625577315674518231251153765295024385653630516423177659107058950273 (-66167859110943536847133389/17615750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283559806980995940877314655320297425905077875437666477712506141408630129297850242426573388843132878546149765413364262347823865602818578213201029455895243059790873438361801675564105654429598156554782838543580887308995023076996107744357878088085773 (-66620941525542723534198261/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2801693295577383355269050950063678717719190689163033474593758983250268715404403400406313278759909163925636700578957346497773219015006521622604410245084529506065582150216743565280083641633476423932243089096742620972358580622972448918054919649374477 (-295461917000485255293027111/77509300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2622524242657598388466374836719441854927211389909387713692823552620321968449186989310946430995484564024279358263715893963395822777113877591346601413763491995215202096581055945771558683698277650785154423695777383369373486873467036528686718948765826 (-67106518944968270498782377/17615750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3236477998947686259337953339379315409667334625826232900881366663989313253859735938846143514679480988370950260217484652466711656776621399605580820390789707987380501592592249991953049361107583296421355853584765964152142778796933011985212955825287435 (-65665689843782742454454469/17615750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3253011731437982914942511244766368995273993092345966318409761875121843391704382703972735245782638443941950302285952171885177330854091962437618429254891182442532729156587880178550428567994698147628858519993445465946265471623093938555081767732130054 (-132002293277069909944289541/35231500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3208660605549594176469342845125753927971547936645649758384379155025595518630087820328137009915508388052567847017807008844568156675601537820023479358618412164317306160750308763663568668063241252348327535889811537876733431463563129101237606849167489 (-130202590482817282407186051/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098288426884007219100183156403566763442874822291877265861673197004213884800712673382334463215982024207701791362687248118648410783855142713868809085930816699113929182539479937213401904481971332761586491926796536908180969207384780579778936562278669 (-134327769252906350406649341/35231500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2575851918432489281902775782457377799486672646490879598340985724104843778565320115938143602254934427503838132734963388319095273855867279882963637810157511147313090809156518697428698801207671070341295792304032914369186901004259653830370808360059010 (-133816849603473228605877369/35231500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3312815720305256231493151168199817260159644433907714276750616849365779209087217451819752588414495249470906362391185491108351228310358290842665345582311048443763431514571877294390077114991280290836713385170763548947801115686563440370292698685022337 (-67214523485371322027114517/17615750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314602774220199371035334680601485752769247823073507944146988264582606748355060262875042084248171530971904246351405742894119728926540122611624964007103564053949966492635863195071941399740508867934397041987640546743835654039596005323029089538289930 (-67250782038496435341036321/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273029136812419097805022031730108771185179952116448416374830151482383894441932438663980993226826013052768231403546161217559335397163961013193834850544673039317847802514295216378417213327292019434778865426357156589653647032083818320103906582999314 (-16601821070335357979474871/4403937500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314765176837343713582876724464001325816857259412290518670914289533594328408306891716309178610845324722238225746974604323718124788144361051026616761259662995753478357338506987461347127498950384792423300539818300460004603579664305992596070143635732 (-33627038076306744730983231/8807875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3286702864143500348914616813044484643779879644787967366723350698892825096593746285527630994734832201735442549079387623085368665659126679871517625225073816379168160129309342197473081920019274882466980405501274357168232705577134468258651241510351119 (-133369431039058425630616137/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1745882494968325425050831021759165774914384931745905456138518638506013961223969799178104120568889534309906128563047694690947325599979775867399787847827134655469255206187221662331868924718115962155743915613994729467166305060489383010110683468665109 (-92473327312051549607284671/24221656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2786052842598710623251319065530125106913642011674061851404583063407260027182636640295118515211891221142858368153035020885682342015889998519131210130304743774901873219966869438578209353847770508121463832101241444977680226343408884814508215226085647 (-29429601624757833209279427/7750930000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277969119676859925548676731163596847891460875530775960979528325953575247556590127249392272896815740827068688830454281402974971440869371988267397260861496848484422989395349268376690534410218417282646601992499708497982857333879900584103120863486230 (-133015022712189501872047347/35231500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2495522426700379661469146853903087790174625151706320989898647452525626810669242351923410814719156701627209311421543758265012182149549689478365680339376158793882900875526167092509237562876544526510988907350778805706585938925698228717691555605758231 (-134160498170115815113255023/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1909691255703344736114063778984613823203798978493668020285422632159682448145535941398348660085351846723094047084828898771494602268348623928323635791058767560093710804149824397331290743237443414381607544915075291914045047737020187073612160212566297 (-66730524901762133253516531/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2273891041121113278269833411495912937276630229363510146321819187306732945063165988950629579360922170077314550796797294598315632885835256240823970935543861346997281331810130993853803030985702202573091198896264176435602080398182455707793152288506138 (-16732194062914969967508051/4403937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2885483590987883316445311437743966879685223435401689638285132207455556464242988674571855612133474943859296239368960675080314942821597317047337714423859991815892231797851246807454824427431266777202125427233782194993028799925809007415129368627187986 (-1472187866028387938592708441/387546500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229963062330517957769379153228780484286798949751455316628317573630539055446958953872996163933093996165336644144714140685972982353220362839287995036132740696481791478518988793246513063999601842772824574768529237518289947829623046714309603196154128 (-16383376518325984720819617/4403937500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3270077185985438113763190517125883091172875206959503637313785303988400800068082952330627711229741743244241410758975704766945154309492597769806132354706786540426737777526863978922309814042124529142581751420547758983545306349422364480420690862207246 (-132694779739991412126129813/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2462991606646977035996795226726581696221033777079890913942771866033264827010990083181592487307825488398001306131276006161662885840790494584127761980832333268312889480162611854446172030155531113115950112801854490186912403688159430417271817334399253 (-133716954534636704515041231/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3205163179885686458219941314470315980662351029841396865339222499249018902943820393923653027098065588457951774779521837845197446237653480567626276560568653909826659788574263161728764270934096289436212051981368734216257835888190323547960839456928016 (-293578597615520305852876767/77509300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2628719739708341627830302702095761811963272689453661627544459198503504061464031962933101493664593656494023412886842995708958559920332817081155160899173365852301681072630190721680468299398831031552565155943241061905638494285637433372151323832193298 (-133752108794265188254648107/35231500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3289253535945665073260462215399549820890031654034385410071345392482491719274571338526942801040963685719640810771850790889961002746209159435496588702457715745095498780425054090903182673606319226078647205078410452590580291856945078598430143027507331 (-5338917109876350058596969/1409260000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278285511752313434583864279214561942609414514075231941104005640383208577103696170521226352370931983132982637592065123697769963785174001860779756066002024225063342655496995496168342401846558970165277618484671168998237224852530955620610078100435228 (-6651393212452074794113311/1761575000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309550633269243360237724157085709079317398284923491345959523932515562641456434658663287328551616192250472520454084251569375042673860157706846623251758767118109586865808446941482412836298611866870460639017409694459528670816220381747336085715333404 (-134296552837081127278659627/35231500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2941691696790637938829800151006026676960031729399993728914399925679108435166813350171308230537850647913760767391152513737070241843797163071536652956419923450848681763230125123447028880306180073951949273469812974015383911375408192644390315121193232 (-73841569443882309475937241/19377325000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107732861873308717149628722107241949808115062868345045901672174901782565556771163828351035278038407347325036048911286078126723344636062522525878918498840691289282351913076633239391106915938528716595015166205478672535613667728141641912727568261251 (-33298298327099851782194937/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2285866925277221924239145479093350586337994337038005902077502117849010186481823645343993780375445942444821973206791568570690977888759290721888010068615696097367674752022652358436626276364339159501836453150295015853939200938259023336361325420138782 (-1478167765775332109049037011/387546500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1925927271767985429763823482490036214453926492331068677140766768489681603477051723710318174941009679415702281951842143668155523824585809904269693841172900079523569190615296964084674063547564376809838891835349336484755639019832043720075932773032221 (-369761647864677409954467279/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1284979100923637787191887746635403234909219983077809750705889589768140417298647082404114930293979212137586970966128447062586599593008712492382174082729944348722634294254976524099936113341892803360986270348750450831975049047969512919106083435442463 (-737322340322781114216286107/193773250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2800731512636235041696489706683127437915156745577842970310232735773667028612818045312836175748019783331838525179722082807446049680768789510571430845033905052612729924250125057007740740095234439994942231380320947736744706100401127082454394322837792 (-134249203945746015444488907/35231500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1898777409127259516030402690604199198206405373888900018432920844015075683912256014858644692488588514804867940582302543030201388929276534644749303977923569385899502976397187513443299574395020038665070441101822448018437541505382797557722658740453665 (-739623487079784390546146649/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089886323297058217963245019133727086048314079274787791461752545820250171725533279697810237335355269145069683124647817236669641361511793831547242833716036191337117137032593939127506747738113061513239023486604964215571229455458342446615519446671648 (-23805518128093086264075399/6250750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1943578730177593078130373453047430333448532537550404943633125462189240289565793665183308438200200518276684564379567822526070640064461848041984022580782830558624479248842210241410938831405035627165784043895932342999686789657709340627610177779196194 (-1474526092120214229386822079/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161107422850960410171720453373763748964980765260981720504733826075579352995692660288234718116770012492715882716874591082593143940087294085310136946825104500309792307109494794876510308190406599134735241770933350508064603696992185302903965697622307 (-2943387307299557948387253/775093000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2195591855596090116383340458186091324237377876725777604568467766011042448125853802703116117852776889564573285767291904742036998799991715602137649595710296358073147898081161774196575165538025414867933273871799106607284838828613687837109691792380195 (-66702121030053686372564619/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1254465980362534549172277131941297917375133704113728239339124046688809502100536736939536788167056791736519091776876639303898598259434845193964756154581330324685781547640935647152049368497978078758651724587082264912135249350508334724817418350006563 (-732910690474193001106431759/193773250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2150102114149424473687327945516674279325439165898877193408075418354168984131767271731686159601890189566172764263265057494747024021116250624757594605787046677169633744414615505497336412253639831694008686721224528200122651255257403008037081001087267 (-736705169737467600189595167/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126411295345137002297248547651954273379635478414292951710493879253690196748835195885072294871717138349223570518056814581055316845220266574704454576663524804243634340053781251373890833799489288651702141467422589622300331735863130666429971185205539 (-9185011914408152986599123/2422165625000000000000000:ℚ) true)))))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2462729574517310033763734704065413239014558124365715772458067437436454251450870327583961082465533595857161754748537480473534267290736517561988083492025410948624220810487444292064268760247154999293961176991614801447657931147548768496115942073839747 (-739805995523805920819281203/193773250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2555205141055154882779268027773082988742195786681108473284920459986256322291829502781880906099067898012420407001248770410141073937371480231337320319292644784022076225584245762079304366342988422602673776837955318941930505097856917496021543366439200 (-365426936797134058930410501/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1973999175756851917803004618093824221203863655584927435383418771439173787628323588921607421466314942522424902457901213330248631950372093040944306443289482467420679683772328290232862165901869157239030626414272900583286944309240440737925132737065250 (-739604785270607193840105117/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1689296291909681604487352665832201327784953468996427861003064780369621196809046651494880223725008447473949888195674264454684435878076263544507905323610377348327080202670567330467905193075494276656271119644255249679800647912078751008770467921572105 (-1436135331003554697140930559/387546500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291424756051509083331262296647974550876562758861881869491081660440901771420867403736536025048375609197898649446690367561577798236461592039006352422215097723705884997709411057251796639470957866936701338738296226814932504833137291762638246574047526 (-26712206709083634369558039/7046300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3121737098716651124448067239205097832786515163858145891087202035963990714013582868666318220668742033406587594796193813689833861868960711073298871213000843749392970677002542098223558656557046677388108131951124638811486916960484636782776967451930903 (-133765364613339695005945611/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1845862234530161280115925059285148916796285827376284041509844629522916019989423925198431942388773784443223186306149510909391652639509339981155701095267218679926073709335065028537312927375582798601469373021840920309925162247454849307711421664637221 (-8334693195362797881039507/2201968750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300596505716210036042711519363313840192012278446504374991821506598034645726364344837307841940879054676254009540035702731087539699143216129997854426192489519207530391787077651284627552924897613342749084520190572400309309325286522060439850195267862 (-66966604743746106712105641/17615750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294018639712831017140097355342491547487901757879721439684954928253418727686488083481648892869872032054258901905811624718521592928652622925454193394524766455536601590535399290105345023499188436568769480949645577610474667464260798529552214338392346 (-16708286196858839688447393/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072519557847416591291532552701701369046665535719646178058930667950361184615058740042226361334065864533994137203144088279223916310160625696739027331198656526079153737706139553687440531359051111014460781094812663445675260531894421522322726038962458 (-67115805119559584621394243/17615750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2677714278100495685718861606406982381865831683422812826098049272087316139709052368319250822561991641791152854877686587124107852486040822705572854080279735079030090813733125755434557817743481308351060376149621823839695063976339273782512753049485606 (-417779670152229987402087/110098437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1708453966220109522741806072966958471604934793743735114918466303124387375931627636659510648990714211268854669347082689818612083341224805938678073853580668803230320817365512187551361393098105520150681747178563494296360816382037777501137024945672486 (-147212665270490674720524633/38754650000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1813592222400650813006114188776103431080719122886273567395163461219292364502344764889682857425757348442344513190044344877463495849149966276156713820447297825074696491106662985765693852239081721726291360784689003864105795003444468127849212396421399 (-8374645641120765918379779/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038907853585052936813428392979757161589957160498678751981753710682363292569203844619175060499323471717671724703462104827520529582957957637891592235253936260343978372237764354285903576954401372611411403686821629410441093763497658272733614470168855 (-146933077504067675173781277/38754650000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2106500931509284098840592251176895988596077641802694332821164174511505303088126661142204332021487115536110441426764974959320403112610233899298343031711977980299440924507792167558842439777179239496509773279590714547485366379600548501034724189438246 (-1681401840206268652535859/440393750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510533623213262276143225793936516431870851303231501951222645049839668114200288854389979778023392299437290032899595866524652571251265077611847011359709781491442940796472880227875447906531487965243612460684781737970884976527159045609443033323159831 (-66855487306002457785502401/17615750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2792646545136367720867949148132872865991803077602869381842089193937578886425011416437788229173544036577362747829191994595569921772171529373394198235415713640437364251288740766900374811227361692600696826374614470305160617266822363903522504596586790 (-46001121358739604193176549/12110828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1770105854634026425221217980959456898909278368201998874239093030487448899003030835986173972715785543150771757194939580825128341159133386463051371134127636263037652603775423385449977944440922138000932681955713665296298277568048227624447365776785702 (-147353715508702412412427029/38754650000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1980235592536791126357156237023577413500220007227081480801454003442025067117933822224694389768003508704895862389056351960229588903707910772432168331244900361736538537795582778128164157402713468865307381952290878837334416032768709135980246143914263 (-369759540820769188802355069/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1739378680390855393229405383988754178981910849859618566067865683559327418058724515008224023006939191807589679024013317160206499366642292805017240683628940653433262698123454278727068839144635476950180390753954848884041740789330935424272538943107351 (-368758768100415033713415633/96886625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1124706653921075281097364123272703457510919890242166601568041109558174718384016934561215391837818696295680773257850481344003399265928718617275509703141129545541364727634107600378271281492882329352778795706124967635274661843218258025644059304268055 (-5903758866186657953750877/1550186000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1132514221601761429907857934417444160579191872666393011819768844692633795611457867657299169428480177170236356511211212589312315281916452847989434355162926168245042283260413664717490119862103824166344451149282350370692152144506007599849609474146597 (-16705749685064079939068697/4403937500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1343098947301844497958174128597695548334063622301047461773029715776103761421571285068411830304089069282538458800423422142259917329294414178093360012081206385624583198256183032422134551561672060524739901776694427009886811190399179213469442961277221 (-147338840416562549650178673/38754650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910309959813757519599077424826703860394750333681858867752636133667226416258699281296576190850069580616497403437143785861763020812800068953104148501946068807422791350350531619019864334007917947079410956205775541506061378118285441067913859212575013 (-365941270243042799823120969/96886625000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2841728470983296357887310794226525796189099570873771436145718979363628298492217140340394445581920782797326909136272958793867112733228150424868266162043069826161472504855979888124360269176695543768329937047185375735165014581625559146642729110352150 (-1465328811251526379448084673/387546500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2919666020913061030419381320811957575486839395257402405521774703641880238023847275270487022542327131602949923255958440146047208391551829158208640119037861638873920781186692125888581499687925668323476144912296907663622412691789085607304628041416833 (-294004616428899105354083247/77509300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1794329422675178569814607538960213029890930378079992621194843832583737612339087628049961665616351091968905424247782488437817135116885615064997334692668996118744463807917370729686784564174032412975131268702756970597115554377470451549931427983184154 (-36947910710929957474366053/9688662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1755340396221149557426731808210763245693079225263254093992802334091262902872262944398609540522601783577444207130248334016689018592834631315197001635540345396759490075226479497369103588498499834564900379082983262482508592022273293316111775003848986 (-1448289874161575024964114183/387546500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2271731750509840394867437897500203375644098271445681252601196657994526634357429265394096125898907914209738964008295929358526915309810089662109984219591669688267133547561776161122222023485792843445356104832208046974878067899832295931760415127703681 (-133136651701098093466839699/35231500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2044216467319910862822536542680907784583633777920777639492944127551618919612620006225729951369452141363653181289790550774023935703725171725975432152256856999834791232087760111337387139147297933768812268420218947680599779070676196261730813767839873 (-66935028367612773568225701/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1851896058277838655407685647490113212815831741009221620884692832015819337059818039628558168865792378211521067325976229844758394464273969149681343452232877707738599036230626620745498449165395495917402130581576531667291083076129845843316515518505242 (-5907911075490857217495141/1550186000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1291659096944952058520442918654058617925071394837423979375043168227475011957995839399191646069311183895813887678531625188010388014213547280382749688253674409176473919831648839813972103411893241920550811659593038700571447688538833506733383325307162 (-1470506733539846818167237453/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1233103850061823896145307871388572842122165798788581074536119822429745525428020529921372101962856206336144749550681729635749752998159575874879629089199223246859216613962819829460886832560728485554116395251501415276728497664461986337378759608381722 (-709266978156171660784970289/193773250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3164075265654250957231841488103352525527300574402800791912174736885932553406204003817912488761465557519622570510498014138693775114035507748827184519378896060792640539242229028891989154370202225172805683678806588162499211395864052874190448516505872 (-33599921341963605429862977/8807875000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2363005251164570793883334508952533149509857901083347121484409782523108342328029097219746714397499491571989047788790951865398077005107273836063377142888123890430892956732315049122398152269015653659786648583388574941429159183225734190551444581421351 (-2688897314233287139468719/704630000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775165392913493473698268039303515839816830408495188860402680534712463280656378172812830512959356052640133169067843563928209133908585844636435420576301136482561430559335454251092015355117157259484790149811617627698249439232662765980921922040258847 (-739032186569764113819618039/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2063925294698307019060661855550453770015888688275547052829302887473031081080550198682978868393993036506969395578959421601203731628472284549424285466032536064485243596052947961557979008348737817078429376475701946606565361280388763285648700168429832 (-1476094483755646907264060523/387546500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2343108052378445832285007539863019198447437059806841678399073982723966843245323508714622411661781936018325539327126048139513423959085305886819683356064471575194947830551633976981679310389452748818502354874485174949753133692256723703893385859924096 (-8404976125467691192334931/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955392341951214329816569179101102045353891896393645465854773666310012797205101364089854522310532358861912307050791125220138998434391793150042228703003202758983072356422858844730486080452098863026710346758184053733059762802526872753498881017618723 (-66624908414805662083020807/17615750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2381210206865970626093323023324093198592286376466985888295420737255544709966008051645136857161096135516704317511074443536095213655734119932763035930376211562957949388258524799765732852934906886693196791904231978283102342434797404862518032350867745 (-134374985312786827361566989/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920934465726709391978862679484090796071306666840107697102437906022383532067939383028392575301218540306469776113873761999863989771914227136291384562002167203599361082156789106779531525592576161591463509405322752050952878379358327334676372121813283 (-295406426829599524997970099/77509300000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2805428477630914039519337007776771604322778798124424529468494645367631905162976750820822992055335781568570728560473813571823416900388885223866864124196712828684190049824589778418462333567322653192922228315393095959441400238645731277205981297127696 (-1472600231411169093310690629/387546500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2749167157947353025492703427894066775309992209099250102751621840613691697347031835073886927707449981268766920653885978642351298243735417306203800454364371639318674626789210837290869088383977597911002754237655524764258186817079558957370675616366721 (-291847113643220458627332813/77509300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2062483310530265422223283990630822479979898273773638001422453434467109835279117050687338611649517055172915545054450673381440408042771820680910084683223794318209822574235840343380970159674508750107955677899942664486975725611408786185269008048795934 (-368865346120196389842085077/96886625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1425305589284535309132037420659753233634546440127765790768362352115934817530586237318122169295938020159254766315272253693824334676031878244016816032360197368376276870180027054209951265246842893212384865822617459072694237907975096888592436817834267 (-28880383745748933907839333/7750930000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2628841066314702595657913948486735219944994040041115554061696442305435597999251757303400688176720609643185250727945143649230502817009850150855989174209666852012225473394227351641021596347469417489642735295851818398713087419152399080782990245224736 (-1467245697797899455340789029/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1942450845955043936695871371054753144292559103218910774702253726915048030774321673915875254824370711311912573390339739417920437722410100492033462623196456417251625463265033302178439745980462932193100252288727669608232457649589705121722433866002722 (-295577052673515704662856451/77509300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1491915458992474657275581076046739801646357146628672128914555360659826899478228545835367816741406422015078415278576311001232099937928397600189796428954622462682326861454718901596321457752387189828222360127763796277634813500082292173167997831098652 (-723840947793564728197612161/193773250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2953810969303985859952838762972851023047314949114156095879409376547624647832128886721135365960820676999735895376656437391760586746378645694827505717270676886273093285589338104418937449809645718611858680370515509753505177224579836627816027157127442 (-16751487209361513658245963/4403937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3208167458997806597419169608878474343294718339770030175908592238782610561988609529633162092269333854758252828652007726391821073600445561872851509242782874781758687463745495032248908239772631291161636181158438759479563764390832325628078611272646948 (-33560912399565995547092949/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552212921672263481628330692764859466684978098326784964499831804090447923039918428404782301525430843540708712992891323778019307392571425654595640602429826245708641291921951912930634182881179612241915961508879242316699517117489765905796822979494181 (-16656139846191627035577297/4403937500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2287441071575078046283221193911740672019473351994565587868328158940949410446351021171071629185607718273111367281924390618148886747611729632719764882099851059443177020836518174260623504592327702708964989407551582724852861557217510456231056414670978 (-33626029188750776101141443/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1250044357479456473009403537931191247075086900950902769264745189036645942659137757325573281877776872701730450475674752694978370353381426973177409646328679917511230661849355897976979291386018664960169077528291167238031515031382269191125334709612837 (-131771010160749849820605867/35231500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2138256646978727319345017786621120318792730252490694702316952982085416619043576677427792301666846510084520141267584725888025249771312903698892865755778399360272090408707868972423323846588858291631855815916931088158173655597342600925554096774017318 (-134456491794512299352004501/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1496606276911348899793036432121405862376834826157187372021585592395084944005324351001404360757643304929274277679862720362712650225456718156969989305374072926059298597815003623318032562273447690233677629592008533285072847659902529358276355937657111 (-67089343401571105408843419/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1200781353365585304890589913482826078240100097965964900473829004969760885958155995229695828600006468975511025041722200562760462039104713355402068276563923360608830962151450288596625096005964724796008317959235798706414364887840290753556799681446181 (-147273696040841499129679803/38754650000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571752287715111125192363172872621646338592546502600596926527213247903444988353398988121338639552899399221201621735424854169795259979773566180789240043605856393686201366654653301364688159317360121826076481578257186953358541066123451011944469045377 (-728379780210064796825416761/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2490923919106310519952234138348525630542742624351698837471494052911570166625243863886550083683101969016146944284606702277299241485784424553345471048002997700869980698871216792604080751809423729922603208968669512261656348777282715411576546428317978 (-738566200717082079732318477/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1418909869472285695148585461340683708613295709860588898854948488119338039443643960541196652824290182754411058516764767177895094936986610110574994417769039940638964922616931420890186364099880935602064329885443876924804815656938652635283525642236178 (-1430659438105409577119072517/387546500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2509947790330248489602361306757487390362770286334570334910769119393856520797784888390545428831043472050432285227810218073224082490459884947370584024842105829712155281805157021449446336471255475258073615921091617245165046414341976215695671862776102 (-474323683482271467955443/125015000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1888762468199976197163957720434730871260389141908239700954776133445856077179289803281938096733094961407199245319767123730567387588182261392955221976275339232503311842375120980620259421146064357663524524961317687738531897085530632839222680350535959 (-184828002097089455660776713/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1232395946560820071092690075944516240540675313492238732999142117706570298928474234912467142705829254550976401320562367813076800449252555346250843106102880218247548740718067367179001069068604128094735873564387065500219953125744064786560048732430629 (-36883617643074708923204091/9688662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1177840336225507587108360302040752706395050785070372529146631210121192409422613411528321731183132118944261568232354094406636367039890800073030098010985627231295602790488420847875873734254080656910228733391002354944774871445013703276665161748853010 (-1442514274090000420006522131/387546500000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤681) (j : Fin n) :
    Fin 681 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem supportThrough681 : ∀ j : Fin 41,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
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
  by_cases h681 : j.val<681
  · let offset : Fin 41 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough681 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310035054099019851099240768488873774899489860263705761426580296913557142781465963536317889420801257321308421883118422221722293995064685143448224033686825976687683816599537585854953262818231236980347997597855484984528525004882718797869926904438913 (-134316211952255728971206547/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314189409419223686990334073946238498025875888897918438074917197032851530790748634359701391441136873737271536036773032212751348212958047132254230534094594722255657545403778913051372904576599091683518684478311000561606153274526284541921676582990082 (-134484789007939680826371447/35231500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310035054099019851099240768488873774899489860263705761426580296913557142781465963536317889420801257321308421883118422221722293995064685143448224033686825977399478337357218053930877947095919699678789980463649453912811995447681611689833247802597505 (-26863242496369579197637281/7046300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314189409419223686990334073946238498025875888897918438074917197032851530790748634359701391441136873737271536036773032212751348212958047132254230534094594722255657545403779077064003243854791340358199159466409752202742236790297570138688050962641154 (-134484788831408958487378161/35231500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3301273517556598210874445041629255303671955759473976049600139296218742903155735604670938525101882259477072853570414903312990686186148198343370905497755618573102149945987180006470292615630734792767395220397747821069526750079357436224782980161220865 (-133960680738812230741996329/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301273517556598210874445041629255303671955759473976049600139296218742903155735604670938525101882259477072853570414903312990686186148198343370905497755618573844636373857724797747773385862154979386076415935785957544100768316630525830530335063945473 (-26792136148229564377607439/7046300000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 681 40 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 681 40 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3309293732385057916371563247151759143366304516843531643352066215238073676712160615199183949042844075287271233412267282257971973819664957615920569387749111640905308946997768859004824854686925097691969556630409157611216905377877473742144553906876675 (-33571531825812645011230347/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309339027998724962813828508957473329938713496127493165387452650825293391772019128888901158628538377812700125348972901854760112044599222271294214160072420120963415938104488585563054457974590069959169722428006513731763117906634793786599710679642371 (-2685759431786432044302879/704630000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314268409762094685077786967205380010465525021377248492052364696378624454638111040577962705386906268972911766127972774234377442477462108711179737841935437131841604044768589211913451175970163415041792232236059777661857632235801487813065266729443456 (-134487994602531803848746747/35231500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 681 40 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3300044128442467274284228362057106672107645755107437995915246262169539666353336841528566312208103591633599141925899305747904737952349764206907666698195333080861675330749195847853234485520138102511382645022124978344619631944777121897220829654036740 (-13391079551522110298327457/3523150000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3291081457495940919604099526603525131380718083264869442555178598807601549770475809661606640109297303380954909983019561265372527005795889414145200211041510557094625628121795289532371596048985322470347924948770435846966338583753795588733235867169028 (-133547101620293959422211011/35231500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309579493269210715067271115201102333494027397906314967047681113198400965424910823152080163926728528712882517608064398145160832091678153694502963228032577710742046621578140172791123479840280191352669304645990949862532790714905282476694497292095618 (-13429772643330698548195797/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3305029537155231712050017665033100749178709981898015667683084342837918175385764405196435370335278066502808635223413155305671655342267958123415840658131289599596723223317475399572267610727204326034570195554231942012248314099493516452941024805781634 (-8382068474406254100233463/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257762795909135223624761952612274126061716750546969135317993826761006613984275362119648556245117759865139675264213749152572138113731793241292992277654854539965610955422045173563246667750077368420889406725627050146712170766573219698736929626403077 (-26439016791784425944194257/7046300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262938581643344063223719166875469771843373376219201701078287955061604347034917566946073809521705413212450471929752962537178154828670090209579172048772824314792965470729981837848834645077093925789805456089990242698431257734599611742001029076267138 (-66202553027025431378423403/17615750000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3250066344437708792352069116342723764477920271426812169068862323809304807055731712493091566909233777749032995383213140478329311844514201353041059489366814197754857162184562323399670973836096974630117120254407880543504190706248364758725348991271042 (-13188277217292524276029863/3523150000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3314685316945737550667632044421544120575987441087544940970060910915934161268503299232139197196832411899086122000807718823783936832458465932171435614531048640978917407786660773375883192681051721597361981245378992537381655684502748926697131955204358 (-67252456767126641539498101/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3285688440354035950660870907576625794996042461627671408965139796355051383363033029193850160331483538280811380185167273788749501071606317767977973170316740906228855556026684822474754102621010888917814163713027156412020609606301517806002395525689606 (-8333016727001239032280887/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3238152191508967023306449459146501367332059574084583245502478298401205689812396472635054062655721797009303936212425438111391281237749961957334179177654563323370099991695151205986154090124592236463599176073217892312824651004244312855144730200322178 (-131399312668355018597999619/35231500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3314309329491289764242961817528170928992903167154229074823957564963331827424534096799098349993452470115664689871310726133974157242419294290840651319453597717980164758347327537773864830029493065701671865828915976936048281327635312663054207196082443 (-134489656948810607392419651/35231500000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3261228574551418348649104127747026481628382016908934960028240836148239821037987274006350836385220760299094613806850971196747232117858163438696410172131069664507268613833272422488917625577315674518231251153765295024385653630516423177659107058950273 (-66167859110943536847133389/17615750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283559806980995940877314655320297425905077875437666477712506141408630129297850242426573388843132878546149765413364262347823865602818578213201029455895243059790873438361801675564105654429598156554782838543580887308995023076996107744357878088085773 (-66620941525542723534198261/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2801693295577383355269050950063678717719190689163033474593758983250268715404403400406313278759909163925636700578957346497773219015006521622604410245084529506065582150216743565280083641633476423932243089096742620972358580622972448918054919649374477 (-295461917000485255293027111/77509300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2622524242657598388466374836719441854927211389909387713692823552620321968449186989310946430995484564024279358263715893963395822777113877591346601413763491995215202096581055945771558683698277650785154423695777383369373486873467036528686718948765826 (-67106518944968270498782377/17615750000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 681 40 4 :=
  .split 2 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3236477998947686259337953339379315409667334625826232900881366663989313253859735938846143514679480988370950260217484652466711656776621399605580820390789707987380501592592249991953049361107583296421355853584765964152142778796933011985212955825287435 (-65665689843782742454454469/17615750000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3253011731437982914942511244766368995273993092345966318409761875121843391704382703972735245782638443941950302285952171885177330854091962437618429254891182442532729156587880178550428567994698147628858519993445465946265471623093938555081767732130054 (-132002293277069909944289541/35231500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3208660605549594176469342845125753927971547936645649758384379155025595518630087820328137009915508388052567847017807008844568156675601537820023479358618412164317306160750308763663568668063241252348327535889811537876733431463563129101237606849167489 (-130202590482817282407186051/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098288426884007219100183156403566763442874822291877265861673197004213884800712673382334463215982024207701791362687248118648410783855142713868809085930816699113929182539479937213401904481971332761586491926796536908180969207384780579778936562278669 (-134327769252906350406649341/35231500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2575851918432489281902775782457377799486672646490879598340985724104843778565320115938143602254934427503838132734963388319095273855867279882963637810157511147313090809156518697428698801207671070341295792304032914369186901004259653830370808360059010 (-133816849603473228605877369/35231500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 681 40 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3312815720305256231493151168199817260159644433907714276750616849365779209087217451819752588414495249470906362391185491108351228310358290842665345582311048443763431514571877294390077114991280290836713385170763548947801115686563440370292698685022337 (-67214523485371322027114517/17615750000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314602774220199371035334680601485752769247823073507944146988264582606748355060262875042084248171530971904246351405742894119728926540122611624964007103564053949966492635863195071941399740508867934397041987640546743835654039596005323029089538289930 (-67250782038496435341036321/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273029136812419097805022031730108771185179952116448416374830151482383894441932438663980993226826013052768231403546161217559335397163961013193834850544673039317847802514295216378417213327292019434778865426357156589653647032083818320103906582999314 (-16601821070335357979474871/4403937500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3314765176837343713582876724464001325816857259412290518670914289533594328408306891716309178610845324722238225746974604323718124788144361051026616761259662995753478357338506987461347127498950384792423300539818300460004603579664305992596070143635732 (-33627038076306744730983231/8807875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3286702864143500348914616813044484643779879644787967366723350698892825096593746285527630994734832201735442549079387623085368665659126679871517625225073816379168160129309342197473081920019274882466980405501274357168232705577134468258651241510351119 (-133369431039058425630616137/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1745882494968325425050831021759165774914384931745905456138518638506013961223969799178104120568889534309906128563047694690947325599979775867399787847827134655469255206187221662331868924718115962155743915613994729467166305060489383010110683468665109 (-92473327312051549607284671/24221656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2786052842598710623251319065530125106913642011674061851404583063407260027182636640295118515211891221142858368153035020885682342015889998519131210130304743774901873219966869438578209353847770508121463832101241444977680226343408884814508215226085647 (-29429601624757833209279427/7750930000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3277969119676859925548676731163596847891460875530775960979528325953575247556590127249392272896815740827068688830454281402974971440869371988267397260861496848484422989395349268376690534410218417282646601992499708497982857333879900584103120863486230 (-133015022712189501872047347/35231500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2495522426700379661469146853903087790174625151706320989898647452525626810669242351923410814719156701627209311421543758265012182149549689478365680339376158793882900875526167092509237562876544526510988907350778805706585938925698228717691555605758231 (-134160498170115815113255023/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1909691255703344736114063778984613823203798978493668020285422632159682448145535941398348660085351846723094047084828898771494602268348623928323635791058767560093710804149824397331290743237443414381607544915075291914045047737020187073612160212566297 (-66730524901762133253516531/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2273891041121113278269833411495912937276630229363510146321819187306732945063165988950629579360922170077314550796797294598315632885835256240823970935543861346997281331810130993853803030985702202573091198896264176435602080398182455707793152288506138 (-16732194062914969967508051/4403937500000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 2885483590987883316445311437743966879685223435401689638285132207455556464242988674571855612133474943859296239368960675080314942821597317047337714423859991815892231797851246807454824427431266777202125427233782194993028799925809007415129368627187986 (-1472187866028387938592708441/387546500000000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree25 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3229963062330517957769379153228780484286798949751455316628317573630539055446958953872996163933093996165336644144714140685972982353220362839287995036132740696481791478518988793246513063999601842772824574768529237518289947829623046714309603196154128 (-16383376518325984720819617/4403937500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3270077185985438113763190517125883091172875206959503637313785303988400800068082952330627711229741743244241410758975704766945154309492597769806132354706786540426737777526863978922309814042124529142581751420547758983545306349422364480420690862207246 (-132694779739991412126129813/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2462991606646977035996795226726581696221033777079890913942771866033264827010990083181592487307825488398001306131276006161662885840790494584127761980832333268312889480162611854446172030155531113115950112801854490186912403688159430417271817334399253 (-133716954534636704515041231/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3205163179885686458219941314470315980662351029841396865339222499249018902943820393923653027098065588457951774779521837845197446237653480567626276560568653909826659788574263161728764270934096289436212051981368734216257835888190323547960839456928016 (-293578597615520305852876767/77509300000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 2628719739708341627830302702095761811963272689453661627544459198503504061464031962933101493664593656494023412886842995708958559920332817081155160899173365852301681072630190721680468299398831031552565155943241061905638494285637433372151323832193298 (-133752108794265188254648107/35231500000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3289253535945665073260462215399549820890031654034385410071345392482491719274571338526942801040963685719640810771850790889961002746209159435496588702457715745095498780425054090903182673606319226078647205078410452590580291856945078598430143027507331 (-5338917109876350058596969/1409260000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278285511752313434583864279214561942609414514075231941104005640383208577103696170521226352370931983132982637592065123697769963785174001860779756066002024225063342655496995496168342401846558970165277618484671168998237224852530955620610078100435228 (-6651393212452074794113311/1761575000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309550633269243360237724157085709079317398284923491345959523932515562641456434658663287328551616192250472520454084251569375042673860157706846623251758767118109586865808446941482412836298611866870460639017409694459528670816220381747336085715333404 (-134296552837081127278659627/35231500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2941691696790637938829800151006026676960031729399993728914399925679108435166813350171308230537850647913760767391152513737070241843797163071536652956419923450848681763230125123447028880306180073951949273469812974015383911375408192644390315121193232 (-73841569443882309475937241/19377325000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107732861873308717149628722107241949808115062868345045901672174901782565556771163828351035278038407347325036048911286078126723344636062522525878918498840691289282351913076633239391106915938528716595015166205478672535613667728141641912727568261251 (-33298298327099851782194937/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2285866925277221924239145479093350586337994337038005902077502117849010186481823645343993780375445942444821973206791568570690977888759290721888010068615696097367674752022652358436626276364339159501836453150295015853939200938259023336361325420138782 (-1478167765775332109049037011/387546500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1925927271767985429763823482490036214453926492331068677140766768489681603477051723710318174941009679415702281951842143668155523824585809904269693841172900079523569190615296964084674063547564376809838891835349336484755639019832043720075932773032221 (-369761647864677409954467279/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1284979100923637787191887746635403234909219983077809750705889589768140417298647082404114930293979212137586970966128447062586599593008712492382174082729944348722634294254976524099936113341892803360986270348750450831975049047969512919106083435442463 (-737322340322781114216286107/193773250000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2800731512636235041696489706683127437915156745577842970310232735773667028612818045312836175748019783331838525179722082807446049680768789510571430845033905052612729924250125057007740740095234439994942231380320947736744706100401127082454394322837792 (-134249203945746015444488907/35231500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1898777409127259516030402690604199198206405373888900018432920844015075683912256014858644692488588514804867940582302543030201388929276534644749303977923569385899502976397187513443299574395020038665070441101822448018437541505382797557722658740453665 (-739623487079784390546146649/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089886323297058217963245019133727086048314079274787791461752545820250171725533279697810237335355269145069683124647817236669641361511793831547242833716036191337117137032593939127506747738113061513239023486604964215571229455458342446615519446671648 (-23805518128093086264075399/6250750000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 681 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1943578730177593078130373453047430333448532537550404943633125462189240289565793665183308438200200518276684564379567822526070640064461848041984022580782830558624479248842210241410938831405035627165784043895932342999686789657709340627610177779196194 (-1474526092120214229386822079/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161107422850960410171720453373763748964980765260981720504733826075579352995692660288234718116770012492715882716874591082593143940087294085310136946825104500309792307109494794876510308190406599134735241770933350508064603696992185302903965697622307 (-2943387307299557948387253/775093000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2195591855596090116383340458186091324237377876725777604568467766011042448125853802703116117852776889564573285767291904742036998799991715602137649595710296358073147898081161774196575165538025414867933273871799106607284838828613687837109691792380195 (-66702121030053686372564619/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1254465980362534549172277131941297917375133704113728239339124046688809502100536736939536788167056791736519091776876639303898598259434845193964756154581330324685781547640935647152049368497978078758651724587082264912135249350508334724817418350006563 (-732910690474193001106431759/193773250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2150102114149424473687327945516674279325439165898877193408075418354168984131767271731686159601890189566172764263265057494747024021116250624757594605787046677169633744414615505497336412253639831694008686721224528200122651255257403008037081001087267 (-736705169737467600189595167/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126411295345137002297248547651954273379635478414292951710493879253690196748835195885072294871717138349223570518056814581055316845220266574704454576663524804243634340053781251373890833799489288651702141467422589622300331735863130666429971185205539 (-9185011914408152986599123/2422165625000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 681 40 4 :=
  .split 0 false packedTree38 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2462729574517310033763734704065413239014558124365715772458067437436454251450870327583961082465533595857161754748537480473534267290736517561988083492025410948624220810487444292064268760247154999293961176991614801447657931147548768496115942073839747 (-739805995523805920819281203/193773250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2555205141055154882779268027773082988742195786681108473284920459986256322291829502781880906099067898012420407001248770410141073937371480231337320319292644784022076225584245762079304366342988422602673776837955318941930505097856917496021543366439200 (-365426936797134058930410501/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1973999175756851917803004618093824221203863655584927435383418771439173787628323588921607421466314942522424902457901213330248631950372093040944306443289482467420679683772328290232862165901869157239030626414272900583286944309240440737925132737065250 (-739604785270607193840105117/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1689296291909681604487352665832201327784953468996427861003064780369621196809046651494880223725008447473949888195674264454684435878076263544507905323610377348327080202670567330467905193075494276656271119644255249679800647912078751008770467921572105 (-1436135331003554697140930559/387546500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree36 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291424756051509083331262296647974550876562758861881869491081660440901771420867403736536025048375609197898649446690367561577798236461592039006352422215097723705884997709411057251796639470957866936701338738296226814932504833137291762638246574047526 (-26712206709083634369558039/7046300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3121737098716651124448067239205097832786515163858145891087202035963990714013582868666318220668742033406587594796193813689833861868960711073298871213000843749392970677002542098223558656557046677388108131951124638811486916960484636782776967451930903 (-133765364613339695005945611/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1845862234530161280115925059285148916796285827376284041509844629522916019989423925198431942388773784443223186306149510909391652639509339981155701095267218679926073709335065028537312927375582798601469373021840920309925162247454849307711421664637221 (-8334693195362797881039507/2201968750000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3300596505716210036042711519363313840192012278446504374991821506598034645726364344837307841940879054676254009540035702731087539699143216129997854426192489519207530391787077651284627552924897613342749084520190572400309309325286522060439850195267862 (-66966604743746106712105641/17615750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294018639712831017140097355342491547487901757879721439684954928253418727686488083481648892869872032054258901905811624718521592928652622925454193394524766455536601590535399290105345023499188436568769480949645577610474667464260798529552214338392346 (-16708286196858839688447393/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072519557847416591291532552701701369046665535719646178058930667950361184615058740042226361334065864533994137203144088279223916310160625696739027331198656526079153737706139553687440531359051111014460781094812663445675260531894421522322726038962458 (-67115805119559584621394243/17615750000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2677714278100495685718861606406982381865831683422812826098049272087316139709052368319250822561991641791152854877686587124107852486040822705572854080279735079030090813733125755434557817743481308351060376149621823839695063976339273782512753049485606 (-417779670152229987402087/110098437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1708453966220109522741806072966958471604934793743735114918466303124387375931627636659510648990714211268854669347082689818612083341224805938678073853580668803230320817365512187551361393098105520150681747178563494296360816382037777501137024945672486 (-147212665270490674720524633/38754650000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1813592222400650813006114188776103431080719122886273567395163461219292364502344764889682857425757348442344513190044344877463495849149966276156713820447297825074696491106662985765693852239081721726291360784689003864105795003444468127849212396421399 (-8374645641120765918379779/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038907853585052936813428392979757161589957160498678751981753710682363292569203844619175060499323471717671724703462104827520529582957957637891592235253936260343978372237764354285903576954401372611411403686821629410441093763497658272733614470168855 (-146933077504067675173781277/38754650000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2106500931509284098840592251176895988596077641802694332821164174511505303088126661142204332021487115536110441426764974959320403112610233899298343031711977980299440924507792167558842439777179239496509773279590714547485366379600548501034724189438246 (-1681401840206268652535859/440393750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510533623213262276143225793936516431870851303231501951222645049839668114200288854389979778023392299437290032899595866524652571251265077611847011359709781491442940796472880227875447906531487965243612460684781737970884976527159045609443033323159831 (-66855487306002457785502401/17615750000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 681 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2792646545136367720867949148132872865991803077602869381842089193937578886425011416437788229173544036577362747829191994595569921772171529373394198235415713640437364251288740766900374811227361692600696826374614470305160617266822363903522504596586790 (-46001121358739604193176549/12110828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1770105854634026425221217980959456898909278368201998874239093030487448899003030835986173972715785543150771757194939580825128341159133386463051371134127636263037652603775423385449977944440922138000932681955713665296298277568048227624447365776785702 (-147353715508702412412427029/38754650000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 681 40 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1980235592536791126357156237023577413500220007227081480801454003442025067117933822224694389768003508704895862389056351960229588903707910772432168331244900361736538537795582778128164157402713468865307381952290878837334416032768709135980246143914263 (-369759540820769188802355069/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1739378680390855393229405383988754178981910849859618566067865683559327418058724515008224023006939191807589679024013317160206499366642292805017240683628940653433262698123454278727068839144635476950180390753954848884041740789330935424272538943107351 (-368758768100415033713415633/96886625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1124706653921075281097364123272703457510919890242166601568041109558174718384016934561215391837818696295680773257850481344003399265928718617275509703141129545541364727634107600378271281492882329352778795706124967635274661843218258025644059304268055 (-5903758866186657953750877/1550186000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 681 40 4 :=
  .split 0 false packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1132514221601761429907857934417444160579191872666393011819768844692633795611457867657299169428480177170236356511211212589312315281916452847989434355162926168245042283260413664717490119862103824166344451149282350370692152144506007599849609474146597 (-16705749685064079939068697/4403937500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1343098947301844497958174128597695548334063622301047461773029715776103761421571285068411830304089069282538458800423422142259917329294414178093360012081206385624583198256183032422134551561672060524739901776694427009886811190399179213469442961277221 (-147338840416562549650178673/38754650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910309959813757519599077424826703860394750333681858867752636133667226416258699281296576190850069580616497403437143785861763020812800068953104148501946068807422791350350531619019864334007917947079410956205775541506061378118285441067913859212575013 (-365941270243042799823120969/96886625000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree49 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 681 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2841728470983296357887310794226525796189099570873771436145718979363628298492217140340394445581920782797326909136272958793867112733228150424868266162043069826161472504855979888124360269176695543768329937047185375735165014581625559146642729110352150 (-1465328811251526379448084673/387546500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2919666020913061030419381320811957575486839395257402405521774703641880238023847275270487022542327131602949923255958440146047208391551829158208640119037861638873920781186692125888581499687925668323476144912296907663622412691789085607304628041416833 (-294004616428899105354083247/77509300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1794329422675178569814607538960213029890930378079992621194843832583737612339087628049961665616351091968905424247782488437817135116885615064997334692668996118744463807917370729686784564174032412975131268702756970597115554377470451549931427983184154 (-36947910710929957474366053/9688662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1755340396221149557426731808210763245693079225263254093992802334091262902872262944398609540522601783577444207130248334016689018592834631315197001635540345396759490075226479497369103588498499834564900379082983262482508592022273293316111775003848986 (-1448289874161575024964114183/387546500000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 2271731750509840394867437897500203375644098271445681252601196657994526634357429265394096125898907914209738964008295929358526915309810089662109984219591669688267133547561776161122222023485792843445356104832208046974878067899832295931760415127703681 (-133136651701098093466839699/35231500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2044216467319910862822536542680907784583633777920777639492944127551618919612620006225729951369452141363653181289790550774023935703725171725975432152256856999834791232087760111337387139147297933768812268420218947680599779070676196261730813767839873 (-66935028367612773568225701/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1851896058277838655407685647490113212815831741009221620884692832015819337059818039628558168865792378211521067325976229844758394464273969149681343452232877707738599036230626620745498449165395495917402130581576531667291083076129845843316515518505242 (-5907911075490857217495141/1550186000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1291659096944952058520442918654058617925071394837423979375043168227475011957995839399191646069311183895813887678531625188010388014213547280382749688253674409176473919831648839813972103411893241920550811659593038700571447688538833506733383325307162 (-1470506733539846818167237453/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1233103850061823896145307871388572842122165798788581074536119822429745525428020529921372101962856206336144749550681729635749752998159575874879629089199223246859216613962819829460886832560728485554116395251501415276728497664461986337378759608381722 (-709266978156171660784970289/193773250000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 681 40 4 :=
  .split 0 false packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree60 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree59 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree46 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 3164075265654250957231841488103352525527300574402800791912174736885932553406204003817912488761465557519622570510498014138693775114035507748827184519378896060792640539242229028891989154370202225172805683678806588162499211395864052874190448516505872 (-33599921341963605429862977/8807875000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 681 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2363005251164570793883334508952533149509857901083347121484409782523108342328029097219746714397499491571989047788790951865398077005107273836063377142888123890430892956732315049122398152269015653659786648583388574941429159183225734190551444581421351 (-2688897314233287139468719/704630000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775165392913493473698268039303515839816830408495188860402680534712463280656378172812830512959356052640133169067843563928209133908585844636435420576301136482561430559335454251092015355117157259484790149811617627698249439232662765980921922040258847 (-739032186569764113819618039/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2063925294698307019060661855550453770015888688275547052829302887473031081080550198682978868393993036506969395578959421601203731628472284549424285466032536064485243596052947961557979008348737817078429376475701946606565361280388763285648700168429832 (-1476094483755646907264060523/387546500000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2343108052378445832285007539863019198447437059806841678399073982723966843245323508714622411661781936018325539327126048139513423959085305886819683356064471575194947830551633976981679310389452748818502354874485174949753133692256723703893385859924096 (-8404976125467691192334931/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955392341951214329816569179101102045353891896393645465854773666310012797205101364089854522310532358861912307050791125220138998434391793150042228703003202758983072356422858844730486080452098863026710346758184053733059762802526872753498881017618723 (-66624908414805662083020807/17615750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2381210206865970626093323023324093198592286376466985888295420737255544709966008051645136857161096135516704317511074443536095213655734119932763035930376211562957949388258524799765732852934906886693196791904231978283102342434797404862518032350867745 (-134374985312786827361566989/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920934465726709391978862679484090796071306666840107697102437906022383532067939383028392575301218540306469776113873761999863989771914227136291384562002167203599361082156789106779531525592576161591463509405322752050952878379358327334676372121813283 (-295406426829599524997970099/77509300000000000000000000:ℚ) true)))

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 681 40 4 :=
  .leaf (decodeClippedLeaf 16 2805428477630914039519337007776771604322778798124424529468494645367631905162976750820822992055335781568570728560473813571823416900388885223866864124196712828684190049824589778418462333567322653192922228315393095959441400238645731277205981297127696 (-1472600231411169093310690629/387546500000000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2749167157947353025492703427894066775309992209099250102751621840613691697347031835073886927707449981268766920653885978642351298243735417306203800454364371639318674626789210837290869088383977597911002754237655524764258186817079558957370675616366721 (-291847113643220458627332813/77509300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2062483310530265422223283990630822479979898273773638001422453434467109835279117050687338611649517055172915545054450673381440408042771820680910084683223794318209822574235840343380970159674508750107955677899942664486975725611408786185269008048795934 (-368865346120196389842085077/96886625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1425305589284535309132037420659753233634546440127765790768362352115934817530586237318122169295938020159254766315272253693824334676031878244016816032360197368376276870180027054209951265246842893212384865822617459072694237907975096888592436817834267 (-28880383745748933907839333/7750930000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2628841066314702595657913948486735219944994040041115554061696442305435597999251757303400688176720609643185250727945143649230502817009850150855989174209666852012225473394227351641021596347469417489642735295851818398713087419152399080782990245224736 (-1467245697797899455340789029/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1942450845955043936695871371054753144292559103218910774702253726915048030774321673915875254824370711311912573390339739417920437722410100492033462623196456417251625463265033302178439745980462932193100252288727669608232457649589705121722433866002722 (-295577052673515704662856451/77509300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1491915458992474657275581076046739801646357146628672128914555360659826899478228545835367816741406422015078415278576311001232099937928397600189796428954622462682326861454718901596321457752387189828222360127763796277634813500082292173167997831098652 (-723840947793564728197612161/193773250000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree71 packedTree76

private theorem packedTree77OK : packedTree77.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2953810969303985859952838762972851023047314949114156095879409376547624647832128886721135365960820676999735895376656437391760586746378645694827505717270676886273093285589338104418937449809645718611858680370515509753505177224579836627816027157127442 (-16751487209361513658245963/4403937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3208167458997806597419169608878474343294718339770030175908592238782610561988609529633162092269333854758252828652007726391821073600445561872851509242782874781758687463745495032248908239772631291161636181158438759479563764390832325628078611272646948 (-33560912399565995547092949/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552212921672263481628330692764859466684978098326784964499831804090447923039918428404782301525430843540708712992891323778019307392571425654595640602429826245708641291921951912930634182881179612241915961508879242316699517117489765905796822979494181 (-16656139846191627035577297/4403937500000000000000000:ℚ) true)))

private theorem packedTree78OK : packedTree78.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2287441071575078046283221193911740672019473351994565587868328158940949410446351021171071629185607718273111367281924390618148886747611729632719764882099851059443177020836518174260623504592327702708964989407551582724852861557217510456231056414670978 (-33626029188750776101141443/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1250044357479456473009403537931191247075086900950902769264745189036645942659137757325573281877776872701730450475674752694978370353381426973177409646328679917511230661849355897976979291386018664960169077528291167238031515031382269191125334709612837 (-131771010160749849820605867/35231500000000000000000000:ℚ) true))

private theorem packedTree79OK : packedTree79.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 681 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2138256646978727319345017786621120318792730252490694702316952982085416619043576677427792301666846510084520141267584725888025249771312903698892865755778399360272090408707868972423323846588858291631855815916931088158173655597342600925554096774017318 (-134456491794512299352004501/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1496606276911348899793036432121405862376834826157187372021585592395084944005324351001404360757643304929274277679862720362712650225456718156969989305374072926059298597815003623318032562273447690233677629592008533285072847659902529358276355937657111 (-67089343401571105408843419/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1200781353365585304890589913482826078240100097965964900473829004969760885958155995229695828600006468975511025041722200562760462039104713355402068276563923360608830962151450288596625096005964724796008317959235798706414364887840290753556799681446181 (-147273696040841499129679803/38754650000000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree78 packedTree81

private theorem packedTree82OK : packedTree82.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571752287715111125192363172872621646338592546502600596926527213247903444988353398988121338639552899399221201621735424854169795259979773566180789240043605856393686201366654653301364688159317360121826076481578257186953358541066123451011944469045377 (-728379780210064796825416761/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2490923919106310519952234138348525630542742624351698837471494052911570166625243863886550083683101969016146944284606702277299241485784424553345471048002997700869980698871216792604080751809423729922603208968669512261656348777282715411576546428317978 (-738566200717082079732318477/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1418909869472285695148585461340683708613295709860588898854948488119338039443643960541196652824290182754411058516764767177895094936986610110574994417769039940638964922616931420890186364099880935602064329885443876924804815656938652635283525642236178 (-1430659438105409577119072517/387546500000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 681 40 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2509947790330248489602361306757487390362770286334570334910769119393856520797784888390545428831043472050432285227810218073224082490459884947370584024842105829712155281805157021449446336471255475258073615921091617245165046414341976215695671862776102 (-474323683482271467955443/125015000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1888762468199976197163957720434730871260389141908239700954776133445856077179289803281938096733094961407199245319767123730567387588182261392955221976275339232503311842375120980620259421146064357663524524961317687738531897085530632839222680350535959 (-184828002097089455660776713/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1232395946560820071092690075944516240540675313492238732999142117706570298928474234912467142705829254550976401320562367813076800449252555346250843106102880218247548740718067367179001069068604128094735873564387065500219953125744064786560048732430629 (-36883617643074708923204091/9688662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1177840336225507587108360302040752706395050785070372529146631210121192409422613411528321731183132118944261568232354094406636367039890800073030098010985627231295602790488420847875873734254080656910228733391002354944774871445013703276665161748853010 (-1442514274090000420006522131/387546500000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 681 40 4 :=
  .split 1 false packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 681 40 4 :=
  .split 2 true packedTree82 packedTree85

private theorem packedTree86OK : packedTree86.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 681 40 4 :=
  .split 0 true packedTree77 packedTree86

private theorem packedTree87OK : packedTree87.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 681 40 4 :=
  .split 1 true packedTree66 packedTree87

private theorem packedTree88OK : packedTree88.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 681 40 4 :=
  .split 2 false packedTree35 packedTree88

private theorem packedTree89OK : packedTree89.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 681 40 4 :=
  .split 0 false packedTree24 packedTree89

private theorem packedTree90OK : packedTree90.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree89OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree90 from rfl]
  exact packedTree90OK

private theorem numeric310Signed330TailsG1S2Grouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25003/8000:ℚ) (12601/4000:ℚ) (12601/8601:ℚ) supportGrid310SharedP12601D4000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP12601D4000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG1S2Grouped4Support16 (p K : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((924517999917/387546500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((8006942047/7046300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(6241486633507/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1241486633507/5000000000000:ℚ):ℚ):ℝ)=(6241486633507/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14212172897977/10000000000000 : ℝ) := by
    change (1:ℝ)+(((1241486633507/5000000000000:ℚ):ℚ):ℝ)+(((1729199630963/10000000000000:ℚ):ℚ):ℝ)=(14212172897977/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25003/8000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6241486633507/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25003/8000:ℚ)) ⟨6241486633507, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14212172897977/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(25003/8000:ℚ)) ⟨14212172897977, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG1S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((8006942047/7046300000:ℚ):ℝ) ((924517999917/387546500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG1S2Grouped4Support16

#print axioms solution
