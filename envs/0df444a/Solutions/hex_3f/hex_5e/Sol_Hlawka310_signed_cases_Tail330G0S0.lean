-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:32:21.421909+00:00
-- url     : https://prove2.me/submissions/0e2728cb-4c49-48c2-9558-78e58b29e8d8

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

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl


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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP6201D2000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231492544235, 10231492544238), (10464686876571, 10464686876574), (10699569437940, 10699569437943),
  (10936126978815, 10936126978818), (11174346547674, 11174346547677), (11414215480066, 11414215480069), (11655721388217, 11655721388220),
  (11898852151165, 11898852151168), (12143595905370, 12143595905373), (12389941035789, 12389941035792), (12637876167367, 12637876167370),
  (12887390156939, 12887390156942), (13138472085497, 13138472085500), (13391111250826, 13391111250829), (13645297160462, 13645297160465),
  (13901019524973, 13901019524976), (14158268251529, 14158268251532), (14417033437763, 14417033437766), (14677305365887, 14677305365890),
  (14939074497063, 14939074497066), (15202331466011, 15202331466014), (15467067075841, 15467067075844), (15733272293096, 15733272293099),
  (16000938242997, 16000938243000), (16270056204880, 16270056204883), (16540617607813, 16540617607816), (16812614026385, 16812614026388),
  (17086037176659, 17086037176662), (17360878912283, 17360878912286), (17637131220742, 17637131220745), (17914786219757, 17914786219760),
  (18193836153818, 18193836153821), (18474273390837, 18474273390840), (18756090418936, 18756090418939), (19039279843336, 19039279843339),
  (19323834383371, 19323834383374), (19609746869593, 19609746869596), (19897010240993, 19897010240996), (20185617542309, 20185617542312),
  (20475561921427, 20475561921430), (20766836626872, 20766836626875), (21059435005388, 21059435005391), (21353350499585, 21353350499588),
  (21648576645682, 21648576645685), (21945107071307, 21945107071310), (22242935493382, 22242935493385), (22542055716063, 22542055716066),
  (22842461628758, 22842461628761), (23144147204196, 23144147204199), (23447106496569, 23447106496572), (23751333639718, 23751333639721),
  (24056822845385, 24056822845388), (24363568401510, 24363568401513), (24671564670592, 24671564670595), (24980806088083, 24980806088086),
  (25291287160841, 25291287160844), (25603002465624, 25603002465627), (25915946647631, 25915946647634), (26230114419081, 26230114419084),
  (26545500557836, 26545500557839), (26862099906061, 26862099906064), (27179907368927, 27179907368930), (27498917913342, 27498917913345),
  (27819126566722, 27819126566725)
]

private def supportGrid310SharedP6201D2000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP6201D2000N64[i.val]!⟩

private theorem supportGridValid310SharedP6201D2000N64 : supportGrid310SharedP6201D2000N64.Valid (6201/4201:ℚ) (6201/4201:ℚ) := by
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

private def supportWords : Array ℕ := #[971794901732771227606483315643845076782427511836527631200980059756623656622649778121320332488611350568413253449108977735117456114122059951076138477923462985779605015623984552971988788479143616127237778381418661303154872758318071617246350794312542785304104533895243324309562200552734984082865243675892993129277138886865657285283195955793365329470243419648702680456834188826004018020546848459366537315059640154499038,
  431337953561005926159640033568594440588725014823683342106236874181961909517461197995104993883962444237740187698194539318071495504195308865825173027430464946160004340099267506494774736592350847302981439357557436240088859474715211965635609934622813122157066573643573291607432970785073162156255368856236144285961590396751583133543774543498744376470761001065007798864663857673217365607555282361869080991988205762911636,
  898262446728338248021386176363209088946427676027032974024357563006074783249457483704482601522170864954764098455863685101415140832238891497127473815788915541065380011831337701231661151246725914124818156579255200175286420034529138752211151597676539624812812560481315381158899835259399311992889425462989206013862607950541474972795526920869697434912843469955124588269665871451494939980308350386523908383785858328315030,
  954768955031853330059903000215041622944970630999428510877408134552947439227080644418552910237849855410514981991573418178994079114900904784961454412300046113711908880840215318976845605471555557372257710260660326517277149020662760278794083383526738776908982199482147761471096317394160962267976222721136391303098828028609916409401964581007274236511378765559084155474752566412416081991480744945657135148873354525423282,
  848256753086303295330146400045836498609079018573557057062327865528047202453682317606226245815869887051368424874576189820404767407343027585766961916811533038987128204733339128102015346187370205154302294589997929578520007824651109617697241555076554549306503660288513213956041881585242516393270600944114712911416729660368684172404430612425018530507680810979291907757646641514798993613462968343201721973741557954471758,
  1037800292874833652412276950847384312704238861846006899657747944684718608650895540479490577694618938306964373247686803937378722081749219947873085303513580012249570045871019045082567505178294103121853749896057839854003363573662570248852240054646207516539098109290931893953301039370368584120537301220746324059266275819796725126922743629905265344299489945882986966315071571236616938155840612799841200196451206628134878,
  981967533459117854123940793420697830421803481396764204474770852916976524576670251250563738693051422515836383103152477043636312901565560163591938898831354566960888667996028639404088882536941360568503060867907997035412012253828753020278861051365560291447819114019199879567959190313062444439050304060183076321849665729103815571077802354493840181208650242957103554480217161767775108717029767344779433525436179566685649,
  949092779670295458369997167876742544946741101396483247863667255173607952386448194001315402805570418566243894275822496441947882461817734371895340407057151135780086914676531835300257662682964255718392210579453946806534906422202479969786359594587119019717009620545104990623027654445724125789806857380197863017216941416838368763189210063197111788382458677971789614893933737680306693796903095553310797057001435013793557,
  508762603505573209459937649290647370145834753984183354106196413909435577578040173556460418744388122694850951378114191843338748527518163322096478640806068365782787104652302225086652884501651332230071369796329622441608750407810285586946036886933010019656814108977738811485087897336917410390265780480467789157683078342948309287513888797025989885229144018210415613308019726539704742432159119846611919446726249433934300,
  484484035541998408493323429691260926234969639933584627227491237190220803693538608975476126633041354292579344512989961838457569504080177475520844357143184326056533437707478200099758542913325293105463682544154244771492872633352539806409031444755285865567088917057735074587639604698895287664360598512718523768506436214194945949325067851413798999836272953267082103493312289772747476904731344973007058120466441893774243,
  338733931351599976711997132758907852465482609590737497598740675173762249786170664077011030921344532537842062433031875676951688133844783959547284116553136343662560096217709605934258644005200768827761681694500416876902802949750419778577816120677494718881567389936199541748744925226964494682654162495347567161182972985852790831174412631328035320956216879851037093496935532223939902341452661280468184945525069363216023,
  690485199431407140728055566213632707603046849183454373201159767391708039634768793707119443053868980204799183271117441790640968841901850907045093964471597519490211649267156729894285223278800221588983982283913493109642043886749417512670965063290432565539707919880172889563083859363805992832790864036322385719630661632947108931718434636388301302690721167170475495467231965120806160705721969884712422372809310260978446,
  382897419733806162740113999108298037311996370441665548717342175219077430290093415051221102461604460161303567307027080775836320632028277752114308479132852528186866446373130417471655561633797097732903767026842494763605346048081260410065367024672712444236212923952657783219332906367798375186313847585581137158269960246311459896097603125621740971220866704285197396442352082836845498867591144051257622835442651860598365,
  458065086411148389446936716645898908944253633254554163413552197664231606875903952726162210986925289364022141292293823617097454726071236135041101944999673404494554578959087469235273253677919254880494029437718252496354859355769340114219357288386959291733630330393350070978320905619770888671197704131575730034941044473852880008118752352994570039429178987207414525060263691744177816019827215789482230093257381886775644,
  714393514659394799818098147883794512289643774041757361645540471479021160298539595507806499397917578429383916692017051869286022415268641211444272500964359508220299378820567743113516451252091241763311424104023013444215633146950093847690945712719578681160379300570136052901359513650031034962438392056102491289393736038203799452073577135298777196494653901679592195578774651459712478941548920315916339991222960830630160,
  720049876602098911508119377944024960529780332875512068041436906697957553626519265839286658023725860496076325351931790526450292990672222126666752430714849829948592007095048461318333273613680120524964355009909506279283197871178691196155241995052235239467754490559182995137101507154874157885830074123113547940582481650234181693351341782964096506314419097839904282298075074929296556558807709319441210186823025085775342,
  508100281626367657065666601377755429397620926146713523860208519178316665234921939029647282720079293856524759720764893772167291874758150783964338070002811311554384441981189526223930911274687832228972248998066487906031218421954812897715988111415543306455658609991915035732580059804356937588619176217813144464112036417202538335887798079975141678027143111673813619075025329690070702164062237271027865762315287759646735,
  666014031515210651663929867535526445983613759618767457105182510508610390684408843410224883067617058459929106853817422292969285205453281292424906567431323574417136605704967158612479959604546104924633852308916010951587409124988861449991228881615666467540749893362568062482235824653261642738304216904189033999799109514401888928732832806818366429217005026702804717199696541174562768806783715861271540195460620921230551,
  642444219926358472508914402116397501861830164936824448726160208276264468019196565024887214773980027603899899491805000956553650054497194284170892464671724062696108212143683580127895294409315397817330204552407518960964095233688534331733514428394449962677440217711593058889939201411132309194806973402525884782081385717796947618197131479047408629679949881296658900554582654196768295780520551173310468704122248887000967,
  548481617059207158807491271079716344751192000572799079725335650787056640116785459533566760487474512747456657132226839170221344514901436112243713725625809328330480733920160789453329395834789052572589660860041061466032346715549724567200421828213222451228281623326261186809411850282764222012638620176434389013782138468886535291815052617776901856329449701978079729750213848985356911205580721075592762970953058243624027,
  586694604296283948652791160768832990302151664676061121485104579107451846226215748678768070425402862136898105243183054626652191346884489618434208304076299043149824501260703171527887805484739663987784047027770827069767759066228161723532056062815644806471664194603713098295260661215059639044616713307578529715649513152289406065748921071751875315919305077027674971776653738505839266444888178308655740797916068790984081,
  899376408077849004683763579918020998349819433906328594176526592664288317589648987127612114076441415849776130918687295028560893294909771139599228998734287467540557630750596557066622953290584579305067850977171393669472957888090416211348459764416779474203427221156520459440443703134120514923566774152698813098209177311188896838468341470859498163579783685267397891412552409868862886205803780225220695589388096012953030,
  886493640310432963701535550888973675889882121939779120131386266452580612426332887022247168889258164379023683344752006651971440608063177447586285245123622485620864578674898573250419195926379302647816530179625072569409916297059931214503985737394160738158132872281124573679905372447923826410218759687327099085514874584706870019620806785356537963132838753314917116268419211105241904784125521005592849533028356718732247,
  893860148901861767467587504333836413259776792026531369789496302627512275193538838694267581530434040274283706858498297291701382754937194201953659872757496823426035844199193767332211184708599152753498797619347716648326599013015096143155761144854626243469188863289224577109745617320308922755594380008859433605563436488887852638668667170454136326948756180292084020530129164697458564388912905167432927878393863676914562,
  386705045278990022832609419338134799606325270557614360260695267882331216908838935931234622374371097395213282312186211151411271027923494607861615823929994971026427016252382440743095883514723106085081585806702066926603978485914482391631383962787415858281179897176852625082268609059974965869999144818370471190974813641872658293970754951308745977889627892847566452518933665616245366213065473843926896416417497275011579,
  1003559160638058532771993040271724172866046372983461981215751804199947892354811077977648861647522365778862050210452845412006391560652264167875264343718579584103240821826377722906242475218768524737105183371316139751806076440983946889210814326042752911632944025773411830048887743357437587816236565470577672346520243963746385904980645459476055337832606099968603323154879503848835212335607156065032329881414374583823933,
  663308578742327212511817207026175671826358181477678368606343261771390436738087540350110759001059980624752066029701948135803404829643973519624567994757431192028156312208139069367912644943182847548680405250460695544726082256517134737006547569538734437202216898032685321594630279740096320497265295732056926451718358704844896246672010584969592196443059249083404436177442381677087313175676284993034628219128491798226769,
  886834029615922427762363937907932354172969116198404274745666186183380824103897677601663513162043975244094822006347161229742674121719983114432756243623894028092275078939063911297033747612557202112277180417373130883690046667524751418435211587685160050307711602457239199766062661375618659115860918039847002522078741666321735353447745951601072862714647248034570240670594132749850164548694094442239236582500054306453507,
  924496462667933979112703534252373455785289277386852291325910409552926844823606660730123537732581692676854082310246869821431423448226835841177540195076700544992218125159132491658448715593798376724153782140536616038751664619995645513138671562746490356388542697536023043121561282830887905385895456394595651266374489582569361736233892370165346596530179412622133253713414171865471486867168692378351395049984390316339650,
  1021363134725245365394881779430441327931753638115616328214758510732717458444844293067880059192857633163595680681037455239485080276503014214877985096071832227115180731557392102563809757430116882370388545523459338612844215685437937749936148545064537140108784135803191168668522521123004369083844085561143599381011319739503007235621267982481549888618253149030087578650424625870036413871739911648717426464716089083622360,
  572639035860699190401933292031298533530968072890269434392135395668513174486999890198530128265850345448501922612342147876864948527029507764441372763963972476986546970521350245872794897761737921978934746759766882606952111434102028730497067567737814805171306179897857990423798093218219591576915679302488318899876446459671710372645512109360508290194137616112336390708065197485261886802114873432581004105102053094370078,
  705702000067772966359275951969918052714585070928799695547841640066528245886089308058588009105260560487018537995345828571045104862228412044695493138102909828064438730050603483147624994907365620126252446733542225932375166925736044772808138667229572229746364890242511867834474742658964137493548900915117506378750967691628941220053785413194481848742022038689684490472785819398410459802488500896940187951455138443381722,
  976878696580146757212663531319148167536878479343380687030768117192347001424210018525908661506471952240202789546600837275498540696275588929240733197118647551229832745682209005222216174977296831513972876737063810456539353181481643075559208449667075851135811337389013290418774725299139877511351666031699210905309918542010487692761983547351035056718706131582390765613011342545240856194017432354820449303126240152951835,
  802154240266661918154004038006285622148463151266262480283236255067690458335575038772809007877713275262138141406820092015153624046013994967037188775689135052602189228447615077180733908154616521265786456912712715017562447372972284162007730385246346874553217467435342367561116630563216513293092476812873087522415988491677238337272541826423403491943850023798181224832223935706426742953395908336709046821398629374690395,
  851371400076719246187691169487977080014587782567508168936953281952659676742798699425322452025388813223493854917137251055463831431577042806015737882554990266572659449670863203772627287365438316778644428567093841742826114775504984139048203144508768910427937502316557719549386152945129790770631796241074007094640220802406029755179308662373595180453045815575890864175013734308296019004038096829193627684057975491610067,
  973269046666695146599641232528786944044220148752781314366278152148916270171445973004709381961838844871055843714386436430089038785020617577858558883307607249743569556812479148703440767504452244852973085024750161588895500080907615215012732611169442536647823208738623778084910745877130932313975163532163815655150704478893411586639808764243414219031910460653443428926419340772715667313854251499017458622757713845178253,
  495877242707033240557702851878937107697073524872139640054323582560123024564018983228006012420437194622401185636964337269079255447080358514654526442078993745217198362673297853185280315367206957579456910511514732410904699521297070431234893500551768981507354717444651833681220105631226032810329491220289073197308892877879305270326730284957611753175430243222063315714553658091760648618672349786351491382083037330247497,
  1030254964970980369661339660848539864681009094243965488363654094777110794396158885740396403731382886042349280768672855603614725871419821269238501723994451584379874457422717483412844772015971758164993104771625313744286973296534754027945626249145379645813055132339886468018392440333990992561267231632093318642477957624510335314403423752726444570460839372957737565280618408093258648380832435540689158065138043151482524,
  1088104493031698396218958754981156680071958985235362477283618006220574619259017917483071641549347328562461128675104391564502205841193398277167890988555730001475639964414650918892061420928938286188286476183969177852796492481520491595433162102960661991651604241685550004561861160190846187910288668438831714041591799222205689990743137754551204998130407264910918514122335593128429963680378770603788959550379902844046783,
  917971348539558348195089031654115191650916814917038446408975817382138696228745899816126010371338595963362245653849850670814661482433524975007892245630209125889582232935443778118440719660605832135533173841156400145690921795746709031470850188688029628521915857161666669707489048585406521965859071610232764070149789394546088801616170492812717748690759898857076675050117516379828748287799965900140128744176739052744237,
  357944365545568682321422512840014815089659685479574676409203347138731696320244389217178345622586714740122294208153848422507755329666361750331402549416040491779599420877978525454208526112001555865790389037673459934663241420711518097870792810606735229963771778022100551474468561713261664021849726988242683216569397080809401964986369615037827821546953443170166393682984875579147601445881307958113373675518744306370179,
  742718215568371371625901737091838141553820728330968243639742703723776988991545106919631925694802547576544746459520382111579904826268825342808853865222172325781196250119162991729333770941248587165122887702878493130033563664998392997273783791984109358248133057194778902123272461468198575474274249649169516337385301928557484434631816043978653862380741879371404330353983665610133422324800406157961237588728542665275350,
  729436699355178370813316560028685989001346931761095382153136008615720837350027972191513395527481845566349603736900823878380718777727215946728807107399919627645065457792647137180927682700357676404878841036077717548808541484566270580267968257074384459522986929629009948391508503076416412196220575001698959775653665067580343098991800414979786519081067311377769236374068363113843690065791520481674604730869433237703921,
  1068226663036178255854182545558809816400248181078576580835642058002154883573480389078540811572960596680796648205053170105140577031673372029374751483449012820217118926739710710967201406357238861475129535963403709922823660431316816225211838973411725418831070906037942568964898770681488982776560528394587017209450262130962932791256603795699569619954293128390343922817702859557509305996716145476235019831338898523268562,
  1075342099786421409017736748901453574811680518476500674418386690992252230199425336512211036682497794821506862509882258546282512676269373954494852503711032972582822881261399386072875687091986411099349569526204874691020843763438385523076990829033185766913519814967569587257815676329819132166147889690935071879961483742383926464097821973101054004404469898731638160001653595229187788934613153611357823264394392428032836,
  581132973348793773232815331519577324772192229433959533482969624199321216488839674745150505309781749377608523268442420685497101625771240854346761340454773997341987096537522906619642642591638417570878884433766762278296953776248661575844935172715481526441051949807568154855134832251228928058759598503047188435423328737453068684286246630051098579094220650256155343895278948032596540483956753762378223676792617086224888,
  936102766330449486322578620310196359779622252993990963503683739101577698910908460397122302301348675439055416465536521054806027205546513971072156125632738218284221188258532727109144341786354713297894417840509083680482124605937702563971522781417790117466156921400728309629349016576393080945050624052994964911158935107132924646489193847858151368176498538815150407489159007814302217049532933064538761436767345387847495,
  1116030125152564250305921525304990690191490605932988633560011650709702433238540786710193843285985411365884187014744423519119065195740346916510470357007628750272063076338199462769411050841681573829661989198464796986047524844196699681783123622487921410069457246913282598564138014330488150751070361663410415889509724546570047426227108338980887861841398020775717283785511977203657759463402549613146264675890705371086546,
  776495721779266269839383540499190163696734064661900412412121398082919625956221344959798543270557303988992531421911341456995063228324130616597522020534030188132359992189353001736805630082660469146459455364263966294725712014614830197869545999896603168011739211779081876885444957457411663864910879927142182602477661767188684748995215284009379140031401080870499307114043174234244022774888175491426843351176371350246894,
  1105679962290384217689669826377750041987123380723343537472927768143526494624153059928053448724801625111241486570530760235022087197983237218179933908343537118486341405972440305096656965751015747428080117519642213072604050935666816233051493210888178285681149249088603107175438548703486567081001671571670806697416090616164549767149147305104284821924119164408270346654364689255426353016653545058441807372679319389871706,
  1062608834202808837138530553942805166619592395849016640631369550455065956315374945948773521672022960399332580886695820079938084674877027313499785454542192493603844850073195961694278680632388984394228805662380881424191895317486482577416257746714785387540823669951347070894492069198508171209531113787092230208835659343219030409542332776985156845850463850665301252131734129139523280471884422154205197910106932016622415,
  857274113898868613172205178279727231826016339398183959071282392544870416661630487704868210593002659906382753673883681449404744585300293321667655951472726526089778507355904660958003237475771296501949507915825439353904424601425263477721610108059149287561894332494558128321470178481626018742328294056474278409389258677872712677784585122444642898029946658382553533125409648178815899970319643270720829282302448990424842,
  806502883670231315070631941259118802651783318347448015591274631658128950926830017038476730630429565984593721736657448306628128614076935570249559588784356250516797697396422333545254104625886360441083477607535713411808759927904268888341572215713130094666736805164683382016308657357312679462313173539989275872397029779854031983691120112635826255982347277474938027875995165599359088690628479517947680969131041613210806,
  1101065225434272699714986502665348840726212058571928519955359237161461201186092936494097509887407547476109936951243596284249407278921174792379723690964976330541348333870350906966445739158844255667882565378675194905156899199612900069570946499740256962131587138961276491402446600904740172698817755725085300520438132300089340972055075757878698137766110825380753822133677014010473048658499403916903129732042637497422093,
  679859490576779150104849417817331146089670385431138947965483940645836590259301439303275786725973302556888223504103646915119855046974459173852856051062122461723248307696213658509103403117432054813380468796312994694163449316034312069435568582250549813072901648290295690270193320818060328734058802586212169533245826290366836036109203401017395143176292815565138784835422990125489226886831196681493581236028971424480542,
  883511822228643340701266643574537142971896539043301421940772619013073526637244018982624466686986745686719003060911790362132583070763906423254018893995224626573003694709400159144820492337912644132504577908795423708830463753093527917029001363328724331482736194674946298877223054505717054413699610161827708336638228241511534615073441718253383924911798196560205911216300340462610835989722229118842513480214077175859548,
  1046683652644452446900644963682537114118258828233924354946209644887346160205377176084221726326945872984434237404175057377408965924565155342627308955254033387953545368442724926881494755235598251321604980319347097938384896873380126408131379604426868413134868848001790366029258857503037087865304377592148685353184322335146511752459129338394695155395685125933000867250724985582523023597398883891289937568732354075063599,
  1069131657047860655863204081239305110613638223785088068554830472947991683110497346683344753053816444210414269623407657424183583223217137748576236503121355786862261442300834650030363286179197425055880757986002928214273388267634578031830887122954935507684533724625994466561613167129271008149818215016093515897090619321589047781611547042135904472665697192340796774937276969834920135992499777609347255892597758921101274,
  629008262767454704644817278894024860080231316964006276735388233838077095759274470054173649729399007929231361610588332156496267100025529842630294248060664758884870130028317776483481711436344150765577654379502961815789563798176008963231850129089421999671225018069069881395956897980708860375606585302778405407439302451307441475125892474089235836617151680134184259878342884262518537395785402763976716018041534262817805,
  552253283062452185578383291942203024076240350496302066916659302714330237935443462874789665837576751053871635924079586654098823644062737923291270411723767509374556449383315312372004149781963848565143921249681246171309921822539950537964571066102056914062762108715011243271711618273414558792608229939917528524829692625313099272901362551355994961589052451446173392368339943303190849880295231223907898303690465692714082,
  383378744723577975344442547580256081243562233388472052956245560944356654927393374121768732917363091127349982359965687754421427947672881845393479402177742862293761289898437535652575307845161660732784236156790098308445174622265888094162043337253652078641304510434163726920541244544415884]

private def model : ClippedChartReplay 64 971 29 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP6201D2000N64 (by decide) (6201/4201:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095481369/10000000000000:ℚ),(6371649/50000000:ℚ),(346261/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4862547735447/5000000000000:ℚ),(7182693/100000000:ℚ),(6371649/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(1747117/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4862547735447/5000000000000:ℚ),(6371649/50000000:ℚ),(7182693/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1748602933059/2000000000000:ℚ),(16192457/50000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(717056720339/1000000000000:ℚ),(333443/625000:ℚ),(5802517/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(6749121/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(23741399/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(15245853/50000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(50975649/100000000:ℚ),(36376989/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(202761/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(797569258699/1000000000000:ℚ),(42604323/100000000:ℚ),(5938077/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3313174358823/5000000000000:ℚ),(40733677/100000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3132069/12500000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(956318226873/1250000000000:ℚ),(15245853/50000000:ℚ),(15245853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(835671/3125000:ℚ),(50975649/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(50975649/100000000:ℚ),(835671/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5228670113533/10000000000000:ℚ),(9202501/20000000:ℚ),(9202501/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1748602933059/2000000000000:ℚ),(16192457/50000000:ℚ),(202761/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567203291/10000000000000:ℚ),(333443/625000:ℚ),(1386223/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8498456324333/10000000000000:ℚ),(4018631/12500000:ℚ),(5938077/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697159857839/1000000000000:ℚ),(53059599/100000000:ℚ),(10218811/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(40733677/100000000:ℚ),(15245853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(36376989/100000000:ℚ),(50975649/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 971 29 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259653334282444688454491746496757124119914808862891016748491727886039425356687165445009645054185244260443716299851841354079842730668503813598187624869299192764509794302365692764525333194909979460107641253302798576450749211395526022097744716267776 (-1877180866518596757/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253766258946152893226124373199050089134759055260997725021792256486405823642734380739573530747534476672935451054114578280249861568916835141330686924310916095039189451900921379663623742191705701093703716025706036516032689504642590562562607866085632 (-93689528144837967/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259123201088099824058818161875782547280912581711283642264135316077337974464571243196492791942244767649865770510917537942131048607320740654797960764834176251911395212037270450862888141954406171967876149589978757674307348331750975275356080717070592 (-9384377843629101/2500000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259639529408814200176670357788097586873380918342066123795920977766709345965597611597659619863525218954673810752433194526959842586318143616927787185622410160701031528738769137969768672371715100926843171223402237382569104264376902677054201195647104 (-2346466137042369/625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254728432591272431292189495501903477358846227265730548555838817653061001854761139612313270941217917835088194868190089863680563891056968115841559186701304827828567360320868407022627349076373208405001767851813806962876937327263947983323016319631617 (-1874344724657370417/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259091554066475023180919990290465300599875952380506864184117685667438834017709778222351375322558880520684518141712162004740862739732029601274509271810677380891929463577322238862853158414275869956047779037630069410309352779286424763866438553288832 (-938428663824696141/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3249586065070022297935525417712250101236858992901726158881811194535959084854773094954259211952230503485988088601804592282742913031869861393113683887866063224152563350074820717511409595482873992599310626483116486441926666511578233607618103416357122 (-1871383326895495857/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265229331117283603136630018819358987802516631603646804639337702991006574241030131320629483113655817565927069031514829618869499634379779641623091360270236750229237592844598139477752373889707962580338462334710125562683652956331136418265093390631170 (-376078400989279677/100000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3260304820130081949763887698082936745265086808129295430077924835917738020301466131920273878847768158266727247282863710639383134243959262439838419545419147488452065579117299933360618120786811654707198632264616214563626403073037861156745686452068482 (-938778007075726911/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254022769126367914519909937369096862273624100851181717712681304735749201804342780133597971113948120596651298281607522265960525307004831825998012035342544651966194580587791507307124024822068429101579281975713193023521950656804325187207650730139778 (-936969157853044749/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255199725767633902134232869746100742470350685164743947553897679689849126980071366931343275117869026220540640799194921018667275416647107604611199301476597835651456115028022395915148127920765036646852286054300154070087219025532668005286628755931395 (-468654026731950021/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250250001350858250201272814409482720739581695171340697652464610456483356575086399104221591512124064772152825653219664277097684253363433054923556558572929588617968529619565366663018994567135394107931027303263091263702629024143919769183389464035587 (-233970709211307849/62500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3237961371689688370219668368270801919627652416514067615329259468392060785567858275909916932476536889292420095502601804751355005246345514562959954541204757842003150915269801253867708798465237167802842308596709271228917527004016559533237649878868098 (-1864688858275925757/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3250814021602926705647587293631902955237167382612301537134909618810040720463305295503548077316401492687273887154673274056591824110336076944298533500023115730745557299697561584453987684710488107749281795661011565928896438210881527197112919977259138 (-1872090437105613207/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3267360438948804303835267337140212180235904468405879351480511707887433671423893661200572921136448236455440750194793638543877637024803499577628138946475020938036477473412844372533185293085671213550853860108229022476404357221939321561628506022904068 (-376323850460104083/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267924667576324072828586049012202166107723304774678951678846942021534270163633441413907249116923800908692078014929189856657579849981762090596580674396669310204017869036083486934119332738897574248940726774512667111081620372546430126341236805501188 (-376388846279872857/100000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3228236828000342828987823491245489665280628480435042967085104880738384204334459073940351376193439962793673482525017907221488160934054816594441154100017046624531943930305946685300875265667043090165337758623841014046511200491861877155287334540988545 (-1859088617584269/500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3239226705569121568493624444350612932648875895520052331693642762051377248338826456417006311914527955477952922918412447943457983884843478242383198585919388776307360651355346007611227413624701157510090521837437920850621864905041952075074198585291015 (-93270876358370469/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2555849984935291106236015427662922948724805504139866374673121329563887446340578970078671329288427013146544075156012367741223957046741559458782856805492240454817076562706381480628769661842438999297918818199238435872018726896040542406195872274538759 (-940632574682554565169/250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195971947116314154485421061519391753390133526143212672041676036558791954437599906654858111759151005332710913101607275565436645886218001943503099201569876738773471410569438646509948873468092046307166008837501519133041787937159002615791492459352194 (-368101564046636703/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3191171419522474058697639589212263587688644762494889673233041123154847059182877251017306777950457702814287363748906695026956533836685792677247411423392501705091912616853933634056196519272797440546719071234741203981606760178649592341547769785049217 (-367548656949628557/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3212073508921179389879581715820661208324265747278776366356904985909434414717694159150822913810269670540478282938830733346584738829894058062323952679797779323009769471772384303061596129906937940041950777167505200493120721594752856719692073258872961 (-369956081691013893/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269474236920340151205204609505653148455494462644827665305675910214126421103431589509494859467103732300201302389432745491428369451931530946990589802031951778372982061837697360558245154771289387884404782600628589307373185110318096473381176450818177 (-375437223721320702003/100000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3259314203235897525033341187488104417836094630379231176333636518409849897979915493765396928810537602148029563411887757889121432973592327429710709147616648555854337771535988089962912231428503800186546436743508111293663137647959714599458025408200964 (-1876985579916998493/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3204204079778469439634713594367788243343640751158762914720377480303295085348583454388792344112583915047901017899488324120992698578514908921783751433403727356305271567872806967207503716619852008900384932365148159484546356301702865615006593613463812 (-369049710720548637/100000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261226438703045767991131069504716714254428559388111362496760729903693342714533020119401770135473177283763106555621716228451263359920513142502462674591489936621281913310449748399888123850296342432852357053254794422605992761175996187028114695155972 (-375617356966358213721/100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3193125356126759291406564268608767765998760132746766177463578743428961808823740606516104508490074274895916956341242615365184610437283092720609306558237619666841980076423822331660875190033745950415664367935417828211677994641124596379074834697781377 (-919434269950527471639/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2598551767034934064401160481874250372705861361036145266195899114164508737521777482748238518844926386209003573791646060143815847492333022513853578570618396340643175759367856596465381130983922547971614166790319950324707747656847059714369450733342983 (-23528722170204713913/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249710517308147968623808383580816865152562979423140466259760479732805071848414620904164313730292213733725408576564812755499534171122288081567360097328237457315112584477874555461108775182886679059080948236447044897305766401461964136195794634215553 (-467863740644802717219/125000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3201071988374075236174629719756901468415009496471224170701902931296568838592257766402400171970026696515629626395657510061978329175824923089101055867381078966026082549152232542870561607681292476378408347068002308978948949449204896962911777163055233 (-57837962117099751573/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3191534800262135040229819364124781203451319101017442125248915717878881139207233742680953549325289948846164728023177583922848088786023132581535674446084106661740002089641042108519415293620855933128133411958541529082473669908589038179233138137264257 (-3675905075267049/1000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2257351916916021639834115871417678416496510911451153395552413170450890651641141174481769167543076382478352142031358994451580568100724669374348534557015875901093002768259064756488364789568552449153157464549293100615152664288034349488817233830699137 (-37530905169672444843/10000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3235006998498089211216947082125533074906277080941683623653101349049721193130238363555466861515502926945910919964456171994723923234828365690733647453756721053939405800054271131443968014289952039428422885303693602087382703981176774545656052187037956 (-931493745983615637/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3153665531388064426081181738237829015950374841290287283871327237830937376063198677893255762708624553017698784273326448373517701128749289017314471518924651351795154706765374576641709737978101639547464222876329449088076455849262582791573868567888001 (-113509015142993877/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179928782531599524194173066708113708948204968195610885013146403940922096777256540245209057153291436127140369288163220586681341627631046937484780672170852209964172107224425720630128626824415031314376603884296149057142803012011900421184711836348545 (-366253757180349027/100000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269367875950140906306862101853478923636674384623870020937462040494181271555036824139367457278847025880604884706233150861758951997803726535611660663642464118666120450993170337410828339450355192109698141327634400209147141296094374318809896722153601 (-1882775299648135017/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2927885729188948483273185848786651303471993053286593965794772105160286585778075249986167310107568025810840879580961022138761607917698843404685076102869056719991914633776199629899087288096081093984292767701667489672594069042597932807128793134133377 (-74972854929672047847/20000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3268079282160986735724271218986501836100018118447426454089552976653636847746178376473176868771039350772535679657941795560023193132747075119967972911409782150147431979741985703114569952453602263501089692265031268671375873117789572359610958385938693 (-376406645150657763/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3183662401769247248773286516258081821965639338604090183273052555255379254148643665320969385220581644194420726138485363301129881151987385073443522985451775689156792677167476628940430016185732954086080395027954336922339615806343392769316762356187397 (-36668378718721569/10000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267524586710351251549158262067669649567150023633333517105465620265174179398835912700375601637009559555605409042935620229501384027021079511327166902561121442665335399563451889885175235729623425950720062107932191992955967111299062996024666015826184 (-376342762438854597/100000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3159839461579627111674808383875883767539616872772480179258882503092801536904305073536460838868277029231335959783650971740584188095531516833451533690701000486388058001267407777956614577533736344446339264059954439261609411152993016496667539889234049 (-373748200592057813517/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290802778028954365518087280136694024408117521792627043383512519124821921260741210807323044608394995003144390671608929413619364841462644871480531956646976752694627774101250546602220328405933512370142162391766250937938648753950990849667090911707401 (-188283362662571316033/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2934241675336983440561669429224201069102409517999140370349902109108839950597585225885488269017208479721707735905869692485310387350388071704347789608017601186205499811228198193834275220342366381464616428689156532046889550494401514866676676234739973 (-47053806778989603/12500000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220189967161083010180212965434671395434344709907669971075679566935650044978767898501854189574933330426363605633659511400896453572228448456301864870435992544663072294978333504892327616319831639087305018609347258366926825845182133635265407527846156 (-231806822742525591/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248365870522667496911725328877625992869081770884560652314979326409570898392672110572707057279296436847118915350069484895737678661907063973894103734779827955554294396546473344879298538743272486140889651261596985078156260131399986975850838178054413 (-1870680596861458932579/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2819362153337152270452586694576446643336357411543839455079585124645516434493218767436113756431037225375939178539148112325412878580143161287454163758725286213525596838875680073811667765507052554270857477020950337713990694883683747385854622487511315 (-932934479799516194991/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2462602673867634239825501780121916523678233430492952529018459229194181000282392097565064703236399555713282866579485132698268679807267204347012863459096299781713792850608867809496666826742527177470422348016987937702411143919470520736762083351036033 (-185361706893024119037/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1629961278041876358266474377456108135883007733105590609686834232413031394875612299023456452054363375682113367509509875808750924631207603908164574725442445430394499462697930222829888122728938008206334556747091197446877144038780183076780935493341461 (-375951595343541907059/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1301794478882929261246378571186514345868491441863360797285361675184912866667577047405278085613586680798815081138438773443758366071888670113788491396205725717922142845020828214110653018883197914907494694597547046989601866908222198309404833085313302 (-375345303032045677599/100000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229322698522578822900617618591397741141796445855637027041242955513011559590262641107547348371619674356606538124859829680081630963146998576380823232893820904730230215495740659662133067189372085352617426200884605315405804617090259608836203154055440 (-116232122312563682457/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174785841977858355327426067570267703074495103108924902897639304026705317016432667303753103901295799384514372011987629894175382863503476247937858066482741592553226778420794556607206017771125944794408739493797727966923169090014921055227285725814913 (-914153574351111549/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135389623845590594778674314041223456108763480991206850566296252197912753525452033891192405043003609751092930414302225599134314726726973667619206811342041101111124529454764622963457804032621288271588627197095490931079778124830551862717328140849281 (-372979517027357757/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2534761738118024438958398718327662522198627657035342410587236927035914626709273286690547201578082783173469391349675807571536163646206455556154949015876915299390854851057135281448667531061328925251561568881733522322051186560192813930960512085143681 (-1863314844613059394281/500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2607560931753970833305879643775187828599445188219582575566489617778991822110503399233466508480254783775411935208363621022675573107850865059185304752516291531946190271476384530752045814999688251134564819507849713933968824889631900772716536171233541 (-374644301141453103/100000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231191774224432583298255746272155983551353654371335593376761074115520801587046127554225785331107689471737459732505347851929671739080340372855996532565929332294075582096920404223132170732298101008721119431850761442466811774733921949346761875562757 (-187298386585779602127/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2798908175345881197402565515587318497282053959505705003960237419493763528349862549509465000216342588882776336020295379699619907286073834422064281278151554223580576602063564525906634192393236978624042707999277239937038722553892408066637366520664194 (-185799462698816913/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1904935867441583050386947543376089545884782574270173373467037923843409602098857093810361095656837648119805528567295430319618210436216177996654872014597923178179034510029643178567143289102087019968308413888226892257888953548162131179362362017460354 (-93442184653290969/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2258641813051744210586994232137526167504887903272171676960988020993470663959552084976350362208704383462657227252202807166917370618164143777486586499872628819845502646248655505979584772378765278654228325936723444596474411110804712224556744618668303 (-187559814882353754039/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3260334722007304393961963284889924146885839098934170606627210841041859328988789595398456036799120340854973708643856739188895627440319784763619943505442107612698344338721563195524044733335459008560833312740621293666529215580512213718052325482262789 (-938786657491479861/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249771779690750638227742685703759516640548052866580849384624491068979439123786003902344908456298570664605980313721689492251375050948499878893391856137681249777875826270827317779036187692224025297001244777583402715532641830165234130749815618908432 (-233936282755046026767/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2887892697718006239406524307192033042498713173369365457693362523261359440769724655187624549823480765098128453098041134903460496767875863360580672243289448353549139233548003095023656150942213147311948312139739545039480403238400221387106208298123532 (-234638048184738681321/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795506822114278365692067858889619652550111172291525766560113629169623845955960508470601277191575470087092511271314807164182004871268119785627915720670025382045839091906602639744063338846534577108882719982577717663806778066788062257840691702661389 (-470489906633749922481/125000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182723253611466201625739943751388548317072701993068331799821596486291051840315843010340741520417861867172375496141319898186268870097372081487868826161671073983765730825517267216118535571659428824237354424444954387293973190858855326599305953984784 (-458219525954922049851/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154656486892357639864700514369043642123925406349757932381199070454226062519656309940063809065229018557640789690336141276112415331784888535692866866015440995061400132513737081755960895397043129489095438245403523641456889267265515680238190408978561 (-1816714927750320393/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171210483895266359496912449497396004527381650124228710903043257360698592225745675227423235248001012931048964740664265562177798999755845556523720472042367212067448714385844634338682101094223518756949839976570609270228282265364513693801008213844097 (-934907016884141984433/250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3245989635019944552335603789141123960040556402073249767314028784637861101873187373287413555319043329656936608214817336901545201629553221953438880951675478326299763363279576346799708655625931748396881672686251646479530094358427583330549064936497283 (-9346561031156493663/2500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3243568051809691026771757168570961738295288708342492477251509896022512083776372487445466310242444918287129088637380219144350078149809673709089820979916295452833561351631319199372863751926184741640552985036028142667405883263277662355136327587909763 (-37358352102348081/10000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3226523538995063794289933100140311755257880099759653322174398818241396111389875216347365617075082964823279854483495685560944209834165350811979220790180352542091171316397324941814270103041598212691352004157729630917010317532035484979158214490185859 (-37162039892320731/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642328427851770859162170999787409204448528335528304613968646437475924080723198634616850925232757318344735162238812667579544096981010360785363027637893181372397500847690606835784147789335261544142448069471391019168048292371276389430626016733303066 (-186641683244655742323/50000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2903617959505247095262392154301811337858592075189950908676511274104192200303182366233545280167619059391026650189570088364839646313883022663600148063621885193100455173671945136859963796895696152694683905918559911544881746309688129808540783210152067 (-186575578275785279919/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1933578219250293195353741225027654860314938138533432558011715510872100116982559001027639978595727336298295789028799756736841360142351000892162768271401511732567326894390719820901853819808784227290258959438461147762535585145254359021250684927017240 (-1881300883404572863041/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1974913579329823150007035578929438825880281577873592500928908649370121286346181590885272284573469851564440266590703582514377516673850514408033689346077050810631808272863866626792899570697495468266062554493984270394575808126006242627277262518743319 (-46946118427769870649/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1031110027456701727726277625341141781989922369963142664925765080454237634418280335633947845017110287116288496694423769192692162711715648228276655116300816558466173212576070063767996714576315229938456668460081791227619049130782017560530496953733400 (-468994073954197591503/125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2860852518705315308801990846086489358813312488246141654772086929093703206623070744833963100069652772581035877629797745350052399572217432409666999197558789352708699349863854414729158022083106208270626774653939705629258507331893689122177281565311257 (-47057684465989430901/12500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2337550861428062294727302345261497808990419548908112550589818192497142499686400126112601653688811405426011628313488904015722187882064272047004438246228204636472145792750755969862344504145593570196307172951542715799357522952024775147844240148214041 (-937174659362457959523/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1734987688699078488859884549849311889672028471393787802991379009954577809810469726340620898295706252506235264097086860578102319829450497019737154978617401120361905844871862291578566156235858964690178382666609169411596515109839040886635925750915353 (-234582709138545476931/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1598025864792853119213641409688910802824633774225369380462004829581384892460535074056263376913508428211315590365145738374419648089229231307519276017000099645312843288523746023807201503316079466712315886837993173454427063980132519779529272241361178 (-37530002162159505309/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 890748636207757242664085028065603759874163909196307388535721357607958781346740443880757937398604652975058189110744308243086032212097349754003910496237849712009511542432091235573971365831653560516208924605034975586500792584421178358393769058447642 (-187098828793987623003/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2113800297511846280212876713206685557212069163447372151090250532933624896160968031557183932411046480458717317572095143297496339520315208485839085230477224255421599518589416155003928374622140209618638714931325539880097766801121966593998950018998554 (-74683767135380828643/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1125740300345896732390794973738704224616203760427836964927362606703564194470936886229022392807476228557447884721245342603971745238610598878863553716146618782196052300277765352294441642419379539129007990423375003652792502214575135324709205123399962 (-23311129148783438271/6250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1849846373153806707163716175537529936830351483784899703014397496868034608387730337052259327869362488089655361430392715000082632109222201320479556664255119646726041931811925936411666678445440970811605150718599643519846151498078748381960369522671898 (-23443113158451949317/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048764090559447600614373088098595408450060766444010639810937357694657999867493588707598411560618403998785163417487485907695377682784782471978425736419259594348049582132035776879610104664795798870746375413000127423302873024095306449346727294845210 (-93549125682272825937/25000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3076927130085100362291298949931145550043891293718779834158077175984809529121745878043204605366950439382718846121146596087449003342549399480763484041719866095640870673351756413598055338667120563216353687173608393716633438225666921984070059984584965 (-1867575464833539207/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2697681308709646228517196975519941443629846211078607989139895320085950266209582955941352827676156257400394363509287771234409809614440028157021283673050584491247440924582485278496284522755106015994087113848700969014982010604216454458460229938872581 (-188304057519729231/50000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2370455793556853129258231012644999633694652315817102212880767295738274540525679340488639177679080803663469292870074955116352144821204758701141757504448463758340612494843316218729389933176885908090916171977409049269570336712881956295373999925264654 (-1874931093476037237/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324502208356201007177543810762406529908220584659432158012522065160916123634479737507127609951167248536137381769432224150202895539203466284774268708409660917922301007291594414939602506005480809300844951624911445696489366087634584658500104985497731 (-47069812440944667/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1770604783604580254497475214830859049942372223361363422347442531821983683746328475023989827796444836528582077800028791238967346149435705871789453184390776441365846020895416101815686494277311845832935189706110860522297439795758344202825623035347214 (-368384640661059543/100000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2390030922036484196327168015279803475090064596920810562428934099843944714070133653994102068071683542855889090164006097529092899823336751115075940069434966481509458275866298403785498720401604893872507950452015535440016374049460872468574788320493697 (-1863606774745046697/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1834351756943921587793418292663163273534943313740714657346272242590717298323404336540510234783230795124250405148674374175749107430913078991013591797860149741116091252609274499154223349545242442112339194717826676061480162148683405202375581414359322 (-935935626821054745843/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1357462397375826997378421735668185797049155569074407377317739549811291185725133960873787385496505103262564359429774866038484879292059969534219292687137449372743989656634892184840253103196450952414153348194073735103030763509149639382247312969445658 (-37655798830134980907/10000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3233540321839100743169937218767558007098822149817252957826705622833273078591116784040617977763041352528451445833482933455856236559355394206832077638471601493107706146487532507917795637797182007803396729359062687827656145341568480474664245214724227 (-186214283088331545423/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3249451558716383528035403400868483846335395774304917811322965683172289638119029996785291515638254511955387332939733580250449305156199903159725531061527721348105069465118414470400220455942665782445445197776628531971229848313586008057326242783449359 (-187130581682802446553/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263992180017602220451908986130871723034638609916724061168411262295938905017807919246343512463372684922308677562992516948735742816949266782305904774719858999631369785622237308442586098058716565997864574341378460576423951017464064658207356187005059 (-93983975766463554639/25000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3239454459937094678581348955616202611606581988856530845854349073567553439330195572500116445564675205926350955815073649321773577976352144276409971444684206328202966112381469320235770325752709930863453009411905253248597331271269525679283215800250632 (-373109740791781408851/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3224350104900052649684358829363074537350539173102029353153970302886862952256558842472403098898268312894377689187932151185124239950432302263180322483548356257724892185751431351063053404107678430219747830717602395088918935580349617274576320088232200 (-1878157389617207758977/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2314915661309298173850024721715752274346258306102720283195270382760761738336950405970653350476905512916784046670350998169636931544711010038030119969513406028021626994021583387189811082288499880965442853668014687628006529193416336696025072006476040 (-93895743837341257053/25000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2002838025615880609554751796922138075797644964975503837883373212613771596914646983342428535530058650574512232582546797661597158556058666678557944028177119769300660026557273156556757482318777222395414762005835267905472678505212285408020668885880962 (-375827712930574787499/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1953037490979152622092272532556526603604793023799484502071651932761712305458547016943648954936846727867900355846506999520551432562283099435699850200487397050236688038157760366282575238366456176371013040906916050180996771208472970304974654535037209 (-2928914104836237639/781250000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1805466074702274404912112522745167564079726855892658526873804954209315414225595110416146031906132427109932071713484254644312756822697981940945688204877628529839722790242956328967175895369931526229453252976031108092651589155267703611043861279699209 (-188077469096392728933/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2121315670716329155866614243513026923638615354649150878956815945117945431386658528389106443781379409774324266443399286793922302697001895625550696792176166609625956914159245095294295972516438841727795576051758980959940546790984261362483293964837129 (-1880055752822815370517/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494942841732728010295456559494373437576810250500588762503290801596155019424269716773141200500131021727020937661628653550439236117797931977306485511760861345048152947888599674944065577867788391348475379312115138994204573136497116000146981673672969 (-188122691680401971151/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1968870404733780881539106515514420914541540953921504226706087889685324080663967036253839264589700125435492304216209633300318636698951113787933292976942150231652232123749730862254461149258773438145781931302487016677344680121569051000586049468403977 (-187562937035059560129/50000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2719243088739373022295961274585331873463164264698025596322926421686716356690670169040909469609909444622303887047073696486081350782165038526593609071332047742165950627321055526078284329884932595947044722509448871600533162036787051994327282303725699 (-92558496768318699/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2550382760085888828552975400981168174589155397294152615395458907524399201588597673457985383762756975426148067390301086393620018586387926139897900123709910207412125247056300943490215981129279956725067942077695747210354473176697536926486889207980163 (-941340365254016225883/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3209954200349573082548351951607526666596436980353492526122761633301596252956702368565696700448536600579199271533869520395740967838971052219581679065344561083717193876579404588641914387767315703643160259967865786117455562859393285274848926144368769 (-28883749414798977/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2147925346047197474574091956332468436536803616636165938850084002404540966096374905511546231990550200137479608272505113905063885059628947773548266164049946504625387617943100838946376032460996810265883427084785863435612790376492213515855949846090008 (-1877811189132493017009/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1926709669492730815136948056281255997502217523130699297522895948812991659529845444368276344603036635177396332220450938515862832679197188180033788889922553449762763981380459302053038616887023695407031018195551162166131152312238620626713503709692174 (-37006131565750041/10000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2362382651363832686722201081041666959125065228173789594317094103748466653157639562086069405820273318797664472641921784977800851944796524631534741460357724463200474044130257143465522740075975370098977173843617787808687241980979223678322724244316291 (-1867592183997301512003/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1552975769500924977113088741997458345704025043400974192438460018024261950057725975682758328634090666685424333331871864999796449590180506601076115972136684106564578000967063255990096534128216252323996454556409802507638545991732601343179673171321112 (-938235633381682746429/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456182168726093405201864245777933153063524784885638890738265166891297561788424537694750460919459425976180391938720715260456769193372043290177425440783682903408301868182565555573622432123061370270572034913578002754139824127987136049056252839231758 (-1866571993491896685627/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2409716046707326313236340285932674862204980775366383380695968042270781856198633234021669384833848184988474904895958589181524925397093169234254723248759766128198408754817779462907500552115787792011205975820576499614270836304203143344351477250441497 (-470624300057727226491/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1738452373370243501386873222788150294238175454729224361757931963240518377900610312731028592561198943001798011942107797428046296567453349273794200965538246281404212321118247030766125179822598665091475179619936406533284585172509171797288964800991514 (-7531927523467248303/2000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703271616659193213770784820397627970805003016003279294684490545742387232560620961621532633004725318166565363173081656113150700623930750694230513153991554853984761012267461302959445447076019451926218529456652932205325682486756613748324169115238682 (-46932399883827312447/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1464932739510404875846489953286095627879699074705850705222559348562545770248607791638259434503914357395850900404786879035913437028440898465257648084044414012427645415265446567605117028992533240185325693709942252317471650435037025782307727096054031 (-117625191632959929057/31250000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3134129290976981555320357074815696969044961731302521820713034521679674544679051552540300381014797002674761441692334466860680223631765639161362586363105205033470913265024993887638143950523823657870480341240847604553545390899095966312036184767889683 (-375209959515719313489/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2253107777823356469679854539880054165280885128865222082439929082695597358116888768465414329197250341096842249944083569833316865003239898530975425030172075959083665473121844257990296023889451442938769977840558601064301859629094465874628869788139649 (-931221623105797875417/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3258972806106320394004383420991320458045578890814293247298589915454380492670522424553579206720528393946850172336661843171234945887051379858125167998451423381901306690705897220453183117733787099192832191919764722897504648528834150022957294931980417 (-1876788971610519681/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2445766744879485362377503456068084895179209412235946706962076472728291503790368599930354285647333031681830053591153607999688573795406516005815578293711089862978738335719223130212961099620195039659438511787729101925223296394795308300699549540811027 (-468208877185694687223/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089670055625822983411058027789925198345232104620692756367991201675751464285151862259014630786064589046255769048904643274402532871420542849819609454496667117251594018543864219890563721897857716715185666565478334420532608134493935625707549226094721 (-1857508086258691902267/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1933292666741591361466249423762800003041809391268568692529493110063083625672222679989245647998303469806771598908528482311435230440593620237754668460815685426591173245852419773318035247436629357964840595008405152221630711744931489081611010448982293 (-1873907952526069642401/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1364971363035191094590565266428883515335994854538665883947169017814281823528373996558750334442407823817237757929995668822171261185527805543766806384017394963214765770714468018396178334187904259779784454929410171731304360024483190626165732002967830 (-374798848866524781267/100000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3235079669436634671551817083381526766928579108656306386356093931686838928639992045342449345394756669404679393409464531738456782058961610187221301475715290747945911854347412296187358075071366000525464777411104318280506675625655668794317768409338133 (-1863029275391267273583/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1686737701840377326609142927142124002141173598042550147414898043709904861391935667445976772526673835674731708977507049470531634954459636814478051897636800013046426208042567971795786752339583807876484357053764001553346222194191449488103481365897493 (-936844986385819581771/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2682509778636579170801726059780011857577491179788944944655594765943222247267425143054948906093169201594146443377140610754314878644708974942863984261485451410426916705673409624600371799956851925250808764661275515888720115714642344332844653088190742 (-374787627788484089877/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1080184035036491020491883649571090798420150589666555862447918625566454639977945976737726456671712500473945568431421437659592292263601614295982910590469458861511704598740758992197858786275547944268360220304588906924408370090461573477413839428083990 (-234197949610183261149/62500000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2374787033588048275335794495576858278453789640304809008346563998080700402496288198972998327855154383231502966827195766333327623491320486170628253574822645840625381901203909431924089742144925377816092632703542483622044306037812486281087780047221011 (-374969707690589169177/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1483927724687444105981963555039021524348665063123989986810449881551936980562710725227673581653023116837085275696749670780782032895470443776616199072687355258526194407418670617006033182531144588192360667410522354837190898016749545529563120570925331 (-1876930513429827689289/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2848951675758507514460538161849781613114733108197291365990770785081841469552378086316069585082429361797377418945629308969081088346556316551463763056808760993863844323229505155598803800258745100306304356015721204155800187703981513362741847040184595 (-1868407770043542309633/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1463639274945083099544251006599924992548359477989628101232286028633631134809951059259839512739181923444500634809977003361259827243580079377608478408618956439316213907976505088417863300486922464024428471269350082740952842673718204261333152192487699 (-1873827574782952423461/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1064482267581353400545555407098239372121482436293722548724369561281058219378286301384980225339613147024306549927128552418679413399661347061509370701367543944630894125579281397988574321472227349964221434184315023267897186639762606732155136983949442 (-93453576628490930739/25000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1983883413182478287104876405038702931861229100966606809478004768151791992737288565492548173589745281785547883972093298854990336188226465187160635288489243961637942577297970463037296955474144090998019953596932308465998246844577367759694701794492691 (-939872616035956775277/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1505270918869042610005325685202280236490249646184068733978153463675798642246256085052694021304927905643780199290047607401762867104585877891686984109190417283828539277545296168756635336243452468473364664767487065796727305301282549700385967756648723 (-187984729539888753/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 925631233695319207379087542608730505952319230400554807351458081685377953900949449920857438482329432349676156586280748544723235055641785839327381075151853461788721970446090718485179141138957187477294686911594946153457981972753162210830685460963457 (-1878841949270009810301/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1823935953742724051875785119544787728821280998575082324621260672572281599441187257073614716243630355071120810320323642759921709622542892227885499645719016050597410993503577746664573581932898006175120192915326408692739583582372632538755952345997589 (-187310574566503562031/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990542687195796201821951580368073885571453714732978040708721970403836519197577056938974753484496892615031480986480848185365117107098658332808966260780751345841188744722444625362020310085520968663418747509743637624114419232884838859166109697909013 (-467131906424824657719/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1395973488685993165743906933370203507777602872769116239561239144667718692113827606047257670330372040806786725024985625717849835038555699999031078836296290778603935339007230376422758347763992100942276709341540391666246301804874954882086411933159701 (-1872538884657724162371/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 789228168561024600500463794630426140879937173958458564849591155922300976083829577644744356290248327816473359386325668009054010335722108008021587301686957788152638897313542830969465191783744145113431919793064989434373865648083092884455214438600982 (-936717156970336187871/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1721579952631233717363802722375917547157278900155940472417761233394615161491586973123943530836246856023491770163624867458605736317325808994490825010514827764552377769397998634271810870868973399920077534205076885158205615946257939925338335495389461 (-940836290467216487811/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1556389792890559123358417812428214592442850832473862073583760600419045191441738919433758058969060768650853504576423732502163120836723787649580695383305508323424451859743549813732242712088253161385958241573348569439546383758337020442115667866439957 (-1877843483139996519597/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1032335796047370958061827258276515262092336265429397233086512808825733387525354791487397990963164352676473353155825290315679863815432356272808546968082084889807726968776689005113074095943884522435257207533918548941105721999613534996687427120091413 (-1877874366823720146903/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1023218797032427848937834267779628986320462645982650415093368440551087378457427754324189230012698637951442890878354867988563753661973846846657596910304647502849564118736278912745832270953405478086389742119229156762675262364132444844864652571099414 (-1880943897092571435597/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 619465470016865268421328849119612731194085674117655613972874179998018321090695868585098815086564341141104518098630303123777245508044750474256838991784600323321210518877057993868460114841924851657834486218177178060278466975507812780927533189013782 (-1865795815317762703629/500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2788739870086642179898744313720073575992269146398932225505967184983465308704258708466313474097450538169164951896862218843781725523285053449018437979323211954456667279957431705872676641625206557067922098515846406326146880203684343019402555108667660 (-1878299734706490226683/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3242390730511386071335237602197089624969823249181505344704059610298180762630224390202427082461861443738580276276205312594369518923827975442376022569228925381638709924005578767132023857160077646951539735348101243349185243695434714727132294811328641 (-466809907394741982867/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937029217933103680128345812322756435842458701991754425471074230135357434316312329140700118265439130979797570105214268081139251700071562771951100446116006179266485065136117728365949399860937895922617295774504431197754098052943165654940148718223628 (-188271304131582933/50000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2526001842532279630629729473452893474515222770569107586737675874325834935076321442276369769209699704347954289139554396207048908442354065685380529855380163098892286101776172977060363052780034583498569944825394168116059205825947144573066348296376589 (-23265368971728142989/6250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2388099958825675276883060002358343148627528960784339023296687709998849225923925033276869512301194102874671540572870476983458568040767206488879835213441971994913824719182419388347993244804485961259251306052638363477955188607459825466043757280829717 (-93487632924704452203/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2447954166176646311398240405282540594850920560973615023559327544332367182119071023215452466719465546566523956190346136032064716283003766992220523843765819694434000118035498033698349834167093141111710070085661253708112516663501619374665339777786134 (-5863683381123451071/1562500000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2001360435292644634327292590855357042013995619204658889355172736765609347282022903152119518750439925081247225343816314491067788634520049815075399594420581154689909409137468951504418643677894355613378352773521870205344029177134269123901999042158867 (-940141956466795637097/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455539330459673359845529947404960708971779100618585207724108273149518969296351696050521565550328270319953278819025987214735417859295354569121922874804505704719751463023325981370555820391920022353146914703832364940767482815985733884576704500015234 (-922028743124801683581/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1547728510987012694078547057144387557981154055532451009281859893826471204653965023404661016606056807003271073062837133875458297089665912852861239319826894146513788805275964394745217993859210843336483206216721003204838558923497938151115358425591936 (-186856222848055235241/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2521720195858429127686967747371737117373171343338792069805637269676807829723277543127175778975701352582799194296851639122287282380660509988066324758747355916905356126694223316240641884263281777145100299736872194667116131270591396275253496357052691 (-93726866072235420123/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1777003941611772420918996476729200453810168954260212077597371655028725153951717786845336886578623549112307704851773034027912157235505096416700798756144791407859379128784154595392729482948025475119342529156904940749434591005240066676148207278694675 (-468984032552123083491/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1418600171458195859840473267958460756742956359440704918688080693593795111532038023208512173627313598020249694369239170615031339659677151770240942196377042252228390240749689304287692714267925812268123081059224983501924323595613707737943159250657409 (-937122768319525170387/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1447747104421569319882289551549714272777596088325487265460791858660733269418688218247703292871782463006018508740225594124751563650474611165384510616348504418964937743815323810062396304053879450751931456406187668888636488166797633313340008555573525 (-1880669300931786154443/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1503033383275909601341665043307601430491781317375224414594846980077487826169516319193946020725958351753071805903047152058580128785123669109116526281034014341637888812070088910255520475940936547500435921222552107344194525410547314549843928402231573 (-934769462301036812877/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1060205674012191020464362312005467711968310642094538516737549091970823960263484492786708462100929738355371793328584091792248520845850216007601110518169838993339413283464111575399983844590167737332219241924872901505798584802990931959482485022073110 (-941074908511607749473/250000000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2803848054022595923325203687706170794883520574559613111671995911787378251874845771364008008007448827089875706635247082892854834377130803868138439004330723430550562460061809364391949084879244825970256533889777198928353018489150181990230881524949121 (-939105163107648297/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2686021191502637960896588034564771958525076428035150398124298130681374579461863402807437051018613008543933300167778560802629952830088779547396748659183525177460563837640179873536680268049020699039655198346403537585171002048965638498918130411012371 (-374146933304734611/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392480167087861361812901885550881532710239717867476152618468483895883233361365695281924434899679549490860954495119949765674987113665327870167636383692678808203544609704188747745560063418556299628396896809871464892915721206214073523507212388192385 (-925697218085362107/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2586896494557161936807031150958989226151112576425872686778102075523204721616736691539948580673457374778633955294982037244269209040872029487770075717593465383157239129105037386300221672053719252657095194806875887703933911788577142524636434425536641 (-186344549937883044351/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1717836643935112999432407089590498809890374759097441200884294158782557247458853359102593472713659117418883637914069465378687900059860860262764730543718757175221907003249306285705125164342719823096946528045856272173651957531939961265841249990820117 (-936840631416114709917/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2247749298912459056922766866188602743267722725408646704390893799901496463207083553684705160761505992070310968533276743674967164802103159770847123115101459907081265071408305864343990448284373249753564156738012533398139426722937125712320209641177217 (-116852376029715819393/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 671328504867863332132257571384154325339588009982401607090376843840753570079040983302937550400352670313584733629429352551789776574552048448174827754744059278011353797776292975702401020714153775995078860352275754087533230103989439020830079033028886 (-467547931216211823477/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2145779964497281590833504626473825265279627402376200211308869407357473730230215124007587764872403687264934235247337127678069678939517130664347237739837676611806054110114213776159288042177797169072568068987747720529448468089634177818768607497908353 (-375596294713330113/100000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2291915595775785773667503769459694858050586396012913949684386913225693173100886123706781542074768115178413730009301718454543791931584231776046914446274001765839275761724071506115756646359000146396552023704699396476723835733402971409626809984553089 (-1871964681394637943/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2114147034262356036309802130770652753343998621996261121076539052658370505585044959745301006739959313830345710910621062791771042692941282188690920957963428497484958895736216167441706254912214324941773885814480804232063365013120435793466060762370177 (-1855027863074957871/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1918636657534366413888279507535504329186265853007639952998195938783533372640053536016251681148799573132922935564332100705841814646819166825113119172479307658546481458406424583544020739895697769074310858738878202349868293794412241366611468964176001 (-1830083456651590167/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1297811590511990042302998378651184918749794866746728955597402658635310934155404400113689747958394761987660326780282448111929133589919632629670170104007342730200675520915429783018458317831907254536927052794118254515744448452377062648707006599168277 (-1880127629819771388843/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1751093131496719049232958028034180601009632898511573453031911980525839772430985869406836478994357727544846799960629303906535791837503411523345294571992070237591552544062267403357072893911654843894853561260647982736283872588115837387980600379076885 (-1874445148623589832301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559351875973846308084734999919134445747216514855108882992432740507629743343719573630927940599083985635824994996771665779370069898251259052063095882205124967843586625890253213844920983453690831699459779632858899402293634474272409552519256315379989 (-1865842222804513996551/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1285309766717487689441356715108631497155779120178013370344558756504926807941999585395772743212374987093352743198721416428631165599501920249414623680992709878512656255461472226013922794702807812034155549727576245885319587435751242727780475919667329 (-9364587833068711101/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 969500517400137892531370269808500372552117576616483825546592223626582625033887506858095965972778946482156629541308505436015767813483240983363118744402265638561126676594394565521819356117943856120170496645079780675375913973199126972895204327362838 (-1855065307578887091279/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1563683116005040812698434739591069608572509260704876388877077590651376831532708579437058882672009665273385851189138213368930751053470612296386370982458865622172531945776211864736738127183004071694764872385155035937826588740681332520166614234038401 (-370886373034247379/100000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2455322843063606385647448097708631666083799732313791031437896032330491117871220225991111620970562811591055770915682775802919732195801131230019586714244154652066737460593870898251290095082209339573022003482338047435258261494969650306843181311651969 (-29073901110543423/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2387622284151126179528058539579706014132073946989118877032525326097212917230770423925017203751830319605351529696171434906224147229400002446987117675877469211934194552121636873131905959161296212026236321753915324877852577593148476906814845054681217 (-231046379003622141/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2037298141876484039203634172448187961608391507829176938862687648182801805881579387997698611764993660518062068351904759765834574232222047986009874850367480733459651679786741776995011268078006299144638971818193063033380422558243172113032761419387009 (-914254960412029851/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1974551344655143713515689433214457880461121086938086892620698009650523841819843462077481448101306648797361038442354049823793609791666629113089958394450422641271647762829919731003262197571274862129213988796565732785475486583641119411810750651424897 (-1875996813532259494839/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895262714347847814945995041279987246915645846076998385491169694182873806493720241689607714123145473375558811865501655170160569604856503343592611135108408805942795846280773761022789681184297317950450972737001712296721463721667618219028698171961622 (-376300141166737879377/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1739460259379932107216207652033654006097571765283276751253905789960630544779104008108029836162539980879126179957599401573761287661231287622398272687722368459072611017955772698112992969395312775078925605062546080963244627354366526624294302511698049 (-370761281105040771/100000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2709343118967194289129807110755608644088714566613941442042965983262102813581072891396644303838374620921431139698203237327245269417488220672925900922626071307134104067869182470037846574415379547685683293979528801673421131066783411683417248950423681 (-116150033652413352123/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749110699549505950145625391501123467706705934767494311647185480575312881977699873972345956787056344788311446681712289223536512724212044652354643772626818248475583974077621266123281366510839398527037515492143887562162837240645180020939671286677779 (-58360381095028957143/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1881031191981297071992657578801962359614698382159264971178175334169658566222882900119384083903593683765042884087454099617199843703118671588540914246447759531927507168773230245604884699220671339509665314756651414281071983620400555362536130908639361 (-1872655787743114334673/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104640711764099113797478854474177130809591448998489210778215258432965424788735902210907371492288394672418922665381397083378818463921782526629317405155712163837456205967367915813749152902994701930876612759886038032755329449801172131952044107489409 (-1855282381459995689943/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2044039243998811817531584583345135600264352676019744981104021710128075095111082298446644890419075809684104098420218422702914438604843948815294820956438246647351601732827730001207505072227655309936685382232588741747820094008363666126834643496722561 (-375605877245579269707/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598355983601143422014575727739797542290248978885397411021734743960080721398248314629329958974089118901643508956638860972570483453590398580904657574080947249741395566584716408908983862969373152520133141808017441158047651628514447040783480235970838 (-469031554290798450729/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1355561961168593226783520626187704364018878032815888494266860158666159251049063944508139152317329076896673247678835051920508051103064487263993853888170164600351898437292258724273562008879379169468864838376574508426357010896356566327822591453249813 (-1871444336380333354707/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 709605746828114304193908017845981448533329157712484069176731359799932979201942795699588376646357873388754164502629887324866165307782848276489895340757683367129674175727047573223188640073242533749445455301955505842477524056159447400565009654403350 (-23233884298868040183/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 15 305796670031619983037567923679108692736328388098323488833825289834967041408492251088182527819318661540651935228226560048324581121928961793890245748735877486908443368120180477245382012289834939533856669735432119978959333146014199937 (-234980227692353341821/62500000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤971) (j : Fin n) :
    Fin 971 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough832 : ∀ j : Fin 64,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough896 : ∀ j : Fin 64,((model.core.support (supportIndex 832 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough960 : ∀ j : Fin 64,((model.core.support (supportIndex 896 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough971 : ∀ j : Fin 11,((model.core.support (supportIndex 960 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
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
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h832 : j.val<832
  · let offset : Fin 64 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h896 : j.val<896
  · let offset : Fin 64 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough896 offset
    rwa [atIndex] at valid
  by_cases h960 : j.val<960
  · let offset : Fin 64 := ⟨j.val-896,by omega⟩
    have atIndex : supportIndex 896 (by decide) offset=j := by
      apply Fin.ext
      change 896+(j.val-896)=j.val
      omega
    have valid := supportThrough960 offset
    rwa [atIndex] at valid
  by_cases h971 : j.val<971
  · let offset : Fin 11 := ⟨j.val-960,by omega⟩
    have atIndex : supportIndex 960 (by decide) offset=j := by
      apply Fin.ext
      change 960+(j.val-960)=j.val
      omega
    have valid := supportThrough971 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259653334282444688454491746496757124119914808862891016748491727886039425356687165445009645054185244260443716299851841354079842730668503813598187624869299192764509794302365692764525333194909979460107641253302798576450749211395526022097744716267776 (-1877180866518596757/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253766258946152893226124373199050089134759055260997725021792256486405823642734380739573530747534476672935451054114578280249861568916835141330686924310916095039189451900921379663623742191705701093703716025706036516032689504642590562562607866085632 (-93689528144837967/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259123201088099824058818161875782547280912581711283642264135316077337974464571243196492791942244767649865770510917537942131048607320740654797960764834176251911395212037270450862888141954406171967876149589978757674307348331750975275356080717070592 (-9384377843629101/2500000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259639529408814200176670357788097586873380918342066123795920977766709345965597611597659619863525218954673810752433194526959842586318143616927787185622410160701031528738769137969768672371715100926843171223402237382569104264376902677054201195647104 (-2346466137042369/625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254728432591272431292189495501903477358846227265730548555838817653061001854761139612313270941217917835088194868190089863680563891056968115841559186701304827828567360320868407022627349076373208405001767851813806962876937327263947983323016319631617 (-1874344724657370417/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259091554066475023180919990290465300599875952380506864184117685667438834017709778222351375322558880520684518141712162004740862739732029601274509271810677380891929463577322238862853158414275869956047779037630069410309352779286424763866438553288832 (-938428663824696141/250000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3249586065070022297935525417712250101236858992901726158881811194535959084854773094954259211952230503485988088601804592282742913031869861393113683887866063224152563350074820717511409595482873992599310626483116486441926666511578233607618103416357122 (-1871383326895495857/500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3265229331117283603136630018819358987802516631603646804639337702991006574241030131320629483113655817565927069031514829618869499634379779641623091360270236750229237592844598139477752373889707962580338462334710125562683652956331136418265093390631170 (-376078400989279677/100000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3260304820130081949763887698082936745265086808129295430077924835917738020301466131920273878847768158266727247282863710639383134243959262439838419545419147488452065579117299933360618120786811654707198632264616214563626403073037861156745686452068482 (-938778007075726911/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254022769126367914519909937369096862273624100851181717712681304735749201804342780133597971113948120596651298281607522265960525307004831825998012035342544651966194580587791507307124024822068429101579281975713193023521950656804325187207650730139778 (-936969157853044749/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255199725767633902134232869746100742470350685164743947553897679689849126980071366931343275117869026220540640799194921018667275416647107604611199301476597835651456115028022395915148127920765036646852286054300154070087219025532668005286628755931395 (-468654026731950021/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250250001350858250201272814409482720739581695171340697652464610456483356575086399104221591512124064772152825653219664277097684253363433054923556558572929588617968529619565366663018994567135394107931027303263091263702629024143919769183389464035587 (-233970709211307849/62500000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3237961371689688370219668368270801919627652416514067615329259468392060785567858275909916932476536889292420095502601804751355005246345514562959954541204757842003150915269801253867708798465237167802842308596709271228917527004016559533237649878868098 (-1864688858275925757/500000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3250814021602926705647587293631902955237167382612301537134909618810040720463305295503548077316401492687273887154673274056591824110336076944298533500023115730745557299697561584453987684710488107749281795661011565928896438210881527197112919977259138 (-1872090437105613207/500000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3267360438948804303835267337140212180235904468405879351480511707887433671423893661200572921136448236455440750194793638543877637024803499577628138946475020938036477473412844372533185293085671213550853860108229022476404357221939321561628506022904068 (-376323850460104083/100000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3267924667576324072828586049012202166107723304774678951678846942021534270163633441413907249116923800908692078014929189856657579849981762090596580674396669310204017869036083486934119332738897574248940726774512667111081620372546430126341236805501188 (-376388846279872857/100000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3228236828000342828987823491245489665280628480435042967085104880738384204334459073940351376193439962793673482525017907221488160934054816594441154100017046624531943930305946685300875265667043090165337758623841014046511200491861877155287334540988545 (-1859088617584269/500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3239226705569121568493624444350612932648875895520052331693642762051377248338826456417006311914527955477952922918412447943457983884843478242383198585919388776307360651355346007611227413624701157510090521837437920850621864905041952075074198585291015 (-93270876358370469/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2555849984935291106236015427662922948724805504139866374673121329563887446340578970078671329288427013146544075156012367741223957046741559458782856805492240454817076562706381480628769661842438999297918818199238435872018726896040542406195872274538759 (-940632574682554565169/250000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 971 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195971947116314154485421061519391753390133526143212672041676036558791954437599906654858111759151005332710913101607275565436645886218001943503099201569876738773471410569438646509948873468092046307166008837501519133041787937159002615791492459352194 (-368101564046636703/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3191171419522474058697639589212263587688644762494889673233041123154847059182877251017306777950457702814287363748906695026956533836685792677247411423392501705091912616853933634056196519272797440546719071234741203981606760178649592341547769785049217 (-367548656949628557/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3212073508921179389879581715820661208324265747278776366356904985909434414717694159150822913810269670540478282938830733346584738829894058062323952679797779323009769471772384303061596129906937940041950777167505200493120721594752856719692073258872961 (-369956081691013893/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269474236920340151205204609505653148455494462644827665305675910214126421103431589509494859467103732300201302389432745491428369451931530946990589802031951778372982061837697360558245154771289387884404782600628589307373185110318096473381176450818177 (-375437223721320702003/100000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3259314203235897525033341187488104417836094630379231176333636518409849897979915493765396928810537602148029563411887757889121432973592327429710709147616648555854337771535988089962912231428503800186546436743508111293663137647959714599458025408200964 (-1876985579916998493/500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3204204079778469439634713594367788243343640751158762914720377480303295085348583454388792344112583915047901017899488324120992698578514908921783751433403727356305271567872806967207503716619852008900384932365148159484546356301702865615006593613463812 (-369049710720548637/100000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3261226438703045767991131069504716714254428559388111362496760729903693342714533020119401770135473177283763106555621716228451263359920513142502462674591489936621281913310449748399888123850296342432852357053254794422605992761175996187028114695155972 (-375617356966358213721/100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3193125356126759291406564268608767765998760132746766177463578743428961808823740606516104508490074274895916956341242615365184610437283092720609306558237619666841980076423822331660875190033745950415664367935417828211677994641124596379074834697781377 (-919434269950527471639/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2598551767034934064401160481874250372705861361036145266195899114164508737521777482748238518844926386209003573791646060143815847492333022513853578570618396340643175759367856596465381130983922547971614166790319950324707747656847059714369450733342983 (-23528722170204713913/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249710517308147968623808383580816865152562979423140466259760479732805071848414620904164313730292213733725408576564812755499534171122288081567360097328237457315112584477874555461108775182886679059080948236447044897305766401461964136195794634215553 (-467863740644802717219/125000000000000000000:ℚ) true))))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 971 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3201071988374075236174629719756901468415009496471224170701902931296568838592257766402400171970026696515629626395657510061978329175824923089101055867381078966026082549152232542870561607681292476378408347068002308978948949449204896962911777163055233 (-57837962117099751573/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3191534800262135040229819364124781203451319101017442125248915717878881139207233742680953549325289948846164728023177583922848088786023132581535674446084106661740002089641042108519415293620855933128133411958541529082473669908589038179233138137264257 (-3675905075267049/1000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2257351916916021639834115871417678416496510911451153395552413170450890651641141174481769167543076382478352142031358994451580568100724669374348534557015875901093002768259064756488364789568552449153157464549293100615152664288034349488817233830699137 (-37530905169672444843/10000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree18 packedTree25

private theorem packedTree26OK : packedTree26.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 971 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3235006998498089211216947082125533074906277080941683623653101349049721193130238363555466861515502926945910919964456171994723923234828365690733647453756721053939405800054271131443968014289952039428422885303693602087382703981176774545656052187037956 (-931493745983615637/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3153665531388064426081181738237829015950374841290287283871327237830937376063198677893255762708624553017698784273326448373517701128749289017314471518924651351795154706765374576641709737978101639547464222876329449088076455849262582791573868567888001 (-113509015142993877/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179928782531599524194173066708113708948204968195610885013146403940922096777256540245209057153291436127140369288163220586681341627631046937484780672170852209964172107224425720630128626824415031314376603884296149057142803012011900421184711836348545 (-366253757180349027/100000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269367875950140906306862101853478923636674384623870020937462040494181271555036824139367457278847025880604884706233150861758951997803726535611660663642464118666120450993170337410828339450355192109698141327634400209147141296094374318809896722153601 (-1882775299648135017/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2927885729188948483273185848786651303471993053286593965794772105160286585778075249986167310107568025810840879580961022138761607917698843404685076102869056719991914633776199629899087288096081093984292767701667489672594069042597932807128793134133377 (-74972854929672047847/20000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 971 29 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3268079282160986735724271218986501836100018118447426454089552976653636847746178376473176868771039350772535679657941795560023193132747075119967972911409782150147431979741985703114569952453602263501089692265031268671375873117789572359610958385938693 (-376406645150657763/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3183662401769247248773286516258081821965639338604090183273052555255379254148643665320969385220581644194420726138485363301129881151987385073443522985451775689156792677167476628940430016185732954086080395027954336922339615806343392769316762356187397 (-36668378718721569/10000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267524586710351251549158262067669649567150023633333517105465620265174179398835912700375601637009559555605409042935620229501384027021079511327166902561121442665335399563451889885175235729623425950720062107932191992955967111299062996024666015826184 (-376342762438854597/100000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3159839461579627111674808383875883767539616872772480179258882503092801536904305073536460838868277029231335959783650971740584188095531516833451533690701000486388058001267407777956614577533736344446339264059954439261609411152993016496667539889234049 (-373748200592057813517/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290802778028954365518087280136694024408117521792627043383512519124821921260741210807323044608394995003144390671608929413619364841462644871480531956646976752694627774101250546602220328405933512370142162391766250937938648753950990849667090911707401 (-188283362662571316033/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2934241675336983440561669429224201069102409517999140370349902109108839950597585225885488269017208479721707735905869692485310387350388071704347789608017601186205499811228198193834275220342366381464616428689156532046889550494401514866676676234739973 (-47053806778989603/12500000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 971 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3220189967161083010180212965434671395434344709907669971075679566935650044978767898501854189574933330426363605633659511400896453572228448456301864870435992544663072294978333504892327616319831639087305018609347258366926825845182133635265407527846156 (-231806822742525591/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248365870522667496911725328877625992869081770884560652314979326409570898392672110572707057279296436847118915350069484895737678661907063973894103734779827955554294396546473344879298538743272486140889651261596985078156260131399986975850838178054413 (-1870680596861458932579/500000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 971 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2819362153337152270452586694576446643336357411543839455079585124645516434493218767436113756431037225375939178539148112325412878580143161287454163758725286213525596838875680073811667765507052554270857477020950337713990694883683747385854622487511315 (-932934479799516194991/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2462602673867634239825501780121916523678233430492952529018459229194181000282392097565064703236399555713282866579485132698268679807267204347012863459096299781713792850608867809496666826742527177470422348016987937702411143919470520736762083351036033 (-185361706893024119037/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1629961278041876358266474377456108135883007733105590609686834232413031394875612299023456452054363375682113367509509875808750924631207603908164574725442445430394499462697930222829888122728938008206334556747091197446877144038780183076780935493341461 (-375951595343541907059/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1301794478882929261246378571186514345868491441863360797285361675184912866667577047405278085613586680798815081138438773443758366071888670113788491396205725717922142845020828214110653018883197914907494694597547046989601866908222198309404833085313302 (-375345303032045677599/100000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3229322698522578822900617618591397741141796445855637027041242955513011559590262641107547348371619674356606538124859829680081630963146998576380823232893820904730230215495740659662133067189372085352617426200884605315405804617090259608836203154055440 (-116232122312563682457/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174785841977858355327426067570267703074495103108924902897639304026705317016432667303753103901295799384514372011987629894175382863503476247937858066482741592553226778420794556607206017771125944794408739493797727966923169090014921055227285725814913 (-914153574351111549/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3135389623845590594778674314041223456108763480991206850566296252197912753525452033891192405043003609751092930414302225599134314726726973667619206811342041101111124529454764622963457804032621288271588627197095490931079778124830551862717328140849281 (-372979517027357757/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2534761738118024438958398718327662522198627657035342410587236927035914626709273286690547201578082783173469391349675807571536163646206455556154949015876915299390854851057135281448667531061328925251561568881733522322051186560192813930960512085143681 (-1863314844613059394281/500000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 2607560931753970833305879643775187828599445188219582575566489617778991822110503399233466508480254783775411935208363621022675573107850865059185304752516291531946190271476384530752045814999688251134564819507849713933968824889631900772716536171233541 (-374644301141453103/100000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3231191774224432583298255746272155983551353654371335593376761074115520801587046127554225785331107689471737459732505347851929671739080340372855996532565929332294075582096920404223132170732298101008721119431850761442466811774733921949346761875562757 (-187298386585779602127/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2798908175345881197402565515587318497282053959505705003960237419493763528349862549509465000216342588882776336020295379699619907286073834422064281278151554223580576602063564525906634192393236978624042707999277239937038722553892408066637366520664194 (-185799462698816913/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1904935867441583050386947543376089545884782574270173373467037923843409602098857093810361095656837648119805528567295430319618210436216177996654872014597923178179034510029643178567143289102087019968308413888226892257888953548162131179362362017460354 (-93442184653290969/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2258641813051744210586994232137526167504887903272171676960988020993470663959552084976350362208704383462657227252202807166917370618164143777486586499872628819845502646248655505979584772378765278654228325936723444596474411110804712224556744618668303 (-187559814882353754039/50000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 3260334722007304393961963284889924146885839098934170606627210841041859328988789595398456036799120340854973708643856739188895627440319784763619943505442107612698344338721563195524044733335459008560833312740621293666529215580512213718052325482262789 (-938786657491479861/250000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3249771779690750638227742685703759516640548052866580849384624491068979439123786003902344908456298570664605980313721689492251375050948499878893391856137681249777875826270827317779036187692224025297001244777583402715532641830165234130749815618908432 (-233936282755046026767/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2887892697718006239406524307192033042498713173369365457693362523261359440769724655187624549823480765098128453098041134903460496767875863360580672243289448353549139233548003095023656150942213147311948312139739545039480403238400221387106208298123532 (-234638048184738681321/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795506822114278365692067858889619652550111172291525766560113629169623845955960508470601277191575470087092511271314807164182004871268119785627915720670025382045839091906602639744063338846534577108882719982577717663806778066788062257840691702661389 (-470489906633749922481/125000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3182723253611466201625739943751388548317072701993068331799821596486291051840315843010340741520417861867172375496141319898186268870097372081487868826161671073983765730825517267216118535571659428824237354424444954387293973190858855326599305953984784 (-458219525954922049851/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154656486892357639864700514369043642123925406349757932381199070454226062519656309940063809065229018557640789690336141276112415331784888535692866866015440995061400132513737081755960895397043129489095438245403523641456889267265515680238190408978561 (-1816714927750320393/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171210483895266359496912449497396004527381650124228710903043257360698592225745675227423235248001012931048964740664265562177798999755845556523720472042367212067448714385844634338682101094223518756949839976570609270228282265364513693801008213844097 (-934907016884141984433/250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree39 packedTree48

private theorem packedTree49OK : packedTree49.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3245989635019944552335603789141123960040556402073249767314028784637861101873187373287413555319043329656936608214817336901545201629553221953438880951675478326299763363279576346799708655625931748396881672686251646479530094358427583330549064936497283 (-9346561031156493663/2500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3243568051809691026771757168570961738295288708342492477251509896022512083776372487445466310242444918287129088637380219144350078149809673709089820979916295452833561351631319199372863751926184741640552985036028142667405883263277662355136327587909763 (-37358352102348081/10000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3226523538995063794289933100140311755257880099759653322174398818241396111389875216347365617075082964823279854483495685560944209834165350811979220790180352542091171316397324941814270103041598212691352004157729630917010317532035484979158214490185859 (-37162039892320731/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642328427851770859162170999787409204448528335528304613968646437475924080723198634616850925232757318344735162238812667579544096981010360785363027637893181372397500847690606835784147789335261544142448069471391019168048292371276389430626016733303066 (-186641683244655742323/50000000000000000000:ℚ) true))))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2903617959505247095262392154301811337858592075189950908676511274104192200303182366233545280167619059391026650189570088364839646313883022663600148063621885193100455173671945136859963796895696152694683905918559911544881746309688129808540783210152067 (-186575578275785279919/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1933578219250293195353741225027654860314938138533432558011715510872100116982559001027639978595727336298295789028799756736841360142351000892162768271401511732567326894390719820901853819808784227290258959438461147762535585145254359021250684927017240 (-1881300883404572863041/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1974913579329823150007035578929438825880281577873592500928908649370121286346181590885272284573469851564440266590703582514377516673850514408033689346077050810631808272863866626792899570697495468266062554493984270394575808126006242627277262518743319 (-46946118427769870649/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1031110027456701727726277625341141781989922369963142664925765080454237634418280335633947845017110287116288496694423769192692162711715648228276655116300816558466173212576070063767996714576315229938456668460081791227619049130782017560530496953733400 (-468994073954197591503/125000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2860852518705315308801990846086489358813312488246141654772086929093703206623070744833963100069652772581035877629797745350052399572217432409666999197558789352708699349863854414729158022083106208270626774653939705629258507331893689122177281565311257 (-47057684465989430901/12500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2337550861428062294727302345261497808990419548908112550589818192497142499686400126112601653688811405426011628313488904015722187882064272047004438246228204636472145792750755969862344504145593570196307172951542715799357522952024775147844240148214041 (-937174659362457959523/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1734987688699078488859884549849311889672028471393787802991379009954577809810469726340620898295706252506235264097086860578102319829450497019737154978617401120361905844871862291578566156235858964690178382666609169411596515109839040886635925750915353 (-234582709138545476931/62500000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 971 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1598025864792853119213641409688910802824633774225369380462004829581384892460535074056263376913508428211315590365145738374419648089229231307519276017000099645312843288523746023807201503316079466712315886837993173454427063980132519779529272241361178 (-37530002162159505309/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 890748636207757242664085028065603759874163909196307388535721357607958781346740443880757937398604652975058189110744308243086032212097349754003910496237849712009511542432091235573971365831653560516208924605034975586500792584421178358393769058447642 (-187098828793987623003/50000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2113800297511846280212876713206685557212069163447372151090250532933624896160968031557183932411046480458717317572095143297496339520315208485839085230477224255421599518589416155003928374622140209618638714931325539880097766801121966593998950018998554 (-74683767135380828643/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1125740300345896732390794973738704224616203760427836964927362606703564194470936886229022392807476228557447884721245342603971745238610598878863553716146618782196052300277765352294441642419379539129007990423375003652792502214575135324709205123399962 (-23311129148783438271/6250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1849846373153806707163716175537529936830351483784899703014397496868034608387730337052259327869362488089655361430392715000082632109222201320479556664255119646726041931811925936411666678445440970811605150718599643519846151498078748381960369522671898 (-23443113158451949317/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048764090559447600614373088098595408450060766444010639810937357694657999867493588707598411560618403998785163417487485907695377682784782471978425736419259594348049582132035776879610104664795798870746375413000127423302873024095306449346727294845210 (-93549125682272825937/25000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3076927130085100362291298949931145550043891293718779834158077175984809529121745878043204605366950439382718846121146596087449003342549399480763484041719866095640870673351756413598055338667120563216353687173608393716633438225666921984070059984584965 (-1867575464833539207/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2697681308709646228517196975519941443629846211078607989139895320085950266209582955941352827676156257400394363509287771234409809614440028157021283673050584491247440924582485278496284522755106015994087113848700969014982010604216454458460229938872581 (-188304057519729231/50000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2370455793556853129258231012644999633694652315817102212880767295738274540525679340488639177679080803663469292870074955116352144821204758701141757504448463758340612494843316218729389933176885908090916171977409049269570336712881956295373999925264654 (-1874931093476037237/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324502208356201007177543810762406529908220584659432158012522065160916123634479737507127609951167248536137381769432224150202895539203466284774268708409660917922301007291594414939602506005480809300844951624911445696489366087634584658500104985497731 (-47069812440944667/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1770604783604580254497475214830859049942372223361363422347442531821983683746328475023989827796444836528582077800028791238967346149435705871789453184390776441365846020895416101815686494277311845832935189706110860522297439795758344202825623035347214 (-368384640661059543/100000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 971 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2390030922036484196327168015279803475090064596920810562428934099843944714070133653994102068071683542855889090164006097529092899823336751115075940069434966481509458275866298403785498720401604893872507950452015535440016374049460872468574788320493697 (-1863606774745046697/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1834351756943921587793418292663163273534943313740714657346272242590717298323404336540510234783230795124250405148674374175749107430913078991013591797860149741116091252609274499154223349545242442112339194717826676061480162148683405202375581414359322 (-935935626821054745843/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1357462397375826997378421735668185797049155569074407377317739549811291185725133960873787385496505103262564359429774866038484879292059969534219292687137449372743989656634892184840253103196450952414153348194073735103030763509149639382247312969445658 (-37655798830134980907/10000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3233540321839100743169937218767558007098822149817252957826705622833273078591116784040617977763041352528451445833482933455856236559355394206832077638471601493107706146487532507917795637797182007803396729359062687827656145341568480474664245214724227 (-186214283088331545423/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3249451558716383528035403400868483846335395774304917811322965683172289638119029996785291515638254511955387332939733580250449305156199903159725531061527721348105069465118414470400220455942665782445445197776628531971229848313586008057326242783449359 (-187130581682802446553/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263992180017602220451908986130871723034638609916724061168411262295938905017807919246343512463372684922308677562992516948735742816949266782305904774719858999631369785622237308442586098058716565997864574341378460576423951017464064658207356187005059 (-93983975766463554639/25000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3239454459937094678581348955616202611606581988856530845854349073567553439330195572500116445564675205926350955815073649321773577976352144276409971444684206328202966112381469320235770325752709930863453009411905253248597331271269525679283215800250632 (-373109740791781408851/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3224350104900052649684358829363074537350539173102029353153970302886862952256558842472403098898268312894377689187932151185124239950432302263180322483548356257724892185751431351063053404107678430219747830717602395088918935580349617274576320088232200 (-1878157389617207758977/500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2314915661309298173850024721715752274346258306102720283195270382760761738336950405970653350476905512916784046670350998169636931544711010038030119969513406028021626994021583387189811082288499880965442853668014687628006529193416336696025072006476040 (-93895743837341257053/25000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2002838025615880609554751796922138075797644964975503837883373212613771596914646983342428535530058650574512232582546797661597158556058666678557944028177119769300660026557273156556757482318777222395414762005835267905472678505212285408020668885880962 (-375827712930574787499/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1953037490979152622092272532556526603604793023799484502071651932761712305458547016943648954936846727867900355846506999520551432562283099435699850200487397050236688038157760366282575238366456176371013040906916050180996771208472970304974654535037209 (-2928914104836237639/781250000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 971 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1805466074702274404912112522745167564079726855892658526873804954209315414225595110416146031906132427109932071713484254644312756822697981940945688204877628529839722790242956328967175895369931526229453252976031108092651589155267703611043861279699209 (-188077469096392728933/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2121315670716329155866614243513026923638615354649150878956815945117945431386658528389106443781379409774324266443399286793922302697001895625550696792176166609625956914159245095294295972516438841727795576051758980959940546790984261362483293964837129 (-1880055752822815370517/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494942841732728010295456559494373437576810250500588762503290801596155019424269716773141200500131021727020937661628653550439236117797931977306485511760861345048152947888599674944065577867788391348475379312115138994204573136497116000146981673672969 (-188122691680401971151/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1968870404733780881539106515514420914541540953921504226706087889685324080663967036253839264589700125435492304216209633300318636698951113787933292976942150231652232123749730862254461149258773438145781931302487016677344680121569051000586049468403977 (-187562937035059560129/50000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree65 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2719243088739373022295961274585331873463164264698025596322926421686716356690670169040909469609909444622303887047073696486081350782165038526593609071332047742165950627321055526078284329884932595947044722509448871600533162036787051994327282303725699 (-92558496768318699/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2550382760085888828552975400981168174589155397294152615395458907524399201588597673457985383762756975426148067390301086393620018586387926139897900123709910207412125247056300943490215981129279956725067942077695747210354473176697536926486889207980163 (-941340365254016225883/250000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3209954200349573082548351951607526666596436980353492526122761633301596252956702368565696700448536600579199271533869520395740967838971052219581679065344561083717193876579404588641914387767315703643160259967865786117455562859393285274848926144368769 (-28883749414798977/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2147925346047197474574091956332468436536803616636165938850084002404540966096374905511546231990550200137479608272505113905063885059628947773548266164049946504625387617943100838946376032460996810265883427084785863435612790376492213515855949846090008 (-1877811189132493017009/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1926709669492730815136948056281255997502217523130699297522895948812991659529845444368276344603036635177396332220450938515862832679197188180033788889922553449762763981380459302053038616887023695407031018195551162166131152312238620626713503709692174 (-37006131565750041/10000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2362382651363832686722201081041666959125065228173789594317094103748466653157639562086069405820273318797664472641921784977800851944796524631534741460357724463200474044130257143465522740075975370098977173843617787808687241980979223678322724244316291 (-1867592183997301512003/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1552975769500924977113088741997458345704025043400974192438460018024261950057725975682758328634090666685424333331871864999796449590180506601076115972136684106564578000967063255990096534128216252323996454556409802507638545991732601343179673171321112 (-938235633381682746429/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456182168726093405201864245777933153063524784885638890738265166891297561788424537694750460919459425976180391938720715260456769193372043290177425440783682903408301868182565555573622432123061370270572034913578002754139824127987136049056252839231758 (-1866571993491896685627/500000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2409716046707326313236340285932674862204980775366383380695968042270781856198633234021669384833848184988474904895958589181524925397093169234254723248759766128198408754817779462907500552115787792011205975820576499614270836304203143344351477250441497 (-470624300057727226491/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1738452373370243501386873222788150294238175454729224361757931963240518377900610312731028592561198943001798011942107797428046296567453349273794200965538246281404212321118247030766125179822598665091475179619936406533284585172509171797288964800991514 (-7531927523467248303/2000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703271616659193213770784820397627970805003016003279294684490545742387232560620961621532633004725318166565363173081656113150700623930750694230513153991554853984761012267461302959445447076019451926218529456652932205325682486756613748324169115238682 (-46932399883827312447/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1464932739510404875846489953286095627879699074705850705222559348562545770248607791638259434503914357395850900404786879035913437028440898465257648084044414012427645415265446567605117028992533240185325693709942252317471650435037025782307727096054031 (-117625191632959929057/31250000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree64 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3134129290976981555320357074815696969044961731302521820713034521679674544679051552540300381014797002674761441692334466860680223631765639161362586363105205033470913265024993887638143950523823657870480341240847604553545390899095966312036184767889683 (-375209959515719313489/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2253107777823356469679854539880054165280885128865222082439929082695597358116888768465414329197250341096842249944083569833316865003239898530975425030172075959083665473121844257990296023889451442938769977840558601064301859629094465874628869788139649 (-931221623105797875417/250000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3258972806106320394004383420991320458045578890814293247298589915454380492670522424553579206720528393946850172336661843171234945887051379858125167998451423381901306690705897220453183117733787099192832191919764722897504648528834150022957294931980417 (-1876788971610519681/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2445766744879485362377503456068084895179209412235946706962076472728291503790368599930354285647333031681830053591153607999688573795406516005815578293711089862978738335719223130212961099620195039659438511787729101925223296394795308300699549540811027 (-468208877185694687223/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089670055625822983411058027789925198345232104620692756367991201675751464285151862259014630786064589046255769048904643274402532871420542849819609454496667117251594018543864219890563721897857716715185666565478334420532608134493935625707549226094721 (-1857508086258691902267/500000000000000000000:ℚ) true)))

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1933292666741591361466249423762800003041809391268568692529493110063083625672222679989245647998303469806771598908528482311435230440593620237754668460815685426591173245852419773318035247436629357964840595008405152221630711744931489081611010448982293 (-1873907952526069642401/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1364971363035191094590565266428883515335994854538665883947169017814281823528373996558750334442407823817237757929995668822171261185527805543766806384017394963214765770714468018396178334187904259779784454929410171731304360024483190626165732002967830 (-374798848866524781267/100000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3235079669436634671551817083381526766928579108656306386356093931686838928639992045342449345394756669404679393409464531738456782058961610187221301475715290747945911854347412296187358075071366000525464777411104318280506675625655668794317768409338133 (-1863029275391267273583/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1686737701840377326609142927142124002141173598042550147414898043709904861391935667445976772526673835674731708977507049470531634954459636814478051897636800013046426208042567971795786752339583807876484357053764001553346222194191449488103481365897493 (-936844986385819581771/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2682509778636579170801726059780011857577491179788944944655594765943222247267425143054948906093169201594146443377140610754314878644708974942863984261485451410426916705673409624600371799956851925250808764661275515888720115714642344332844653088190742 (-374787627788484089877/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1080184035036491020491883649571090798420150589666555862447918625566454639977945976737726456671712500473945568431421437659592292263601614295982910590469458861511704598740758992197858786275547944268360220304588906924408370090461573477413839428083990 (-234197949610183261149/62500000000000000000:ℚ) true)))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 971 29 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2374787033588048275335794495576858278453789640304809008346563998080700402496288198972998327855154383231502966827195766333327623491320486170628253574822645840625381901203909431924089742144925377816092632703542483622044306037812486281087780047221011 (-374969707690589169177/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1483927724687444105981963555039021524348665063123989986810449881551936980562710725227673581653023116837085275696749670780782032895470443776616199072687355258526194407418670617006033182531144588192360667410522354837190898016749545529563120570925331 (-1876930513429827689289/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2848951675758507514460538161849781613114733108197291365990770785081841469552378086316069585082429361797377418945629308969081088346556316551463763056808760993863844323229505155598803800258745100306304356015721204155800187703981513362741847040184595 (-1868407770043542309633/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1463639274945083099544251006599924992548359477989628101232286028633631134809951059259839512739181923444500634809977003361259827243580079377608478408618956439316213907976505088417863300486922464024428471269350082740952842673718204261333152192487699 (-1873827574782952423461/500000000000000000000:ℚ) true)))

private theorem packedTree88OK : packedTree88.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 1064482267581353400545555407098239372121482436293722548724369561281058219378286301384980225339613147024306549927128552418679413399661347061509370701367543944630894125579281397988574321472227349964221434184315023267897186639762606732155136983949442 (-93453576628490930739/25000000000000000000:ℚ) true)

private theorem packedTree89OK : packedTree89.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree88 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1983883413182478287104876405038702931861229100966606809478004768151791992737288565492548173589745281785547883972093298854990336188226465187160635288489243961637942577297970463037296955474144090998019953596932308465998246844577367759694701794492691 (-939872616035956775277/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1505270918869042610005325685202280236490249646184068733978153463675798642246256085052694021304927905643780199290047607401762867104585877891686984109190417283828539277545296168756635336243452468473364664767487065796727305301282549700385967756648723 (-187984729539888753/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 925631233695319207379087542608730505952319230400554807351458081685377953900949449920857438482329432349676156586280748544723235055641785839327381075151853461788721970446090718485179141138957187477294686911594946153457981972753162210830685460963457 (-1878841949270009810301/500000000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1823935953742724051875785119544787728821280998575082324621260672572281599441187257073614716243630355071120810320323642759921709622542892227885499645719016050597410993503577746664573581932898006175120192915326408692739583582372632538755952345997589 (-187310574566503562031/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990542687195796201821951580368073885571453714732978040708721970403836519197577056938974753484496892615031480986480848185365117107098658332808966260780751345841188744722444625362020310085520968663418747509743637624114419232884838859166109697909013 (-467131906424824657719/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1395973488685993165743906933370203507777602872769116239561239144667718692113827606047257670330372040806786725024985625717849835038555699999031078836296290778603935339007230376422758347763992100942276709341540391666246301804874954882086411933159701 (-1872538884657724162371/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 789228168561024600500463794630426140879937173958458564849591155922300976083829577644744356290248327816473359386325668009054010335722108008021587301686957788152638897313542830969465191783744145113431919793064989434373865648083092884455214438600982 (-936717156970336187871/250000000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1721579952631233717363802722375917547157278900155940472417761233394615161491586973123943530836246856023491770163624867458605736317325808994490825010514827764552377769397998634271810870868973399920077534205076885158205615946257939925338335495389461 (-940836290467216487811/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1556389792890559123358417812428214592442850832473862073583760600419045191441738919433758058969060768650853504576423732502163120836723787649580695383305508323424451859743549813732242712088253161385958241573348569439546383758337020442115667866439957 (-1877843483139996519597/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1032335796047370958061827258276515262092336265429397233086512808825733387525354791487397990963164352676473353155825290315679863815432356272808546968082084889807726968776689005113074095943884522435257207533918548941105721999613534996687427120091413 (-1877874366823720146903/500000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1023218797032427848937834267779628986320462645982650415093368440551087378457427754324189230012698637951442890878354867988563753661973846846657596910304647502849564118736278912745832270953405478086389742119229156762675262364132444844864652571099414 (-1880943897092571435597/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 619465470016865268421328849119612731194085674117655613972874179998018321090695868585098815086564341141104518098630303123777245508044750474256838991784600323321210518877057993868460114841924851657834486218177178060278466975507812780927533189013782 (-1865795815317762703629/500000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree87 packedTree98

private theorem packedTree99OK : packedTree99.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2788739870086642179898744313720073575992269146398932225505967184983465308704258708466313474097450538169164951896862218843781725523285053449018437979323211954456667279957431705872676641625206557067922098515846406326146880203684343019402555108667660 (-1878299734706490226683/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3242390730511386071335237602197089624969823249181505344704059610298180762630224390202427082461861443738580276276205312594369518923827975442376022569228925381638709924005578767132023857160077646951539735348101243349185243695434714727132294811328641 (-466809907394741982867/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937029217933103680128345812322756435842458701991754425471074230135357434316312329140700118265439130979797570105214268081139251700071562771951100446116006179266485065136117728365949399860937895922617295774504431197754098052943165654940148718223628 (-188271304131582933/50000000000000000:ℚ) true)))

private theorem packedTree100OK : packedTree100.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2526001842532279630629729473452893474515222770569107586737675874325834935076321442276369769209699704347954289139554396207048908442354065685380529855380163098892286101776172977060363052780034583498569944825394168116059205825947144573066348296376589 (-23265368971728142989/6250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2388099958825675276883060002358343148627528960784339023296687709998849225923925033276869512301194102874671540572870476983458568040767206488879835213441971994913824719182419388347993244804485961259251306052638363477955188607459825466043757280829717 (-93487632924704452203/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2447954166176646311398240405282540594850920560973615023559327544332367182119071023215452466719465546566523956190346136032064716283003766992220523843765819694434000118035498033698349834167093141111710070085661253708112516663501619374665339777786134 (-5863683381123451071/1562500000000000000:ℚ) true)))

private theorem packedTree101OK : packedTree101.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree100 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 971 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2001360435292644634327292590855357042013995619204658889355172736765609347282022903152119518750439925081247225343816314491067788634520049815075399594420581154689909409137468951504418643677894355613378352773521870205344029177134269123901999042158867 (-940141956466795637097/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455539330459673359845529947404960708971779100618585207724108273149518969296351696050521565550328270319953278819025987214735417859295354569121922874804505704719751463023325981370555820391920022353146914703832364940767482815985733884576704500015234 (-922028743124801683581/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1547728510987012694078547057144387557981154055532451009281859893826471204653965023404661016606056807003271073062837133875458297089665912852861239319826894146513788805275964394745217993859210843336483206216721003204838558923497938151115358425591936 (-186856222848055235241/50000000000000000000:ℚ) true))

private theorem packedTree103OK : packedTree103.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2521720195858429127686967747371737117373171343338792069805637269676807829723277543127175778975701352582799194296851639122287282380660509988066324758747355916905356126694223316240641884263281777145100299736872194667116131270591396275253496357052691 (-93726866072235420123/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1777003941611772420918996476729200453810168954260212077597371655028725153951717786845336886578623549112307704851773034027912157235505096416700798756144791407859379128784154595392729482948025475119342529156904940749434591005240066676148207278694675 (-468984032552123083491/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1418600171458195859840473267958460756742956359440704918688080693593795111532038023208512173627313598020249694369239170615031339659677151770240942196377042252228390240749689304287692714267925812268123081059224983501924323595613707737943159250657409 (-937122768319525170387/250000000000000000000:ℚ) true))

private theorem packedTree104OK : packedTree104.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree105 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1447747104421569319882289551549714272777596088325487265460791858660733269418688218247703292871782463006018508740225594124751563650474611165384510616348504418964937743815323810062396304053879450751931456406187668888636488166797633313340008555573525 (-1880669300931786154443/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1503033383275909601341665043307601430491781317375224414594846980077487826169516319193946020725958351753071805903047152058580128785123669109116526281034014341637888812070088910255520475940936547500435921222552107344194525410547314549843928402231573 (-934769462301036812877/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1060205674012191020464362312005467711968310642094538516737549091970823960263484492786708462100929738355371793328584091792248520845850216007601110518169838993339413283464111575399983844590167737332219241924872901505798584802990931959482485022073110 (-941074908511607749473/250000000000000000000:ℚ) true))

private theorem packedTree105OK : packedTree105.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree106 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree104 packedTree105

private theorem packedTree106OK : packedTree106.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree104OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree103 packedTree106

private theorem packedTree107OK : packedTree107.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree103OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree102 packedTree107

private theorem packedTree108OK : packedTree108.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree107OK⟩

private def packedTree109 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree99 packedTree108

private theorem packedTree109OK : packedTree109.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree108OK⟩

private def packedTree110 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2803848054022595923325203687706170794883520574559613111671995911787378251874845771364008008007448827089875706635247082892854834377130803868138439004330723430550562460061809364391949084879244825970256533889777198928353018489150181990230881524949121 (-939105163107648297/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2686021191502637960896588034564771958525076428035150398124298130681374579461863402807437051018613008543933300167778560802629952830088779547396748659183525177460563837640179873536680268049020699039655198346403537585171002048965638498918130411012371 (-374146933304734611/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392480167087861361812901885550881532710239717867476152618468483895883233361365695281924434899679549490860954495119949765674987113665327870167636383692678808203544609704188747745560063418556299628396896809871464892915721206214073523507212388192385 (-925697218085362107/250000000000000000:ℚ) true)))

private theorem packedTree110OK : packedTree110.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree111 : ClippedChartTree 971 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2586896494557161936807031150958989226151112576425872686778102075523204721616736691539948580673457374778633955294982037244269209040872029487770075717593465383157239129105037386300221672053719252657095194806875887703933911788577142524636434425536641 (-186344549937883044351/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1717836643935112999432407089590498809890374759097441200884294158782557247458853359102593472713659117418883637914069465378687900059860860262764730543718757175221907003249306285705125164342719823096946528045856272173651957531939961265841249990820117 (-936840631416114709917/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2247749298912459056922766866188602743267722725408646704390893799901496463207083553684705160761505992070310968533276743674967164802103159770847123115101459907081265071408305864343990448284373249753564156738012533398139426722937125712320209641177217 (-116852376029715819393/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 671328504867863332132257571384154325339588009982401607090376843840753570079040983302937550400352670313584733629429352551789776574552048448174827754744059278011353797776292975702401020714153775995078860352275754087533230103989439020830079033028886 (-467547931216211823477/125000000000000000000:ℚ) true)))

private theorem packedTree111OK : packedTree111.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree112 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 2145779964497281590833504626473825265279627402376200211308869407357473730230215124007587764872403687264934235247337127678069678939517130664347237739837676611806054110114213776159288042177797169072568068987747720529448468089634177818768607497908353 (-375596294713330113/100000000000000000:ℚ) true)

private theorem packedTree112OK : packedTree112.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree113 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree111 packedTree112

private theorem packedTree113OK : packedTree113.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree111OK,packedTree112OK⟩

private def packedTree114 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree110 packedTree113

private theorem packedTree114OK : packedTree114.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree110OK,packedTree113OK⟩

private def packedTree115 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2291915595775785773667503769459694858050586396012913949684386913225693173100886123706781542074768115178413730009301718454543791931584231776046914446274001765839275761724071506115756646359000146396552023704699396476723835733402971409626809984553089 (-1871964681394637943/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2114147034262356036309802130770652753343998621996261121076539052658370505585044959745301006739959313830345710910621062791771042692941282188690920957963428497484958895736216167441706254912214324941773885814480804232063365013120435793466060762370177 (-1855027863074957871/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1918636657534366413888279507535504329186265853007639952998195938783533372640053536016251681148799573132922935564332100705841814646819166825113119172479307658546481458406424583544020739895697769074310858738878202349868293794412241366611468964176001 (-1830083456651590167/500000000000000000:ℚ) true))

private theorem packedTree115OK : packedTree115.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree116 : ClippedChartTree 971 29 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1297811590511990042302998378651184918749794866746728955597402658635310934155404400113689747958394761987660326780282448111929133589919632629670170104007342730200675520915429783018458317831907254536927052794118254515744448452377062648707006599168277 (-1880127629819771388843/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1751093131496719049232958028034180601009632898511573453031911980525839772430985869406836478994357727544846799960629303906535791837503411523345294571992070237591552544062267403357072893911654843894853561260647982736283872588115837387980600379076885 (-1874445148623589832301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559351875973846308084734999919134445747216514855108882992432740507629743343719573630927940599083985635824994996771665779370069898251259052063095882205124967843586625890253213844920983453690831699459779632858899402293634474272409552519256315379989 (-1865842222804513996551/500000000000000000000:ℚ) true)))

private theorem packedTree116OK : packedTree116.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree117 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1285309766717487689441356715108631497155779120178013370344558756504926807941999585395772743212374987093352743198721416428631165599501920249414623680992709878512656255461472226013922794702807812034155549727576245885319587435751242727780475919667329 (-9364587833068711101/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 969500517400137892531370269808500372552117576616483825546592223626582625033887506858095965972778946482156629541308505436015767813483240983363118744402265638561126676594394565521819356117943856120170496645079780675375913973199126972895204327362838 (-1855065307578887091279/500000000000000000000:ℚ) true))

private theorem packedTree117OK : packedTree117.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree118 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree116 packedTree117

private theorem packedTree118OK : packedTree118.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree116OK,packedTree117OK⟩

private def packedTree119 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 16 1563683116005040812698434739591069608572509260704876388877077590651376831532708579437058882672009665273385851189138213368930751053470612296386370982458865622172531945776211864736738127183004071694764872385155035937826588740681332520166614234038401 (-370886373034247379/100000000000000000:ℚ) true)

private theorem packedTree119OK : packedTree119.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree120 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree118 packedTree119

private theorem packedTree120OK : packedTree120.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree118OK,packedTree119OK⟩

private def packedTree121 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree115 packedTree120

private theorem packedTree121OK : packedTree121.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree115OK,packedTree120OK⟩

private def packedTree122 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree114 packedTree121

private theorem packedTree122OK : packedTree122.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree114OK,packedTree121OK⟩

private def packedTree123 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2455322843063606385647448097708631666083799732313791031437896032330491117871220225991111620970562811591055770915682775802919732195801131230019586714244154652066737460593870898251290095082209339573022003482338047435258261494969650306843181311651969 (-29073901110543423/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2387622284151126179528058539579706014132073946989118877032525326097212917230770423925017203751830319605351529696171434906224147229400002446987117675877469211934194552121636873131905959161296212026236321753915324877852577593148476906814845054681217 (-231046379003622141/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2037298141876484039203634172448187961608391507829176938862687648182801805881579387997698611764993660518062068351904759765834574232222047986009874850367480733459651679786741776995011268078006299144638971818193063033380422558243172113032761419387009 (-914254960412029851/250000000000000000:ℚ) true))

private theorem packedTree123OK : packedTree123.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree124 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1974551344655143713515689433214457880461121086938086892620698009650523841819843462077481448101306648797361038442354049823793609791666629113089958394450422641271647762829919731003262197571274862129213988796565732785475486583641119411810750651424897 (-1875996813532259494839/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895262714347847814945995041279987246915645846076998385491169694182873806493720241689607714123145473375558811865501655170160569604856503343592611135108408805942795846280773761022789681184297317950450972737001712296721463721667618219028698171961622 (-376300141166737879377/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1739460259379932107216207652033654006097571765283276751253905789960630544779104008108029836162539980879126179957599401573761287661231287622398272687722368459072611017955772698112992969395312775078925605062546080963244627354366526624294302511698049 (-370761281105040771/100000000000000000:ℚ) true))

private theorem packedTree124OK : packedTree124.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree125 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree123 packedTree124

private theorem packedTree125OK : packedTree125.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree123OK,packedTree124OK⟩

private def packedTree126 : ClippedChartTree 971 29 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2709343118967194289129807110755608644088714566613941442042965983262102813581072891396644303838374620921431139698203237327245269417488220672925900922626071307134104067869182470037846574415379547685683293979528801673421131066783411683417248950423681 (-116150033652413352123/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749110699549505950145625391501123467706705934767494311647185480575312881977699873972345956787056344788311446681712289223536512724212044652354643772626818248475583974077621266123281366510839398527037515492143887562162837240645180020939671286677779 (-58360381095028957143/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1881031191981297071992657578801962359614698382159264971178175334169658566222882900119384083903593683765042884087454099617199843703118671588540914246447759531927507168773230245604884699220671339509665314756651414281071983620400555362536130908639361 (-1872655787743114334673/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104640711764099113797478854474177130809591448998489210778215258432965424788735902210907371492288394672418922665381397083378818463921782526629317405155712163837456205967367915813749152902994701930876612759886038032755329449801172131952044107489409 (-1855282381459995689943/500000000000000000000:ℚ) true))

private theorem packedTree126OK : packedTree126.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree127 : ClippedChartTree 971 29 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2044039243998811817531584583345135600264352676019744981104021710128075095111082298446644890419075809684104098420218422702914438604843948815294820956438246647351601732827730001207505072227655309936685382232588741747820094008363666126834643496722561 (-375605877245579269707/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598355983601143422014575727739797542290248978885397411021734743960080721398248314629329958974089118901643508956638860972570483453590398580904657574080947249741395566584716408908983862969373152520133141808017441158047651628514447040783480235970838 (-469031554290798450729/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1355561961168593226783520626187704364018878032815888494266860158666159251049063944508139152317329076896673247678835051920508051103064487263993853888170164600351898437292258724273562008879379169468864838376574508426357010896356566327822591453249813 (-1871444336380333354707/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 709605746828114304193908017845981448533329157712484069176731359799932979201942795699588376646357873388754164502629887324866165307782848276489895340757683367129674175727047573223188640073242533749445455301955505842477524056159447400565009654403350 (-23233884298868040183/6250000000000000000:ℚ) true)))

private theorem packedTree127OK : packedTree127.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree128 : ClippedChartTree 971 29 4 :=
  .leaf (decodeClippedLeaf 15 305796670031619983037567923679108692736328388098323488833825289834967041408492251088182527819318661540651935228226560048324581121928961793890245748735877486908443368120180477245382012289834939533856669735432119978959333146014199937 (-234980227692353341821/62500000000000000000:ℚ) true)

private theorem packedTree128OK : packedTree128.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree129 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree127 packedTree128

private theorem packedTree129OK : packedTree129.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree127OK,packedTree128OK⟩

private def packedTree130 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree126 packedTree129

private theorem packedTree130OK : packedTree130.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree126OK,packedTree129OK⟩

private def packedTree131 : ClippedChartTree 971 29 4 :=
  .split 1 false packedTree125 packedTree130

private theorem packedTree131OK : packedTree131.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree125OK,packedTree130OK⟩

private def packedTree132 : ClippedChartTree 971 29 4 :=
  .split 1 true packedTree122 packedTree131

private theorem packedTree132OK : packedTree132.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree122OK,packedTree131OK⟩

private def packedTree133 : ClippedChartTree 971 29 4 :=
  .split 2 true packedTree109 packedTree132

private theorem packedTree133OK : packedTree133.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree109OK,packedTree132OK⟩

private def packedTree134 : ClippedChartTree 971 29 4 :=
  .split 0 true packedTree80 packedTree133

private theorem packedTree134OK : packedTree134.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree133OK⟩

private def packedTree135 : ClippedChartTree 971 29 4 :=
  .split 2 false packedTree49 packedTree134

private theorem packedTree135OK : packedTree135.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree134OK⟩

private def packedTree136 : ClippedChartTree 971 29 4 :=
  .split 0 false packedTree30 packedTree135

private theorem packedTree136OK : packedTree136.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree135OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree136 from rfl]
  exact packedTree136OK

private theorem numeric310Signed330TailsG0S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (6201/2000:ℚ) (6201/4201:ℚ) supportGrid310SharedP6201D2000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP6201D2000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S0Grouped4Support16

#print axioms solution
