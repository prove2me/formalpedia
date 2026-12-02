-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:24:11.741262+00:00
-- url     : https://prove2.me/submissions/6e94afde-203d-4f13-b26c-dd661474b24a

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

private def gridExponents310SharedP102201D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228281855700, 10228281855703), (10458170288967, 10458170288970), (10689652006790, 10689652006793),
  (10922714023605, 10922714023608), (11157343649756, 11157343649759), (11393528480543, 11393528480546), (11631256385833, 11631256385836),
  (11870515500186, 11870515500189), (12111294213470, 12111294213473), (12353581161937, 12353581161940), (12597365219722, 12597365219725),
  (12842635490750, 12842635490753), (13089381301016, 13089381301019), (13337592191232, 13337592191235), (13587257909792, 13587257909795),
  (13838368406073, 13838368406076), (14090913824018, 14090913824021), (14344884496009, 14344884496012), (14600270937005, 14600270937008),
  (14857063838927, 14857063838930), (15115254065285, 15115254065288), (15374832646025, 15374832646028), (15635790772596, 15635790772599),
  (15898119793210, 15898119793213), (16161811208301, 16161811208304), (16426856666160, 16426856666163), (16693247958743, 16693247958746),
  (16960977017649, 16960977017652), (17230035910242, 17230035910245), (17500416835932, 17500416835935), (17772112122593, 17772112122596),
  (18045114223107, 18045114223110), (18319415712051, 18319415712054), (18595009282495, 18595009282498), (18871887742915, 18871887742918),
  (19150044014223, 19150044014226), (19429471126901, 19429471126904), (19710162218231, 19710162218234), (19992110529629, 19992110529632),
  (20275309404063, 20275309404066), (20559752283565, 20559752283568), (20845432706826, 20845432706829), (21132344306870, 21132344306873),
  (21420480808805, 21420480808808), (21709836027651, 21709836027654), (22000403866236, 22000403866239), (22292178313160, 22292178313163),
  (22585153440828, 22585153440831), (22879323403537, 22879323403540), (23174682435633, 23174682435636), (23471224849719, 23471224849722),
  (23768945034920, 23768945034923), (24067837455203, 24067837455206), (24367896647743, 24367896647746), (24669117221344, 24669117221347),
  (24971493854905, 24971493854908), (25275021295930, 25275021295933), (25579694359082, 25579694359085), (25885507924779, 25885507924782),
  (26192456937836, 26192456937839), (26500536406136, 26500536406139), (26809741399347, 26809741399350), (27120067047669, 27120067047672),
  (27431508540624, 27431508540627)
]

private def supportGrid310SharedP102201D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP102201D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP102201D32000N64 : supportGrid310SharedP102201D32000N64.Valid (102201/70201:ℚ) (102201/70201:ℚ) := by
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

private def supportWords : Array ℕ := #[1027122580982025255600871365642677143455266960190247022498499229469559598420138341487707500952406836208009535897121611624443094988905543291566431290556623098063373206738447977500809727874756691664946078532019891874423586911420721819288765680990461664633852704187923499954587858058917185089581557912624757593515393274483622064949544515522919831026441434675984632256515359120356357248587326592823085098018445931639411,
  756420264887584199638670376041911921436061148812035541547207340494460239140812322154900448778407771724171904776917543783353418678458447364201760671160532760652960452762072421454736162392564012631051442973321768554471620414502362139423996279477728760003793628921249672453342186177977609729456500156398790415999581360181520242764631971617798166189709808999830958572260485400135978243728439537016866417883232155591211,
  990898082715895863108452598396147647703154420561304704737391597273743741378229076055751623339484764199959454446601083094337670531336750292928451749203727537481793513429329592786829634239019354065814778287825150115117909858092953874815266263679449146804666932874561422934471841299104332498937834933307757603154372676753102305817722397165051625918409994068581745079395434979735911598907310260530178643392763020054222,
  479871393207411321809575646888338195325020077748727756204848967671560879200004467597308190847079149669083459909385420651365641840315149721120166328742622445062090044268660318310119179217378211770232486120062891859298151223978524204529650858139312189168535764660938762380996213561236510234872660074785816540453047538940983022223485886292295505715253962902069082002483406026676402304884377485602927551306400418789307,
  473692105137384237245956780262829928645489856488394848701729383191210003821609790212846618558252683714601065164863864244646362244288407703183435971229683349241477687235896790135967236001645564422049367045403124909012869322209018549768735406884251993693150253974610093434981910954476868210557666894678288395715717892139722692623819907282436258558382305193948849740092481231962373190911477409724290518390822620798322,
  1032517342230834440283478391696571009949090280405524268062110770038495092804810443622694241052016108121102162507207505200698265618122238918063379716749754099754950915963466487238070109391061979431943647333135586858031470603350443681936755913724930049611784294542985834501479003713491070645231857549708056515021530129767629051099821869947187721581271785774224758512208289447182278538568031704347305611793406126112128,
  897727632599417482778896638206389692779708988664323611170650283017945477067779873290331870997441934895797757545927768918812962203625545604732049087977063198669442867911979779633350077938932213099547098329297327514919679427554148108537987974084804369122421739954744607715256739086244623594923737867020181703956649940295658554206192547568389796174798589405641691060019245582217836030614577576773387409752977498732839,
  1042123938699882944529721963096320966181516699884460318623660571623095705822257319790456632844335954088633728332613359068844038876375195505713113419802093047224755815823346966996024897525716049764398319514687642917693047797979603079928363666451950464702459539435977529532548819206326603609883898809985070883670130426776189734123581979000069471435864483748404012541555708362706940305546052717369919841252899124559768,
  1161238150698751607078614826960806966496713682869107745461774679010881017852738577708613454409126932668451558505144501274093336523373822540264220603883123906219536805054178045045464773472917374115662167467321643120991654584690885811103337120437329576498330199993465390550179211239497676755608645093107514313666083865002350473880730139619919587268223059482706414162193568769476542841084623548022552582474268613498699,
  341974764151220880626125778943782846622028806924241560621799026494783132960037574354548615516795022331628836183404425749456955534685445612613708606316914698497330401929196887567009827362230801917336710287614886831401122776962831651148988948231598136443657121764202373810524868083811644799448690422989861866465825545470909579343314246567296132328814088162348816129885478674893129747691882019020077402581963379194147,
  863377410412535084307977657005372197940044827306776172138331500750135455035095053665907558936811798339369955130106175077102238059045643688628823185910693754896870373890944810182735080409869205277386968151738838920176513627203494506328519030711107011248719038154904850700427548964729079673810928941067012309310110012075837605805972710133040894565511276701798282060158552439537045102800758753489937812359368763430554,
  671162549652429798700876709464523189303705556943061788429221104033662699286788432606496040167520514242582803287197222779381915418359393175318804071756819368691066408420823347458868049929930490599669294526578670908658496069920657990603313669457950093295022669598964078648108558001199161463054616567856935764781899510643707776094022401024711182813387518586555476296114562698340736446776315223903070554097390865491751,
  487233188664943076598062776318389134721004079704577915042564831705574280015558952669716321855936130598388383037871474426321088445493410991540142997061925421251395744364500844932743453208385305643034358222441306066820665243713835212772598054975336680370373035693013202301908021562421954121934883274035649292998981251309857293796034249907570360896505390248202762309548254137884761500836526410123713321356268787141682,
  784853913271306973902025965254062335928600326198228906663923432277413950926994584557259541334561248088034434918957926550995551186502892291716095021990898480842873554984632073864853465119107290196607284796459829450277268644176257203424896814698970264308702806551589019014082862850637100803077814166372793750982391511860335045078239785426269545905811893933736610547475537303406202542621168328711316376097111044164674,
  514706216905497884491836833515862081961922915432187464849716740847094362638734160735045647048693084980438448554725619475371159669826235816992383720757181645185232978950921028410535741540962872625790169060066074817193952311213878696836268882078511405940101529095314371941256063348568141638492071719674799500964929168214105038395241477960094991093802636852601516115084514260378540983143547096828552578919180096440755,
  975071343911916223962424262046650886067470197229595905634981966458107537293551140029517475076436492213990230987548331560024963900867449468349397277542434336093524713409364365616492412812467224284213340178896654009870740915491614657575767661783410886763753672783627915378043964272881405040581788966521754263741864981627689041633939412614771012560458993357184490633396613416572108571649103962969081812340008951542717,
  585794771079086502684244782288319556445767806653433105794879408996420636500764309339922684981819071348873747187750123936106854847471355700567523041948117675456741769589077945659708680813594632118784880109651033898275107753258262044116899860113759893261439028114803885570802698712364894437068534892511561855045379304485098836187635787127651559103220620764660079348705297410705031958699811284571418528173093728639144,
  1034245945515016660914417713844712175657826570778008082469281580938413393140838026560990072805900139645065429566650588699503605663187953092453627474376969424192354803819992298922061808220010277061313622624227094891253552807705363730661953593261984922997211728266760102709833744884993082238671966430634052538860216934142409238513348613388899817426730639630685603712945033141630674579002791751895933896733690456109681,
  611783079359841813858854855458054651974992109743628852980510917919812782855997704697979408812292205357742044853574584902573341286910834264332040205940801506082626301996147669695384189498151712333159000985071058991564832105431556142669424082799411394527629220168188637742489617536633819311211812345188399784900167424142474782901734410709343479743985978189803996955581976531719703722459009509708629624554535871192080,
  564946325168166071397580477339291900362201401830205610800293024715865585208149874716143410802627063041006423112796964950481778707679292064873569322596602319842212980636179411715361281583078413459931616597967354858828022562279714845737314517166184768278100909792860977028429857768439723574605449428606171359942198210337740830094100432441797189804479897340789854112886634877524139930341093034240983310710640937458519,
  1148624737889577071233795469000766282669238598412088532813178375575223061237809769504791546867640024797273987594150564497924468491886139165314518221746679815718092234721586367398181973966331419822787772122765384156246085071123269206077143746684428093734712925733587307060953420328083889376851519127344672222976804974428849446588047447435083591534586145451341306525445188218765439940640175152051142540936543033282674,
  623429470715882410231135687431718105031466501424064980868572819198604549288656740436768819902818102900409360984317733109662707537016470731689061894161955550731226285431225664660919992819254387121741973389393708443030418344394583781293238605891097198209135901981623575378236118175606158805317547736607698520467703303415888095053509821174912687964723951920129009460582481804326878956561388463491629469393517463603470,
  430003498420567627750675367893552246717798878926156137332756532066856866116199833353533638189081920884103990199086217594922924051039585452487202581748466845097626206888084548029149994409562995384294408565100610517363649541877190659707214357765246358164594903914563981479932906987706392678164705822605847532349442542363817552284506597815423159629024258190081169766419380906117378108705787771652412455589195621074779,
  767638725949921336239441552179963194131222690865692672424597604553578313035829414475768967335557062429556304910106074951210663734825002455131658140050363242523058439600108129394060818141031285118392674499030450246178070601633102589776328114538247573969024131086509663161796080825460931221280040150105807180508193888998495323938546944014519903682005128839154182824195466315793926161117645113448635868199718329910730,
  712066123601018638642554389037151245845758601132722238407582155218328026225733796518428470192978607396078829472921612530321744741234098941619329033370551332054713239841993070087303390707179554867020914877461490708760867882915822174693137001379509367231725118949697589966208642730166610806730425772250394096078813924795122666327643962613822384700852727621627013531699588628394712904847281012124555082345914896812896,
  599712535065807071575219097002557038446272240806841539033593508895803535100944177944421650863282171809665457212856974322875903444849027206804509987087905546344579738048090683965393106595974248410286176891340807766868767875345208242050878824482991407490309202006395269944469164977653680396773374530969281879086648902175411141324075833157478220126073558997929155573750181464388904797578287149484387016322623203401474,
  541448057415536324510137513447819909882950039568974713176537771665357660939754769003849706190889460323853942191164416564647926567354998869008089234089407861412465357059038105250805219229604719473056581251253045464972106906394363215441639506490026458484222382243273391115388508452404540056938125904226595463409504100256040273959951941485379909831336653421017247334051671791847833784284479324593137199143198144473426,
  573058347383097262129580330466029614133514668490752791195660338519318305619454847318064443191760214670692130676015226594871105938851982834799255231368510828075389966359161336288173095426145292402895570889157402831721723959661311206163246173466519028204586540931234378336184170289572062463811813491109318793009334511367669377548745859529605391058501018804274321254435379996046438007355478835925804360430625967186340,
  668619101974486276865662055867795935447661461135957551278147751777872909056458188545544542137386822835135139390561732076980310675583332286560412274771948694692567550431447801312685840563085581911455683902631067968508664417914630515007110878390126398359126525792372651054359624284702966412679855682406688562943605949204992784566582512800889670217176990614781491736225469921534357373697491760742284919569437361613934,
  697716404356746563308541362333098501440217024814766105428513135726605083401117094883947656866280876434208814311887946745222654654778591264026287026061410830095396225701131339433754880750235926897861849120394149377937852034333848359574345753784279861322396995484338689194076641462039205457203794925784655896411304041579745761926961842659687593031277827183339228864753574684630758066577512365514370527213477959231234,
  645077876761552514020197586819123329902901466737993533142928379476452272893403320280448207578187729869379374687223558368439422322472079635090076381530015850777100308301980711364034989805044878520260865553947634913509951317085177986796279662674015324769397609437524377326542495021754038509695535928624523244526993681202252245193139834247156906732738298689513886794825548685485355282069191938087391805136696724760243,
  442670319567077311805037683674366067109662185275831547307406871839616418877843764326493391448795198284412497364079470596566004168135959744418757940240855079859205461227095469385980468762912826820625183604594721211264201976532379073102144823929947843699351810304332425992914694786633103166699680228682354648911249841581975700778691772307266701903591575003593751009636426020909143713943441624148641821284940030705170,
  1071551738728959347125313186485624215358603286293778556105964725165992125741721061585146590797819816939788453405534152151637387579841259730351517850655085591541411017272595966418052201847944670228004755971728663887482969149057098893818002310661490094235043630024024599268392487146412370486336646416641925607625175787673146291246325738928445276507264550896207767789922843633348538700808785371221612084129247293637937,
  327719812232774941025338931361818669966185410188704480682511565011035508592099709867181442392668241046949057634614719147234470411130999580472928323587079239616657665643417459917845713922447002150839197406898993304982132301647985454329535945868209498310042808432440867109157636955433303316742889994009042247615954537741404805077971624134848628385923327579545333657740778792688021216264939486936675814203916182716396,
  534545047136641178435912168346904241934427393010941129982415317743270044305257267707457222453536916104462207122292303135144597773175706114667438266854205674262570705600563028844072784045453712469770752985325057664610412661918970938485123635139178114202220536868771616517922751920512768271181078638061758220029293509902762377054739829398375931389812370924923994726434189521022634379358401656813674639810785047076000,
  873270704508393207472079751400635928924995539583696377479639628555324060080559288622609591367514299760090333350510845300474596898419237678271151835818910750840989021485279551960966357760894257307315360727443114199692189126102312428701797516320429890513436817633083019636879862853624581678260053815572736891838364849518784721423465763076274509721885900097611574607235132311871517001018258560302481046407905500069769,
  587329513253761582363855229520359229084203431037059532824228614855806752101193825854923517887721292881006309109836548539050885131651395002433199843897662586892324349238989772193225394151879298171136451919672401704245699643355072162982284860307582621762652311412017569683664884483279414353121124318474979836379809702317939062891721322253426762239313798415152027693381729972485899468356302604659950353521697175697942,
  766663379240198315972103273246778893263522140952171777776326881445449023061678572369634536581082878634476924947997467755621596648092187582105427164668791647412687955941014147673766198340243613091934443614395190825527936565106158324180381847380926657826787270854821970086360882132122833761512640756991255706244984178330579927502524224262294780413324986243785632897089315951474081478636817315354453687061210313868462,
  1126693779774980534378115740558366489875210614341103279673694630830688248486541547074144689104940560119058820821349347215580724738518403036022038737810973582749655757026521188850932867446258191608263444052355187702619001582559697212628146900720638257025256010053949370643266403331529539099302653447165344126752973617327381886512207556144287442092692778643889852029827047110214595160452450668973127603281623791972753,
  1145307789781770406029154118324565095351246456314499956339228012403895892594581804485691751115020393886975401578912129733023884656958108115011360936559946923905353389623198191794107210865778941529116550779315564680217357060017897067873056765148586462783682613137652354900408622972242815494612949120878464065395651319311137450354179670304430276745469445685226334056723038475534524325427435784822246249939329319291357,
  798864022743757165291606080196441206011385802142201692219621434671990221099966826156115393447832073123950603890745917229752704237539343960431183364144136030765059252522900919630769603860561384426341605142627483917529453531867307206808181454890736564892032427226057301649799939359578141292234272601753489205934729911460578015944548563364233562095210180728561738436219540662513568795047717903428697359056300087549008,
  856695697383027712110145168157824237333148878088556554021988176891918961651335380777428337886281888964930190696728673013246730028587313991952970899529471322888312306468707748238945689749920044527592708324753194426128979056293244493047453288752334537139819996735571799839297499682439553782333324121542540262613839010579576868280680810228523927618916821599740576683728329128738372506544338427789719295833025694146275,
  532200238644087530645229015901102536197337945369956861245745527126587441399538235657374843572030483610467424937878677029310036620623584572349318117243112416002650666257544549818538504313589425725178636062921383518934869345940411666189762360605212946329395613485300821792382502654069570911515081982382182067198961251417239342335024735197740324053307399597957560846043345516260599268366591108528190101807269033862893,
  679561733303826206075928835525202209118358485986111258268656967667137341352173217017288505396282299947932028368156051821118123071937704530076353636381504490689094448669105077388882451213864036809648724745994596868254560685858654641340161503184223793968243528534965946986431322658648632485686647552438646287918763343424906390397060972327924994537335038486997839367782852082237991209144864127706158403760099995288626,
  829595816926987060233623251059546565308837548440902387730102505751892207695818066562446807257357653567979166342017973799024723875416699385733453790499741361749718638203852887855271198069018550324763456335208765184769988685771317810925189480922142730693571605175531799050689098812920551806423400611387106211552694189398769311697884153077066678085364824843734447295777269745071760782502923318293784039909805625924386,
  390033518835782517433421423334672366282969895061113562364706271290871162903796080131686045793048592777194404277365249620099125658894997532526543872144235688897591354064641815836282130522067572364062591090310057085302032837450131477571321028304616415920508159308420630436653748075572163735826031176153088428179112160842300735447311064254940536455293421851673355009271832678308556754816939407757689814357583665032253,
  3979091379450743029077824397321463271114024423148569]

private def model : ClippedChartReplay 64 738 29 4 where
  core := ⟨⟨(182914584839/158103100000:ℚ),(1841415930639/790515500000:ℚ),(877/1250:ℚ),(1214539253593/5000000000000:ℚ),(210745395269/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP102201D32000N64 (by decide) (102201/70201:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1505603/100000000:ℚ),(1505603/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(2944779/25000000:ℚ),(1493353/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(1505603/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(6590717/100000000:ℚ),(2944779/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(6642359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(41939211/100000000:ℚ),(6205533/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(1505603/100000000:ℚ),(6642359/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(2944779/25000000:ℚ),(6590717/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(6205533/100000000:ℚ),(41939211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(2307043/10000000:ℚ),(41939211/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7172569207833/10000000000000:ℚ),(29461181/100000000:ℚ),(39935327/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816909757833/10000000000000:ℚ),(50409473/100000000:ℚ),(17813039/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(415553868821/625000000000:ℚ),(39935327/100000000:ℚ),(39935327/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(4858157/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000003593/5000000000000:ℚ),(4858157/20000000:ℚ),(4858157/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(438558393727/500000000000:ℚ),(15609501/50000000:ℚ),(6205533/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7163136532833/10000000000000:ℚ),(2632971/5000000:ℚ),(2663311/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6308519507833/10000000000000:ℚ),(50409473/100000000:ℚ),(25793883/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1301257561557/2500000000000:ℚ),(45458273/100000000:ℚ),(45458273/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2058789359209/2500000000000:ℚ),(41939211/100000000:ℚ),(1402317/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2001653740459/2500000000000:ℚ),(8341369/20000000:ℚ),(2752187/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2192791971709/2500000000000:ℚ),(15609501/50000000:ℚ),(1402317/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7163136516449/10000000000000:ℚ),(2632971/5000000:ℚ),(1196727/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2135321665459/2500000000000:ℚ),(31013411/100000000:ℚ),(2752187/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976077389701/10000000000000:ℚ),(26200139/50000000:ℚ),(4728259/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7172569207833/10000000000000:ℚ),(39935327/100000000:ℚ),(29461181/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816909757833/10000000000000:ℚ),(17813039/50000000:ℚ),(50409473/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7696276507833/10000000000000:ℚ),(29461181/100000000:ℚ),(29461181/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6308519507833/10000000000000:ℚ),(25793883/100000000:ℚ),(50409473/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 738 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3415164662698343024628354383496232170406060455490308220278467261941945914807969151197898264783619982864041003860165698767965605333682481359251530325310545658295892221688935313140696150364627247356410295828786224028314746422166332842883985758155008 (-1554736351736584450183728483/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409525371820254720703334426286572997211326208946355345128630024089591256633318388713916418667475002867430232635510766310238581955762475382407947658413423011655773916395056978592258575788240934149700299360202911435358553410383030969735927361630464 (-1552169036928218246186035107/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3416175153401170017357277675581453705885939448894179587930926776916969768248206835785769937508915399863231602138619892661440309327660752889836440567215905323801128743167873189895140831343792078761909955830818214247267786892750419712880858331017472 (-3110392688981159981265896517/790515500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3415149399196555262456085047574313455719264415029924101299067890107665335059984784951152789743875033777015977215964209658183658648432361705236272478302616958884819405166788581305162939445673149461066756242107206288919858639756207524134556753830016 (-3109458756597884176100403483/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409547641946583221660652617349280083497378676165893507131654944444820813730614539291930984002651328662842869601321302800798926362674984149673263887255136671532020110816287894225040787686969555986395703452538452275994874949175273634936307900412161 (-3104358428124832607970549123/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3416152726993253187343442164795029277701206937782284072357076572997339041477957720513583364657127177142412127634896550112668743567796642244833423212294249931337622137322530452183838299531495277490337807086172917683017394482311098644635051823145088 (-12441489064826492612817/3162062000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395846929994593961782783659525928889105914046471308939722006750796403291221025086902124610219688518481099960495776510056263142748636287141055931949845710012763767337722377844460396831347745465863711539492456905944731405861191230603082671470604546 (-154594201640519193758761359/39525775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3419169873289474227339748719656116222048664347454439840987492841165325120328680219244165947191449858895546913863322930508828718377124338809480921719002591009677992496968779870148847663463661448738318614363970506963380749839071456609600689859653890 (-2490495467713503218517/632412400000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3414816467319676036506027263467152850240251415500848276186965093399667994228417488135203776276144086693442914324207547193241448811361351601160767015318625884756199971315112020846527298702251407434116976111565659235002545423332261015788155513426050 (-3109155616560068445216023697/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3408462083987524132929337203046100532092823163176045634434756955643190864273614764749181362822152412008364034894501615599200261175314917585657653933323936458001056202820715993295133878793340761962287003122596473232883337293294488193053969412923522 (-77584248836824766356131141/19762887500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409962230953333892812867627853914587385257755797623078621391878611268100725460285322252344110774207769820641622729166995217941334495771712995602384476304482284495475303415112240161467410384409967606592645795443957834994339339588917667207981121666 (-155236793481501541760468859/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3405283733233001695976268319360368465894976553470992109850125006494345553695266746984477116362563414642353720001492888309661810518576419331183784926377453252691899210584264496717721312047059380916741064473350471764583508063081601480057265304006786 (-31004761599661377508557/7905155000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3385134009447162296786854027076650942609359625402528987783136466674984671837069038510252671733179128195717323412664497302851570211085920101115734051478876737214712414830509119798844814015585250050750174603868885839100621517495109700589760367800450 (-154106502906414977375663859/39525775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3403889961934942015398604154390567589467480588769742473613114938149988746544883934881885478246004265379374588796497796743011329551116683206294533963678557067034574611308553080399130782703861823747642335627845282619934944909043246763369849517617282 (-154960358668390005669173859/39525775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3415107333402379081507591854269131113726654754072383673558333841330371265262514061304528309073201706419800514852405152979433114978658383452026643142636712889641026223825808696310326872390425475291845373958343378680887586324186861069550647495028996 (-155471019924698996681651577/39525775000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411551797034565455576861192200103574610563749578487677855522672008739198392979286959459468441695886275653741221962168265158486004891395039055586253178787530283550442268356472408487717927100879807430494671728658314228256926135177139554851207442692 (-155309157094435427892886359/39525775000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3376190222525885810785338728544717188137743959675226017143092930089869978484932549601506709663977857505800488361551938080352492907890945702909774093576661040016902819377580860878185795734119388968454098700331731838330769519807754503557153112326273 (-153699341622154334355891141/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263563447527112747485839193756394255619862877702664425905563980805269039998615950324379541193977695183116687073417269949679717648248783255545117914300538854879582677437531992531194006074803108119686691720804936197385676947422225447276459043303553 (-31137349516742959786964829/7905155000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339242389896259513873194862144317207816943874241436324775101535014639219825381109421689791358416949553726275933581903107516493867406087180732662437701300923279379298572688186920247541380823186621840129918669187979020418512511259184041632234283138 (-76008653450958364217544891/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328857348121019421912706129025504576717131974311464067898294802186847942465028225307848558769084976790351970041363231567615968392514736341796146717975871157851108320736844579660985318191308618801414725375878289407638455821167856450806514968178817 (-151544534978860190261348859/39525775000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351155266525363862088814633173539448002821819143660043063761947600402963007280282977566686744346066542767156690471917835274402742168701696150903360142431986259561177426594702686222374979306161780637847040352967363484208802115412668795114736181377 (-152559636387562189017856359/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591565875851512042055459056826986054157355008409022434948593714210273120709903660845078124848468344844961572485715952006297189496354523607831886336714990310331123638507198621611256147326110315288442101004354612139978705468540612286819122717069441 (-154801103691786293855508993/39525775000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3392557905828645111749296205802845271426125313462931357222847866083354525278621732886444633889791793275327121737710360708778499128625464502922843258793268102389603758400522805467154570021852353526972472094604135490783860666580775896114501721452804 (-77222234894582004227258859/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3222488192104327927351400058120761893768937193744606824356465123200154055714122887593211440549589420540446794112294158662472751517799881002293377335501392752379371612147523620275289725467690105318722634425706905757038524922874813906014718232203393 (-152294733981214073859931359/39525775000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3341942935741576048145057884843927303564490996382996176361933725170362818021570708876969346843214989147169305016641315996872829612116723395237760334431451509868458749035236983094054059004417147064724327442157154719437681869697650555246561330917636 (-152140248538781674277708859/39525775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3397918520587915486567600156732047053327445016775808807407467072827896761128162131413155603465707549478024343879052839236988301701610436670421782056418664716922336136369578571142959213457106529037600655669691516951884652226433229608573471713280260 (-19336064416498006437409233/4940721875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2921207087608066512598111992063565182007508770390273320333985611867458483927805406040865755789403592730243248184074934583332039771561614280086089699973290374837549730733134985657136469165998097634683379724648366131495969266743030805086274082095364 (-3115498951046569669467620079/790515500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3328143714295113536589431227870555743634749931517348360121063653215906787834200328822596243603700035018134132426204921474728274170188234111684601696204460602040100923919907587669622557832227453461965044795897360200447488809096550058093842084434049 (-151512047368730032175663859/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2469671967325330431784312203642387509151294413428211375764571780686912213421144929685341322134214110792500440384295831767527188471460561116646134829124430355181966436186358304035942512672932518981960400384785011856139209055414013219918101586751617 (-19341941939401158034458759/4940721875000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3377997983751275331525153930858007545954487446831208516303184247328641046571020377553008657057141062925781935777951263597053646048097643335217673765304261371939026160585888926342434671030104465246859592507003709370441888886035675355482221003337988 (-384454095410261618610209427/98814437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298284007054569282888489648084226480722563819856396653267791178699426559962602893972629311712129703215235230135272842769003516777736212434565279002034953963864017151500801972001486140177068916868074999561750287657906667814229111512907055394082945 (-1501526993474892723403189419/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321646098887311030366721779037885415371579459719138484659368577975807008807927745170802575767674162671429144005591979565648284302701385172184229768785743764695364560022633143486186389122457231672724616363592102353262489422014016356792633535193217 (-75608124894877856901155109/19762887500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314706623335605571502904999697314500324899951237415618098241792019347122895357896919917921637378936722537496620973111072919255179406493626327834529253427955089512088463301985150102287238894304022763976781866847779238446230949537635954577405309188 (-10044760557325512802192203/2550050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3109030103243680444380652132203525539796568056669260292783759369327039367008863730126711975001805347346132135555836106510891806467142357135973783727067728708061008647921116849486346174675602651294388711171412702178603302285508677295498512269779073 (-24154916747755720071132759/6175902343750000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3417404464374506047972744194525032234249561965802511428556595616293886163077031981425510159971531354179187319748323632518149416328933933462522535110849029154120726726232460509404406763190662240887311154371927885910917658329311043998846374516551941 (-155575594685231776789676577/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328528818175543350704810930222254400906101929734338536607791584602984959680271290422167989395760075957231906724860331189655295795762087529935342887949160498116772764959473278632550116803365256998149088700834991068945722318696781044905295458529541 (-151529576570950887727406577/39525775000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3414042534847628596891114923735978289490840358635573640514010067298402414984458313895961781563746081940474020841606504195722098302544995248847127764134913729263286281923945733352163922254124853803326212809162271242391148496640150266206831306797327 (-30355966138788252201/7719877929687500000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3347663909796467125101181636132431839870547956844176866715015718124312182454930532259107308789200618618410348983433334512980790994790145024986109433032338211816855922609249117420688579292819222835156347427475194094989879958554576424717074544296065 (-3078618158284619798201247021/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1365184661356248938292631423767546915104093803283577861659548988702668477114515582429142139100840280561454697268454130092809687504407727035082849899583474446194221867482832593243466965764127861909181305228554610178137052662445933901726440580153616 (-3096648818367687041981043693/790515500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2808711354721058569549833949562630501876609442392891268394568845605487509774016612221147122134069741206455460624332327257711641578494735522320607393124601894920773822776458476985738336201186875866144784266200064702087325786323144231438151091679493 (-154542711555092871605438859/39525775000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411112619724594334284087191127973726686540468444584236138847556189152452828580500555064236314545310522810288935844661055507847770538349705935129945516425438818147644717502074187307440847856297893367927787383199000229282726681075348637447815262476 (-194111455956660284243137857/49407218750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364555735499354055161285197370511966468435074396143354210840200755495669789485596122770767079200433854162407581914898024074119133597058426188146938032330150896133543965355413286120668245274646235232606031062007856135659689837310380107527099424897 (-388951680533525975939242569/98814437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1928809338678078192539037771369527970031319362834699232937986229090907649688187679246313122444238931993699323827682386534888385617732297979672194526281133066251593066469697976610085136776937097463517204826698594126570647209688758152838888478785809 (-154973011989792331799501121/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1345318562606189796028209278510992021186501432350965170765987005487257030535629276428270369130590822795254446115916179092140016656028644404880434277975946407095245625636035962731692026529450309450855937503345882274509278454217379433710155419177234 (-154712953749903647816280201/39525775000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3373270517799951549091535255838440868979485840084055409529084450050066243186758533496416099278065055177886008664348507163549644169052953869293690461272093230055997361411731463280484743051423720752276401897211882794744589815423617536896337990988044 (-767832114525545327016766191/197628875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2597498272848401901937922546248155869565931489690647445160577356131832897664784109291485374068316292548577577549395628184051403775052979753209957150510945125943834272704780201523409024198674839749611659064270683048919571264201870746660470593663105 (-3036337019638867037647905159/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695620657827504212735441270226429184390176503351873428862650314068025643075859569747667841352406928337072670223559876859040527628699378676546351932664178241176240354427902053714781085091615812376308228836258604999736381229716748514024154100347009 (-1550520630765686473729071933/395257750000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2845344800888946846872434560636742512205636327251804526656782136197045133797474543790303021914433666925664837032233723727138328360404938498863553354209121369990041750025182393543610296250716069180486595668870577925649553184440755229910174452609285 (-77219811159138736963099023/19762887500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3385025992822736109489149664834695588990643850198007347964607504515504950462542835922882800985886133368621173685341577196833913446377280347545301454210591249796632840057793623072099591115412282550424974745462721949659285794690130722040348830249221 (-154101585578003755534222569/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2879665435832018834004668908794862247279968447267264631472593405057766526628263178962545615693178981356481853115625688476411495569032558484326930528323529288636170433719896794936840007499618612213055709541124496951885632438341878788412277773787397 (-155752712284471504569778929/39525775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3326092700777580990614716884480960984025331426998801522260090133140140573833801844283570946177955892888941099812125950937689737519595009158464153067872524665378076860192690411088716559818023093868388186058435705797274712024231309415398729681268997 (-386988725686929783008383839/98814437500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383695776037239885501907842611901711512845267407335092299234614589459562306608873559966887361439845694219794831158446508521117589112168139542448688220605008995131688549599534247492791314490493610269418581944122841279189163822070137942318128840972 (-1540410286551801571488735051/395257750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3070456968142971191485968087773616761236107561444880815605633337958220363167737249035655432676726087454880993138015492993255082494192137021111077601919119820583647690748674493250180729841008865161834113009555950878027199208068962935433116486951178 (-1544900758974299779517712987/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312567660680189522511297903335694388419647064371112385758300456456449646356764971178065866071688756426971572936171364883206526531291399323426000981100234816166695173560164618883422417457163050197770066488744825006231487216147262486864193040175371 (-3097580319659927330438649807/790515500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3322193084446258195237326923080487877539838318761088981835017411225066368913437490849015903449241509318683724452653440577147022411106133033031848158102060522717953601644374473756231191795264638258201842892064468351099460439350819723430794477310220 (-378102871822370169053544099/98814437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411212014814734449633930463108942177183910503220743240423849420805275094648714912952164420702186595149856547733277454211931794630527158315028085814812830865019556240785837744025741680517253583158643213320096969900386832826776627754454087713366284 (-97058556010535122763565357/24703609375000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3385057900313675120189111364582289016917892565856591845632326638575169466391864734691951014622443185426168365613286418617586378343428262245748078906710577830214993402672636542105869587353218952829628514177383568177023112019526632070382710088904835 (-154103034842771681062051359/39525775000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3380476245084207653918511388095014848960286929024176491435248754593540504221487940025404472479517226953105564059369354209110098583257419782976755384397860972272625292996465000791647662941279330107476239995625002471582365880406616462786254753808515 (-153894458603514839355886359/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3418981996773441122214793651795406253478309372526756602148550496032851982497794648597728219576854133775282563347110953120805151042583633702741871766100246801886554443895167725521692504842721907199146458394257424276988865049281719971595040125231380 (-3112948247019983999205507339/790515500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2808623185858342454199702577416421391792222512812211097768411855919274143453245012911920030650247386101553746360925945244660449739044968380104789126905650018730908641849575609675906865037432197918257132158247080069348573667682111137792235601064213 (-777549847972033840058149947/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2021615414728184120227558828609882493956133614120134395324214632273938076984599727538784638617345053721446643845653746769008059619490084002868412139363358843068842666324045734670259801595041237450564696744433214517434988704868367782026811605184790 (-155347378402220849214658173/39525775000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2383704174498524852271073688227455778522945811956062572999237360329628924597588896368868366011596383119074762179590944774029322868859132745550967386964161164866002970329977015963730077785689484530719999619950956146191663506500425917615088740925717 (-776731011002618737084275537/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437772536237921989874675033584691298426180224173517638309111027722223778668765506312008376689330784461514843828466990253851492666569502927334111052634840286028640516711865412463642990288306534134462656898001637016833881664921373643175472575213846 (-3112429002259651902940635801/790515500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2848434982780753545700607484468189109202231526874814735287956788113933772220257981840153739613986705884088752696430063806798317969685425416896921167111822502920975045505471441554923011097244787567366122044386751652536716987295580112751621834490135 (-772839955956102099232535469/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1903376125096780085533445207665468861670388405194622101621234250428234872318857448452107214738982262498734626154045088963052275433426914740441370088840771053411310474595083705671308856466326614744029515238731166814850203828961524667881389447377175 (-3103943980301166659479132353/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340250026786015317144392904535574587417783224849249134873081931689839202801209787056305849632848015570767119331108401020762543459740206162665314216177623380849854574396473084831241357983278087736978782292501977417421163785644396210683176966353175 (-48658878676446777257916687/12351804687500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1627958659722845022212507218637326442443747861431594084775327865057586898386273964168281961170253211002480307474551804692120755440289833235161466651826652753138179076869436129034446193378869078852221638009654463917688723636569855096926284697760024 (-3103872465861812776496166783/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908347505862912014916624090774961059741866645605036117785193235924712113653782016315171665573739877207778587227211155835294734195146155812493292122646123471360202815224007948934585601893850612533198862983646262660304686297163550082447147435958552 (-308750485905747528284724951/79051550000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2855422410733127230429836718040092233676611163461042973401578311940701677765344979731434603388149817557131416695125240165610805934783432690540567747554021787350825351705947787764242729392942980701782734077487379760094338481367819146092360569123077 (-48676083972215428015807917/12351804687500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274473190037421071521514936807574262334526428957511772968869492561562002774256285661812198720760360455921426002078714508013773356080400493717664133866915570394139165890768041627704735327738422442893535823190426654794816191610553945441152824701189 (-389279305105968998893893459/98814437500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3083377444265519373487047483897171531178500985290803167003021317325574607395546906034498921961516757545399674406190931983545825575210453562523369927360251584239473361901017992634310315362753040148100094582140422479750311865629513173032305018724613 (-9724518267497014026865143/2470360937500000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2689602436191721695695314280068107840178107780966122341596767077176123824726968908046304806651803464135995640112555747694947351288581805419478408056281754502186905282179919526499758680818832170927112883734828947462406570415767205710423222077726991 (-3111828370711348799645653761/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2188214426940187085281543521528748910308762518373199583211662449413335143756050743641433387831720016013669801868010346760852139544654750827997560109866163631558533441922804916042447308687280999196250895979890521438910497187271024752115363495330063 (-3109277038897828889369832339/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2020901103682061751141277438849288812229676905149143133755507630986974235734243410777626034467472978904755199894733030906674543069482749807123246020050245446137142256148327017397594263336573473385969533903649192481399646000781218928828610950222095 (-622623195671726404729332471/158103100000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1841042223831650166109476992568986502196659070376917660573784676179567001790910241088691161870420782134020720729544952990163377009867449394892767983281433802802004386730573849793055053490429687715095636074687717734518412554182922446452825879126288 (-3103167053864744957304716691/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758756347083706123403058704680307511533683692045716614449836642059958847759982954425930665611365221533863403917044694216457777320802472977330976629876376595634414927627653240191098946442700846499661304697226048412269854410813637329623702618341648 (-3114046943681646855309789153/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2184489194814443214412374797108483549340149073650330215993699011143040039668223784017354591419613820887987776313507370906850795188630172171526500349050307661642927602095794501579466575419319012553690895409246921533072613069693256111214473484992784 (-3093034061972802044238357741/790515500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2422036141061601842354663446271051284567440069548584890836551541523599359394480774827530526997047026716275416265326391735099454601945379477481802396065920596964773387585212829599032610432600084908966980016127319211643383290793501412551188316377219 (-48268863222716907081907917/12351804687500000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2235861505478271913532432707190732853635792457658350045851287723505264824919170302154891913434473698440231848578010432809336314824274816729907241466245402227611819028467701586983424925869541596325209673088365841611557871175411335594115573307158659 (-621441798129172331950831497/158103100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776283457442913167682920531826916279827066737672910591950051284221666114861037828607394210012464031475856233934492980359058608776070302488814971086616282841631430470573081658174627527076508573992632846806462442204063014451471663826312560351035667 (-778927904104842614065086303/197628875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2588318787245081985873027377256720901209426556116789669680016468187692766544378412105352876328249037986295205621243407878586437464258985031381076366790952780339751786768732534320775281385587005066808845906356001464089984517992340248976732797489281 (-773511501093607327288506207/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1476062827710793480144583216503233555274234105497721513541838604741549913668202233314101310467925082565303934010713215412411269732802574591077613762668317056451134008236225747273200932063464483495365206543893543609881424480980858515658892293230872 (-778204435366478059585550967/197628875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1272096444945451902104021927247991701319001404557685206736909505763768435534318495440495325631632953656048966070372881469320379503805718327900802158856271537099210527381972280054899987742177046553984380691357916339820998011759174348622916995445012 (-49094340019315605882345717/12750250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3397039436653892797893099926666601556030979548420706342625972622509733081778640349964733571808334351006347422936242876633644706729086366555370358378119726432030207278565113901663083548516165161134909721579236030167603950393162186688865696653701403 (-3092969806460589373773319131/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019869072166985453502464448434027754161254917652393203420635349087462521682497938022171790749874986594893442121696424336491593359159364145525907551827869275635013485236106333103172033669880542146819516627969220500417434189684155272748722871734401 (-23977099387820128005138159/6175902343750000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399518531488630173293143162451904539235126560089186753490307287944728306478378219086603504751960106751858640310139599288881857466880189373338517157553454927572477434670328679439958770333534371406613850168405703859196435446618340730925596157915265 (-154761347942762295205666359/39525775000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2218864241797164344541330304943114152429455680686850771758433135482370790516835506137958133696380738111713715619659971517044955799199579200597313305867945470522975381995845443125703482402126138859726284480518353933542897547081001668568497669468443 (-1540769898133553139257615829/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910125770612599314824535884567768939767425095857961231764749318992471699664726878916958518829953243111199713503632198192553835528969502235454898081941657482606095370350558020229050885277562718065256284011272363155647391445308410260103078563008641 (-3056630596324001815644128583/790515500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2374735773227095187093383799929586163362656997216295352414244729690219533523622726442193529911227166512540887268318989051903558137494744450639286125277315855872752861672365024613424544529998884087088262414112055756691290062709077765994104693072145 (-1543446066894006255010652907/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588199243179435640180688354998506230939278047478901856978556531977563259579132092923631976194565061543610736830323328017182221514355739355668592965991059489155312606704295690924495936699219153287493740830179781208643730578505521951385937331433746 (-385923968845040558661871209/98814437500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1828572880560576476746372191591114688781404823945853875640327437725543140467239619558172438744630276358864756011441116343097994045607104637997117882327387918095025715746958283001719386397164118987291170104436609142001598954761605677624973735948561 (-622156740925153441168230231/158103100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2462354654987048538612148027103335518016833669345083717341448917081430317800473728784901186435573377216539724799847449195564094201876022194142272555180056775359595151690427605689740565530652315194945913022944210690325613064593653712709055192641810 (-154336318499406443353256793/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1236522535852174763418273580050727692527543530927530293262936598368101990430055465537786053164873710109827488962224095207634897452845561338773512563169693157701198089465661833615958624519634088371834722787292745728810687568271392600402619909333266 (-3080334901976001507192245253/790515500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2294264195484316195232343996094818102469369320193060659650353172621357198804528202739867700643136576469139298130442819245004835356816452034274847716825977147891794673288447849487469381680230043077339647170660681097506254719455831872745468281725211 (-38850606836934870053646099/9881443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751486987146091978641521534831342879029802009920996888837925807465662303461839480550057814146847328201116714744652849632503953682183590369014704100369744568037454940631089460695153348079793028312454105317562383888986041860437191761425797730074907 (-3102252010030463024716292661/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 930757894916948443147239805646095918657089551733744453976074976845483396412445245308146974296266453773809001630884457621298147838457543106306115181057312557675230932165663028454774895939767897832893724990901685274711044011441668576060604198891649 (-3096750352295569762375324221/790515500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1043029051161612153000793953709487813643366296302185993530307465415067344615006302464585242688450904162894375092762657283138037319016928041014040257610743719615148606860648572804787299325815780258138902888811313437159931470751640800672538124235025 (-77741135340741198476495643/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 896904489828943085999188963964300992587776217888481995371904057288234272176565522829322799445844938030259567707651176378605995928500597128890173454819890340585684605089667126576411762097490882548414657974826689413888199382143437166955939957793042 (-386063338341705783251047527/98814437500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 856168886391332699395989119662688559153623891898857989004492563305269629740237802202762802197091861900015560942926626636623388825602698455251420482860592331838284237390405322687763924053778267960838231446048131647428393686309175705176638338044177 (-3115657100524163251584205683/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 855064314172367650756202810813113289827789413464361746989762160505548367241709934008444785389458782955579211508941150644853123747404246249526322972667122330505601850182267130665287845035389852808293460806620192010353673900804827865734233413001490 (-62107808945540013326427/15810310000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2934183408351490323870391803329864947053332987880171170714608452460420237754928027378854064437420576507579147952499458815559584620211622504607145738662774666204067026737851946369249364328261313054472099161198806677488417389937508090884571688579338 (-3096767400343866740752472241/790515500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2729528214485845543602653852757324861378125274523145278530723254186806300839296161275041023982766838615043149184104735907594762916719494651227524401265081370038766590986408549033711330398618259090299505910182538187539507927185374867274693318258971 (-772204956791598383164211421/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390342287054182379878938551011131077115164273871693280630397249982199215593813415706325809875155160124638226043776569602003798451315302693162746775957684808068240615034921421970497183077435599495573412102742166443716359748878249871035390149922945 (-1532953834416916897013665197/395257750000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2626120568519950159211785078279539134889525634272563699403377615728317653009453513368636776744829407952265669113871410156942091195616609198462305297661365156094475653567481994338441053911739235188636614366031552271827779262968932046639435838640395 (-61312307467424301884577/15810310000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2228696229078445981520574726305917848339166511775736314532589143904409981025071517765742913380315735331593820204255900483768394889056018048478698347712162967215335871541821586414721114305818281499336581774546246813243556698685754153371049215664401 (-61676860774155023020350537/15810310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2256705900923973678048828243175527118080389601261202675065310903734054808837780177834319544522465617357376523359768335627802485001354530416868599794634687504586644340801172966575878021852833644788518919012893429485290886371570835132859585783898386 (-386147643475980267881556621/98814437500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2166351674618382082383637692321441988684689266734198155159291822447587993512596176405334633821098475565618893552924790904017488376598440227457539568571851960430673914766747734181509688799321665523349794637861661086191760682424349992810585227530523 (-3102602513754955131946450659/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454601719070844237833458061615156131340191253721818318860610172105163495376758940231833075050236591901853797211667622976308976499914499516233828051374437911609389037400988661633538638615014959542090178921327893864919392886897280215464231128670338 (-3036008856942276649522227513/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1601313274049056909654902713256809254357574439426793053683571209867718492426164752216308177846695636104677263082193560283158266903024373235644226613731748472632404678816703983415889983611666653991240565764942154502474786562232646266638948505931904 (-769292834049550358640324933/197628875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2733718332242831657641215247864542470727019027746389225429277441420907349509745130992642254688830058431758399874088440113734611985571167925282698246680585688357291054748453655496828715379211311662188560421107108943729803081165486774338153577120027 (-61663994529165562376559/15810310000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743574059627980339152636931899655535183718452378239175268832056895925843807963484515480832776352548648016546767521736484435351489312754954456648573089291720632116105766156602610433643777393665808865090637323500638371137402615835692182370433757467 (-1543046991328349817127274541/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1455053320767083204369670481414981324358860071685487350815886269458577441248946563554543725145263326742379088035749982517055375875254061863965555710243393821597060845024047020701417574836929745489951673840468960415648668822816652820493032281997585 (-776790598629860868907476417/197628875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1874277925942016112151765417012209427756316499738210598405451745657887461237490408728650394230189207688779113991834967524380374111885906115816871241309491329364127209284142089310021360610807065983585085455478533419513104940923651236013224171311386 (-3108185397038724118030371483/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 918560663937985839908209826009793943843855711304059327480866783925460507066823869523323590126696184678852240702969170060271483373548792090245929817165551963800899748971830798980376551523959186889972149175765058170538004686230331175793863363895578 (-3085527795699726121263298359/790515500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2736427838232542125402457416935118639902712997925743101790010319364350023577134110625794522650156646784997386902041549297694956798232596995062413935233859046038138592394444342304457290714539212188469703571269341283417396935188228834561364555055233 (-3115661854635997543755459519/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390263182523585903670688551305948674106269863358276537691485663774219687587723247564414314686532438387324476313754755390990726724210049633318982387725163717602785015795338569790022566390286498503016552683725149833591269422238826303446467471929610 (-3076491095967849849161035221/790515500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2258177344171404014692677110333152674269845265994242416027362047504178468654252700624997720620449287676161248273156169178819527515683472442002515965615136482303906002425797010334780895466240510679647164514906508073880288694011915105513349664690305 (-31007011584796129352337/7905155000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237510157349250811648359107322232051084587141258619217651381622590886323499710767836860882378281929024702893650765957673376860630893475501713044142155156064523917833621728414788093796553979116831262608629896620071104009484896810414803872842428545 (-3099063890475648733208531379/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1928601327884089581105078640852097173566567298072720697665396911621021435788769658999919333315456512352857803262633101605455564465082578502287068443491188116198858026592097316226142933225687960661592554576051998243636976825723114986143477937139979 (-1530460168699267720500092661/395257750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214138286567860612230304871410516848153860668991499166075692210736889966227620683036546600960556486334052501256039581194707769146680896445413572306010413329112302106327348564532321094928865857977287008729173445486883582222910344648761813760008321 (-3086834014558703358039290481/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2108278139684166737437367884762233204897577363375645043837336333105376425712903866723324222214283921406459093492938913299311735889752585566531773539277203917985005932359333530905039929332469152494515121345332141168587685709492327251923482050552075 (-3115865473056232130758915641/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303996772977907404075516830548162361137717984609554797937386454814508059966624391431693806068881971727375944533398188377634739552298795244180583291069749589191950125485892455252225303443083221776441334629010052784658215193424600256936486657257739 (-2988861413651996402160917661/790515500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2052259994151954479992753972151461410354038834513613710514297525430813445330568690897165244743185275286190210020140731415601404328874593022418022136356063793734989199724327382292348867475116861565841076681803513850028477449920062165647750530719873 (-3092826318640456117897910973/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1365273976283945514075791041766814524400002821460358512747855401262738773477663134449880192931256324695260500199177284195345836261831345051623830983422494451400977597360253617101510963637566871019451384400938816645931276590442010237416838570492177 (-1547579013177099008452985061/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1155956433795423595262312981869287601611847373539995703530871967978467994362637216152427867516435351673540382094667243285011125517238665884415665975958581366436774412018050236606715295444095921618087471330506933448699334643727546383344286142755090 (-3083510730101913759416132169/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1303996772977907404075516830548162361137717984609554797937386454814508059966624391431693806068881971727375944533398188377634739552298795244182216883974814629887892712408332528096832002035918463780711623784865462651558228281173016581231544330023179 (-11955445728321339285021/3162062000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2282658412176163581587346569022488387863264818814970680647918311771636713048754278519685429577307629083792463254991641270696271322487975982500395901771380492490969864238168210703901916563911439209917578576393188701430426767756465936135121118077057 (-774785990079405679003032153/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911961975087054132311289290448451841855607887152554088629307602388479028146368950206171365380857137149427974726982652179510605325233661338062991617761427526291036626211664129342556585438175680933734654220392222330291678591870740047209018500345985 (-3071279765713114901225602467/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1983815092081472892378606814498155762457254529437791559378011759280967684621237038231918054070761543398010375348001857339225009790422702233540096982389510224274190929087179163570746155089571338216751523130931086412232309785161235237571739589038209 (-757130944345273915304194653/197628875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1879637108120060316027891249261795724926992966176636811767176556214952139726476824520200233241740559803018124177226532632717797205663133298737084356405084607381434566735857117160132593000396718406219473664470335648656352293404154553078378404360465 (-3090668717430325408896944673/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786706058893200493575615173680945782664640680655287118377928090952665427070457459170513551145921696726813583021466450377910090816713727047986893920341548076516066063235291352258400661294644386278870209457133316516807151270590531205014217367888146 (-385018960756361945484833109/98814437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 513107436039872171406466145962265421461252479741491903898806444230740535735649421985958127042720010140208348103929035482360979740821186305037335545119393689053869510445003367445339825247803516521917577510094034858938579199967145611980289919766795 (-30913953838400668193589/7905155000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 333866701964933147766331013690202107467733059434475849827737811339747998631427105920268442352595608104969581111962277040930077726804607758113990179397962121618238111046433661823196425755225422350136663577204144088380189541763804045434202345894155 (-380223769414415457248519391/98814437500000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (51001/16000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤738) (j : Fin n) :
    Fin 738 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem supportThrough738 : ∀ j : Fin 34,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP102201D32000N64 (102201/70201:ℚ) := by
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
  by_cases h738 : j.val<738
  · let offset : Fin 34 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough738 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3415164662698343024628354383496232170406060455490308220278467261941945914807969151197898264783619982864041003860165698767965605333682481359251530325310545658295892221688935313140696150364627247356410295828786224028314746422166332842883985758155008 (-1554736351736584450183728483/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409525371820254720703334426286572997211326208946355345128630024089591256633318388713916418667475002867430232635510766310238581955762475382407947658413423011655773916395056978592258575788240934149700299360202911435358553410383030969735927361630464 (-1552169036928218246186035107/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3416175153401170017357277675581453705885939448894179587930926776916969768248206835785769937508915399863231602138619892661440309327660752889836440567215905323801128743167873189895140831343792078761909955830818214247267786892750419712880858331017472 (-3110392688981159981265896517/790515500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3415149399196555262456085047574313455719264415029924101299067890107665335059984784951152789743875033777015977215964209658183658648432361705236272478302616958884819405166788581305162939445673149461066756242107206288919858639756207524134556753830016 (-3109458756597884176100403483/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409547641946583221660652617349280083497378676165893507131654944444820813730614539291930984002651328662842869601321302800798926362674984149673263887255136671532020110816287894225040787686969555986395703452538452275994874949175273634936307900412161 (-3104358428124832607970549123/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3416152726993253187343442164795029277701206937782284072357076572997339041477957720513583364657127177142412127634896550112668743567796642244833423212294249931337622137322530452183838299531495277490337807086172917683017394482311098644635051823145088 (-12441489064826492612817/3162062000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3395846929994593961782783659525928889105914046471308939722006750796403291221025086902124610219688518481099960495776510056263142748636287141055931949845710012763767337722377844460396831347745465863711539492456905944731405861191230603082671470604546 (-154594201640519193758761359/39525775000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3419169873289474227339748719656116222048664347454439840987492841165325120328680219244165947191449858895546913863322930508828718377124338809480921719002591009677992496968779870148847663463661448738318614363970506963380749839071456609600689859653890 (-2490495467713503218517/632412400000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3414816467319676036506027263467152850240251415500848276186965093399667994228417488135203776276144086693442914324207547193241448811361351601160767015318625884756199971315112020846527298702251407434116976111565659235002545423332261015788155513426050 (-3109155616560068445216023697/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3408462083987524132929337203046100532092823163176045634434756955643190864273614764749181362822152412008364034894501615599200261175314917585657653933323936458001056202820715993295133878793340761962287003122596473232883337293294488193053969412923522 (-77584248836824766356131141/19762887500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409962230953333892812867627853914587385257755797623078621391878611268100725460285322252344110774207769820641622729166995217941334495771712995602384476304482284495475303415112240161467410384409967606592645795443957834994339339588917667207981121666 (-155236793481501541760468859/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3405283733233001695976268319360368465894976553470992109850125006494345553695266746984477116362563414642353720001492888309661810518576419331183784926377453252691899210584264496717721312047059380916741064473350471764583508063081601480057265304006786 (-31004761599661377508557/7905155000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3385134009447162296786854027076650942609359625402528987783136466674984671837069038510252671733179128195717323412664497302851570211085920101115734051478876737214712414830509119798844814015585250050750174603868885839100621517495109700589760367800450 (-154106502906414977375663859/39525775000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3403889961934942015398604154390567589467480588769742473613114938149988746544883934881885478246004265379374588796497796743011329551116683206294533963678557067034574611308553080399130782703861823747642335627845282619934944909043246763369849517617282 (-154960358668390005669173859/39525775000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3415107333402379081507591854269131113726654754072383673558333841330371265262514061304528309073201706419800514852405152979433114978658383452026643142636712889641026223825808696310326872390425475291845373958343378680887586324186861069550647495028996 (-155471019924698996681651577/39525775000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3411551797034565455576861192200103574610563749578487677855522672008739198392979286959459468441695886275653741221962168265158486004891395039055586253178787530283550442268356472408487717927100879807430494671728658314228256926135177139554851207442692 (-155309157094435427892886359/39525775000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3376190222525885810785338728544717188137743959675226017143092930089869978484932549601506709663977857505800488361551938080352492907890945702909774093576661040016902819377580860878185795734119388968454098700331731838330769519807754503557153112326273 (-153699341622154334355891141/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263563447527112747485839193756394255619862877702664425905563980805269039998615950324379541193977695183116687073417269949679717648248783255545117914300538854879582677437531992531194006074803108119686691720804936197385676947422225447276459043303553 (-31137349516742959786964829/7905155000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 738 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339242389896259513873194862144317207816943874241436324775101535014639219825381109421689791358416949553726275933581903107516493867406087180732662437701300923279379298572688186920247541380823186621840129918669187979020418512511259184041632234283138 (-76008653450958364217544891/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328857348121019421912706129025504576717131974311464067898294802186847942465028225307848558769084976790351970041363231567615968392514736341796146717975871157851108320736844579660985318191308618801414725375878289407638455821167856450806514968178817 (-151544534978860190261348859/39525775000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351155266525363862088814633173539448002821819143660043063761947600402963007280282977566686744346066542767156690471917835274402742168701696150903360142431986259561177426594702686222374979306161780637847040352967363484208802115412668795114736181377 (-152559636387562189017856359/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591565875851512042055459056826986054157355008409022434948593714210273120709903660845078124848468344844961572485715952006297189496354523607831886336714990310331123638507198621611256147326110315288442101004354612139978705468540612286819122717069441 (-154801103691786293855508993/39525775000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3392557905828645111749296205802845271426125313462931357222847866083354525278621732886444633889791793275327121737710360708778499128625464502922843258793268102389603758400522805467154570021852353526972472094604135490783860666580775896114501721452804 (-77222234894582004227258859/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3222488192104327927351400058120761893768937193744606824356465123200154055714122887593211440549589420540446794112294158662472751517799881002293377335501392752379371612147523620275289725467690105318722634425706905757038524922874813906014718232203393 (-152294733981214073859931359/39525775000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3341942935741576048145057884843927303564490996382996176361933725170362818021570708876969346843214989147169305016641315996872829612116723395237760334431451509868458749035236983094054059004417147064724327442157154719437681869697650555246561330917636 (-152140248538781674277708859/39525775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3397918520587915486567600156732047053327445016775808807407467072827896761128162131413155603465707549478024343879052839236988301701610436670421782056418664716922336136369578571142959213457106529037600655669691516951884652226433229608573471713280260 (-19336064416498006437409233/4940721875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2921207087608066512598111992063565182007508770390273320333985611867458483927805406040865755789403592730243248184074934583332039771561614280086089699973290374837549730733134985657136469165998097634683379724648366131495969266743030805086274082095364 (-3115498951046569669467620079/790515500000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3328143714295113536589431227870555743634749931517348360121063653215906787834200328822596243603700035018134132426204921474728274170188234111684601696204460602040100923919907587669622557832227453461965044795897360200447488809096550058093842084434049 (-151512047368730032175663859/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2469671967325330431784312203642387509151294413428211375764571780686912213421144929685341322134214110792500440384295831767527188471460561116646134829124430355181966436186358304035942512672932518981960400384785011856139209055414013219918101586751617 (-19341941939401158034458759/4940721875000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 738 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 738 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3377997983751275331525153930858007545954487446831208516303184247328641046571020377553008657057141062925781935777951263597053646048097643335217673765304261371939026160585888926342434671030104465246859592507003709370441888886035675355482221003337988 (-384454095410261618610209427/98814437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298284007054569282888489648084226480722563819856396653267791178699426559962602893972629311712129703215235230135272842769003516777736212434565279002034953963864017151500801972001486140177068916868074999561750287657906667814229111512907055394082945 (-1501526993474892723403189419/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321646098887311030366721779037885415371579459719138484659368577975807008807927745170802575767674162671429144005591979565648284302701385172184229768785743764695364560022633143486186389122457231672724616363592102353262489422014016356792633535193217 (-75608124894877856901155109/19762887500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314706623335605571502904999697314500324899951237415618098241792019347122895357896919917921637378936722537496620973111072919255179406493626327834529253427955089512088463301985150102287238894304022763976781866847779238446230949537635954577405309188 (-10044760557325512802192203/2550050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3109030103243680444380652132203525539796568056669260292783759369327039367008863730126711975001805347346132135555836106510891806467142357135973783727067728708061008647921116849486346174675602651294388711171412702178603302285508677295498512269779073 (-24154916747755720071132759/6175902343750000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 738 29 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3417404464374506047972744194525032234249561965802511428556595616293886163077031981425510159971531354179187319748323632518149416328933933462522535110849029154120726726232460509404406763190662240887311154371927885910917658329311043998846374516551941 (-155575594685231776789676577/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328528818175543350704810930222254400906101929734338536607791584602984959680271290422167989395760075957231906724860331189655295795762087529935342887949160498116772764959473278632550116803365256998149088700834991068945722318696781044905295458529541 (-151529576570950887727406577/39525775000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3414042534847628596891114923735978289490840358635573640514010067298402414984458313895961781563746081940474020841606504195722098302544995248847127764134913729263286281923945733352163922254124853803326212809162271242391148496640150266206831306797327 (-30355966138788252201/7719877929687500000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3347663909796467125101181636132431839870547956844176866715015718124312182454930532259107308789200618618410348983433334512980790994790145024986109433032338211816855922609249117420688579292819222835156347427475194094989879958554576424717074544296065 (-3078618158284619798201247021/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1365184661356248938292631423767546915104093803283577861659548988702668477114515582429142139100840280561454697268454130092809687504407727035082849899583474446194221867482832593243466965764127861909181305228554610178137052662445933901726440580153616 (-3096648818367687041981043693/790515500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2808711354721058569549833949562630501876609442392891268394568845605487509774016612221147122134069741206455460624332327257711641578494735522320607393124601894920773822776458476985738336201186875866144784266200064702087325786323144231438151091679493 (-154542711555092871605438859/39525775000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3411112619724594334284087191127973726686540468444584236138847556189152452828580500555064236314545310522810288935844661055507847770538349705935129945516425438818147644717502074187307440847856297893367927787383199000229282726681075348637447815262476 (-194111455956660284243137857/49407218750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364555735499354055161285197370511966468435074396143354210840200755495669789485596122770767079200433854162407581914898024074119133597058426188146938032330150896133543965355413286120668245274646235232606031062007856135659689837310380107527099424897 (-388951680533525975939242569/98814437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1928809338678078192539037771369527970031319362834699232937986229090907649688187679246313122444238931993699323827682386534888385617732297979672194526281133066251593066469697976610085136776937097463517204826698594126570647209688758152838888478785809 (-154973011989792331799501121/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1345318562606189796028209278510992021186501432350965170765987005487257030535629276428270369130590822795254446115916179092140016656028644404880434277975946407095245625636035962731692026529450309450855937503345882274509278454217379433710155419177234 (-154712953749903647816280201/39525775000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3373270517799951549091535255838440868979485840084055409529084450050066243186758533496416099278065055177886008664348507163549644169052953869293690461272093230055997361411731463280484743051423720752276401897211882794744589815423617536896337990988044 (-767832114525545327016766191/197628875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2597498272848401901937922546248155869565931489690647445160577356131832897664784109291485374068316292548577577549395628184051403775052979753209957150510945125943834272704780201523409024198674839749611659064270683048919571264201870746660470593663105 (-3036337019638867037647905159/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695620657827504212735441270226429184390176503351873428862650314068025643075859569747667841352406928337072670223559876859040527628699378676546351932664178241176240354427902053714781085091615812376308228836258604999736381229716748514024154100347009 (-1550520630765686473729071933/395257750000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2845344800888946846872434560636742512205636327251804526656782136197045133797474543790303021914433666925664837032233723727138328360404938498863553354209121369990041750025182393543610296250716069180486595668870577925649553184440755229910174452609285 (-77219811159138736963099023/19762887500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3385025992822736109489149664834695588990643850198007347964607504515504950462542835922882800985886133368621173685341577196833913446377280347545301454210591249796632840057793623072099591115412282550424974745462721949659285794690130722040348830249221 (-154101585578003755534222569/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2879665435832018834004668908794862247279968447267264631472593405057766526628263178962545615693178981356481853115625688476411495569032558484326930528323529288636170433719896794936840007499618612213055709541124496951885632438341878788412277773787397 (-155752712284471504569778929/39525775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3326092700777580990614716884480960984025331426998801522260090133140140573833801844283570946177955892888941099812125950937689737519595009158464153067872524665378076860192690411088716559818023093868388186058435705797274712024231309415398729681268997 (-386988725686929783008383839/98814437500000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3383695776037239885501907842611901711512845267407335092299234614589459562306608873559966887361439845694219794831158446508521117589112168139542448688220605008995131688549599534247492791314490493610269418581944122841279189163822070137942318128840972 (-1540410286551801571488735051/395257750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3070456968142971191485968087773616761236107561444880815605633337958220363167737249035655432676726087454880993138015492993255082494192137021111077601919119820583647690748674493250180729841008865161834113009555950878027199208068962935433116486951178 (-1544900758974299779517712987/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312567660680189522511297903335694388419647064371112385758300456456449646356764971178065866071688756426971572936171364883206526531291399323426000981100234816166695173560164618883422417457163050197770066488744825006231487216147262486864193040175371 (-3097580319659927330438649807/790515500000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3322193084446258195237326923080487877539838318761088981835017411225066368913437490849015903449241509318683724452653440577147022411106133033031848158102060522717953601644374473756231191795264638258201842892064468351099460439350819723430794477310220 (-378102871822370169053544099/98814437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411212014814734449633930463108942177183910503220743240423849420805275094648714912952164420702186595149856547733277454211931794630527158315028085814812830865019556240785837744025741680517253583158643213320096969900386832826776627754454087713366284 (-97058556010535122763565357/24703609375000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3385057900313675120189111364582289016917892565856591845632326638575169466391864734691951014622443185426168365613286418617586378343428262245748078906710577830214993402672636542105869587353218952829628514177383568177023112019526632070382710088904835 (-154103034842771681062051359/39525775000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3380476245084207653918511388095014848960286929024176491435248754593540504221487940025404472479517226953105564059369354209110098583257419782976755384397860972272625292996465000791647662941279330107476239995625002471582365880406616462786254753808515 (-153894458603514839355886359/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3418981996773441122214793651795406253478309372526756602148550496032851982497794648597728219576854133775282563347110953120805151042583633702741871766100246801886554443895167725521692504842721907199146458394257424276988865049281719971595040125231380 (-3112948247019983999205507339/790515500000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 738 29 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2808623185858342454199702577416421391792222512812211097768411855919274143453245012911920030650247386101553746360925945244660449739044968380104789126905650018730908641849575609675906865037432197918257132158247080069348573667682111137792235601064213 (-777549847972033840058149947/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2021615414728184120227558828609882493956133614120134395324214632273938076984599727538784638617345053721446643845653746769008059619490084002868412139363358843068842666324045734670259801595041237450564696744433214517434988704868367782026811605184790 (-155347378402220849214658173/39525775000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2383704174498524852271073688227455778522945811956062572999237360329628924597588896368868366011596383119074762179590944774029322868859132745550967386964161164866002970329977015963730077785689484530719999619950956146191663506500425917615088740925717 (-776731011002618737084275537/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437772536237921989874675033584691298426180224173517638309111027722223778668765506312008376689330784461514843828466990253851492666569502927334111052634840286028640516711865412463642990288306534134462656898001637016833881664921373643175472575213846 (-3112429002259651902940635801/790515500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2848434982780753545700607484468189109202231526874814735287956788113933772220257981840153739613986705884088752696430063806798317969685425416896921167111822502920975045505471441554923011097244787567366122044386751652536716987295580112751621834490135 (-772839955956102099232535469/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1903376125096780085533445207665468861670388405194622101621234250428234872318857448452107214738982262498734626154045088963052275433426914740441370088840771053411310474595083705671308856466326614744029515238731166814850203828961524667881389447377175 (-3103943980301166659479132353/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340250026786015317144392904535574587417783224849249134873081931689839202801209787056305849632848015570767119331108401020762543459740206162665314216177623380849854574396473084831241357983278087736978782292501977417421163785644396210683176966353175 (-48658878676446777257916687/12351804687500000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1627958659722845022212507218637326442443747861431594084775327865057586898386273964168281961170253211002480307474551804692120755440289833235161466651826652753138179076869436129034446193378869078852221638009654463917688723636569855096926284697760024 (-3103872465861812776496166783/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908347505862912014916624090774961059741866645605036117785193235924712113653782016315171665573739877207778587227211155835294734195146155812493292122646123471360202815224007948934585601893850612533198862983646262660304686297163550082447147435958552 (-308750485905747528284724951/79051550000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2855422410733127230429836718040092233676611163461042973401578311940701677765344979731434603388149817557131416695125240165610805934783432690540567747554021787350825351705947787764242729392942980701782734077487379760094338481367819146092360569123077 (-48676083972215428015807917/12351804687500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274473190037421071521514936807574262334526428957511772968869492561562002774256285661812198720760360455921426002078714508013773356080400493717664133866915570394139165890768041627704735327738422442893535823190426654794816191610553945441152824701189 (-389279305105968998893893459/98814437500000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 3083377444265519373487047483897171531178500985290803167003021317325574607395546906034498921961516757545399674406190931983545825575210453562523369927360251584239473361901017992634310315362753040148100094582140422479750311865629513173032305018724613 (-9724518267497014026865143/2470360937500000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2689602436191721695695314280068107840178107780966122341596767077176123824726968908046304806651803464135995640112555747694947351288581805419478408056281754502186905282179919526499758680818832170927112883734828947462406570415767205710423222077726991 (-3111828370711348799645653761/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2188214426940187085281543521528748910308762518373199583211662449413335143756050743641433387831720016013669801868010346760852139544654750827997560109866163631558533441922804916042447308687280999196250895979890521438910497187271024752115363495330063 (-3109277038897828889369832339/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2020901103682061751141277438849288812229676905149143133755507630986974235734243410777626034467472978904755199894733030906674543069482749807123246020050245446137142256148327017397594263336573473385969533903649192481399646000781218928828610950222095 (-622623195671726404729332471/158103100000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 738 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1841042223831650166109476992568986502196659070376917660573784676179567001790910241088691161870420782134020720729544952990163377009867449394892767983281433802802004386730573849793055053490429687715095636074687717734518412554182922446452825879126288 (-3103167053864744957304716691/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758756347083706123403058704680307511533683692045716614449836642059958847759982954425930665611365221533863403917044694216457777320802472977330976629876376595634414927627653240191098946442700846499661304697226048412269854410813637329623702618341648 (-3114046943681646855309789153/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2184489194814443214412374797108483549340149073650330215993699011143040039668223784017354591419613820887987776313507370906850795188630172171526500349050307661642927602095794501579466575419319012553690895409246921533072613069693256111214473484992784 (-3093034061972802044238357741/790515500000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 738 29 4 :=
  .leaf (decodeClippedLeaf 16 2422036141061601842354663446271051284567440069548584890836551541523599359394480774827530526997047026716275416265326391735099454601945379477481802396065920596964773387585212829599032610432600084908966980016127319211643383290793501412551188316377219 (-48268863222716907081907917/12351804687500000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 738 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2235861505478271913532432707190732853635792457658350045851287723505264824919170302154891913434473698440231848578010432809336314824274816729907241466245402227611819028467701586983424925869541596325209673088365841611557871175411335594115573307158659 (-621441798129172331950831497/158103100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776283457442913167682920531826916279827066737672910591950051284221666114861037828607394210012464031475856233934492980359058608776070302488814971086616282841631430470573081658174627527076508573992632846806462442204063014451471663826312560351035667 (-778927904104842614065086303/197628875000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2588318787245081985873027377256720901209426556116789669680016468187692766544378412105352876328249037986295205621243407878586437464258985031381076366790952780339751786768732534320775281385587005066808845906356001464089984517992340248976732797489281 (-773511501093607327288506207/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1476062827710793480144583216503233555274234105497721513541838604741549913668202233314101310467925082565303934010713215412411269732802574591077613762668317056451134008236225747273200932063464483495365206543893543609881424480980858515658892293230872 (-778204435366478059585550967/197628875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1272096444945451902104021927247991701319001404557685206736909505763768435534318495440495325631632953656048966070372881469320379503805718327900802158856271537099210527381972280054899987742177046553984380691357916339820998011759174348622916995445012 (-49094340019315605882345717/12750250000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3397039436653892797893099926666601556030979548420706342625972622509733081778640349964733571808334351006347422936242876633644706729086366555370358378119726432030207278565113901663083548516165161134909721579236030167603950393162186688865696653701403 (-3092969806460589373773319131/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019869072166985453502464448434027754161254917652393203420635349087462521682497938022171790749874986594893442121696424336491593359159364145525907551827869275635013485236106333103172033669880542146819516627969220500417434189684155272748722871734401 (-23977099387820128005138159/6175902343750000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3399518531488630173293143162451904539235126560089186753490307287944728306478378219086603504751960106751858640310139599288881857466880189373338517157553454927572477434670328679439958770333534371406613850168405703859196435446618340730925596157915265 (-154761347942762295205666359/39525775000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2218864241797164344541330304943114152429455680686850771758433135482370790516835506137958133696380738111713715619659971517044955799199579200597313305867945470522975381995845443125703482402126138859726284480518353933542897547081001668568497669468443 (-1540769898133553139257615829/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910125770612599314824535884567768939767425095857961231764749318992471699664726878916958518829953243111199713503632198192553835528969502235454898081941657482606095370350558020229050885277562718065256284011272363155647391445308410260103078563008641 (-3056630596324001815644128583/790515500000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2374735773227095187093383799929586163362656997216295352414244729690219533523622726442193529911227166512540887268318989051903558137494744450639286125277315855872752861672365024613424544529998884087088262414112055756691290062709077765994104693072145 (-1543446066894006255010652907/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588199243179435640180688354998506230939278047478901856978556531977563259579132092923631976194565061543610736830323328017182221514355739355668592965991059489155312606704295690924495936699219153287493740830179781208643730578505521951385937331433746 (-385923968845040558661871209/98814437500000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1828572880560576476746372191591114688781404823945853875640327437725543140467239619558172438744630276358864756011441116343097994045607104637997117882327387918095025715746958283001719386397164118987291170104436609142001598954761605677624973735948561 (-622156740925153441168230231/158103100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2462354654987048538612148027103335518016833669345083717341448917081430317800473728784901186435573377216539724799847449195564094201876022194142272555180056775359595151690427605689740565530652315194945913022944210690325613064593653712709055192641810 (-154336318499406443353256793/39525775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1236522535852174763418273580050727692527543530927530293262936598368101990430055465537786053164873710109827488962224095207634897452845561338773512563169693157701198089465661833615958624519634088371834722787292745728810687568271392600402619909333266 (-3080334901976001507192245253/790515500000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree65 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 738 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2294264195484316195232343996094818102469369320193060659650353172621357198804528202739867700643136576469139298130442819245004835356816452034274847716825977147891794673288447849487469381680230043077339647170660681097506254719455831872745468281725211 (-38850606836934870053646099/9881443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751486987146091978641521534831342879029802009920996888837925807465662303461839480550057814146847328201116714744652849632503953682183590369014704100369744568037454940631089460695153348079793028312454105317562383888986041860437191761425797730074907 (-3102252010030463024716292661/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 930757894916948443147239805646095918657089551733744453976074976845483396412445245308146974296266453773809001630884457621298147838457543106306115181057312557675230932165663028454774895939767897832893724990901685274711044011441668576060604198891649 (-3096750352295569762375324221/790515500000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1043029051161612153000793953709487813643366296302185993530307465415067344615006302464585242688450904162894375092762657283138037319016928041014040257610743719615148606860648572804787299325815780258138902888811313437159931470751640800672538124235025 (-77741135340741198476495643/19762887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 896904489828943085999188963964300992587776217888481995371904057288234272176565522829322799445844938030259567707651176378605995928500597128890173454819890340585684605089667126576411762097490882548414657974826689413888199382143437166955939957793042 (-386063338341705783251047527/98814437500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 856168886391332699395989119662688559153623891898857989004492563305269629740237802202762802197091861900015560942926626636623388825602698455251420482860592331838284237390405322687763924053778267960838231446048131647428393686309175705176638338044177 (-3115657100524163251584205683/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 855064314172367650756202810813113289827789413464361746989762160505548367241709934008444785389458782955579211508941150644853123747404246249526322972667122330505601850182267130665287845035389852808293460806620192010353673900804827865734233413001490 (-62107808945540013326427/15810310000000000000000:ℚ) true)))

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2934183408351490323870391803329864947053332987880171170714608452460420237754928027378854064437420576507579147952499458815559584620211622504607145738662774666204067026737851946369249364328261313054472099161198806677488417389937508090884571688579338 (-3096767400343866740752472241/790515500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2729528214485845543602653852757324861378125274523145278530723254186806300839296161275041023982766838615043149184104735907594762916719494651227524401265081370038766590986408549033711330398618259090299505910182538187539507927185374867274693318258971 (-772204956791598383164211421/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390342287054182379878938551011131077115164273871693280630397249982199215593813415706325809875155160124638226043776569602003798451315302693162746775957684808068240615034921421970497183077435599495573412102742166443716359748878249871035390149922945 (-1532953834416916897013665197/395257750000000000000000000:ℚ) true)))

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2626120568519950159211785078279539134889525634272563699403377615728317653009453513368636776744829407952265669113871410156942091195616609198462305297661365156094475653567481994338441053911739235188636614366031552271827779262968932046639435838640395 (-61312307467424301884577/15810310000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2228696229078445981520574726305917848339166511775736314532589143904409981025071517765742913380315735331593820204255900483768394889056018048478698347712162967215335871541821586414721114305818281499336581774546246813243556698685754153371049215664401 (-61676860774155023020350537/15810310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2256705900923973678048828243175527118080389601261202675065310903734054808837780177834319544522465617357376523359768335627802485001354530416868599794634687504586644340801172966575878021852833644788518919012893429485290886371570835132859585783898386 (-386147643475980267881556621/98814437500000000000000000:ℚ) true)))

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 738 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2166351674618382082383637692321441988684689266734198155159291822447587993512596176405334633821098475565618893552924790904017488376598440227457539568571851960430673914766747734181509688799321665523349794637861661086191760682424349992810585227530523 (-3102602513754955131946450659/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454601719070844237833458061615156131340191253721818318860610172105163495376758940231833075050236591901853797211667622976308976499914499516233828051374437911609389037400988661633538638615014959542090178921327893864919392886897280215464231128670338 (-3036008856942276649522227513/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1601313274049056909654902713256809254357574439426793053683571209867718492426164752216308177846695636104677263082193560283158266903024373235644226613731748472632404678816703983415889983611666653991240565764942154502474786562232646266638948505931904 (-769292834049550358640324933/197628875000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 738 29 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2733718332242831657641215247864542470727019027746389225429277441420907349509745130992642254688830058431758399874088440113734611985571167925282698246680585688357291054748453655496828715379211311662188560421107108943729803081165486774338153577120027 (-61663994529165562376559/15810310000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743574059627980339152636931899655535183718452378239175268832056895925843807963484515480832776352548648016546767521736484435351489312754954456648573089291720632116105766156602610433643777393665808865090637323500638371137402615835692182370433757467 (-1543046991328349817127274541/395257750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1455053320767083204369670481414981324358860071685487350815886269458577441248946563554543725145263326742379088035749982517055375875254061863965555710243393821597060845024047020701417574836929745489951673840468960415648668822816652820493032281997585 (-776790598629860868907476417/197628875000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 738 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1874277925942016112151765417012209427756316499738210598405451745657887461237490408728650394230189207688779113991834967524380374111885906115816871241309491329364127209284142089310021360610807065983585085455478533419513104940923651236013224171311386 (-3108185397038724118030371483/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 918560663937985839908209826009793943843855711304059327480866783925460507066823869523323590126696184678852240702969170060271483373548792090245929817165551963800899748971830798980376551523959186889972149175765058170538004686230331175793863363895578 (-3085527795699726121263298359/790515500000000000000000000:ℚ) true))

private theorem packedTree79OK : packedTree79.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree77 packedTree80

private theorem packedTree81OK : packedTree81.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree76 packedTree81

private theorem packedTree82OK : packedTree82.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree73 packedTree82

private theorem packedTree83OK : packedTree83.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2736427838232542125402457416935118639902712997925743101790010319364350023577134110625794522650156646784997386902041549297694956798232596995062413935233859046038138592394444342304457290714539212188469703571269341283417396935188228834561364555055233 (-3115661854635997543755459519/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390263182523585903670688551305948674106269863358276537691485663774219687587723247564414314686532438387324476313754755390990726724210049633318982387725163717602785015795338569790022566390286498503016552683725149833591269422238826303446467471929610 (-3076491095967849849161035221/790515500000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2258177344171404014692677110333152674269845265994242416027362047504178468654252700624997720620449287676161248273156169178819527515683472442002515965615136482303906002425797010334780895466240510679647164514906508073880288694011915105513349664690305 (-31007011584796129352337/7905155000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237510157349250811648359107322232051084587141258619217651381622590886323499710767836860882378281929024702893650765957673376860630893475501713044142155156064523917833621728414788093796553979116831262608629896620071104009484896810414803872842428545 (-3099063890475648733208531379/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1928601327884089581105078640852097173566567298072720697665396911621021435788769658999919333315456512352857803262633101605455564465082578502287068443491188116198858026592097316226142933225687960661592554576051998243636976825723114986143477937139979 (-1530460168699267720500092661/395257750000000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 738 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2214138286567860612230304871410516848153860668991499166075692210736889966227620683036546600960556486334052501256039581194707769146680896445413572306010413329112302106327348564532321094928865857977287008729173445486883582222910344648761813760008321 (-3086834014558703358039290481/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2108278139684166737437367884762233204897577363375645043837336333105376425712903866723324222214283921406459093492938913299311735889752585566531773539277203917985005932359333530905039929332469152494515121345332141168587685709492327251923482050552075 (-3115865473056232130758915641/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303996772977907404075516830548162361137717984609554797937386454814508059966624391431693806068881971727375944533398188377634739552298795244180583291069749589191950125485892455252225303443083221776441334629010052784658215193424600256936486657257739 (-2988861413651996402160917661/790515500000000000000000000:ℚ) true)))

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree86 packedTree87

private theorem packedTree88OK : packedTree88.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 738 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2052259994151954479992753972151461410354038834513613710514297525430813445330568690897165244743185275286190210020140731415601404328874593022418022136356063793734989199724327382292348867475116861565841076681803513850028477449920062165647750530719873 (-3092826318640456117897910973/790515500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1365273976283945514075791041766814524400002821460358512747855401262738773477663134449880192931256324695260500199177284195345836261831345051623830983422494451400977597360253617101510963637566871019451384400938816645931276590442010237416838570492177 (-1547579013177099008452985061/395257750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1155956433795423595262312981869287601611847373539995703530871967978467994362637216152427867516435351673540382094667243285011125517238665884415665975958581366436774412018050236606715295444095921618087471330506933448699334643727546383344286142755090 (-3083510730101913759416132169/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1303996772977907404075516830548162361137717984609554797937386454814508059966624391431693806068881971727375944533398188377634739552298795244182216883974814629887892712408332528096832002035918463780711623784865462651558228281173016581231544330023179 (-11955445728321339285021/3162062000000000000000:ℚ) true)))

private theorem packedTree89OK : packedTree89.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2282658412176163581587346569022488387863264818814970680647918311771636713048754278519685429577307629083792463254991641270696271322487975982500395901771380492490969864238168210703901916563911439209917578576393188701430426767756465936135121118077057 (-774785990079405679003032153/197628875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911961975087054132311289290448451841855607887152554088629307602388479028146368950206171365380857137149427974726982652179510605325233661338062991617761427526291036626211664129342556585438175680933734654220392222330291678591870740047209018500345985 (-3071279765713114901225602467/790515500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1983815092081472892378606814498155762457254529437791559378011759280967684621237038231918054070761543398010375348001857339225009790422702233540096982389510224274190929087179163570746155089571338216751523130931086412232309785161235237571739589038209 (-757130944345273915304194653/197628875000000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 738 29 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1879637108120060316027891249261795724926992966176636811767176556214952139726476824520200233241740559803018124177226532632717797205663133298737084356405084607381434566735857117160132593000396718406219473664470335648656352293404154553078378404360465 (-3090668717430325408896944673/790515500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786706058893200493575615173680945782664640680655287118377928090952665427070457459170513551145921696726813583021466450377910090816713727047986893920341548076516066063235291352258400661294644386278870209457133316516807151270590531205014217367888146 (-385018960756361945484833109/98814437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 513107436039872171406466145962265421461252479741491903898806444230740535735649421985958127042720010140208348103929035482360979740821186305037335545119393689053869510445003367445339825247803516521917577510094034858938579199967145611980289919766795 (-30913953838400668193589/7905155000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 333866701964933147766331013690202107467733059434475849827737811339747998631427105920268442352595608104969581111962277040930077726804607758113990179397962121618238111046433661823196425755225422350136663577204144088380189541763804045434202345894155 (-380223769414415457248519391/98814437500000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 738 29 4 :=
  .split 1 true packedTree89 packedTree92

private theorem packedTree93OK : packedTree93.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 738 29 4 :=
  .split 1 false packedTree88 packedTree93

private theorem packedTree94OK : packedTree94.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 738 29 4 :=
  .split 2 true packedTree83 packedTree94

private theorem packedTree95OK : packedTree95.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 738 29 4 :=
  .split 0 true packedTree62 packedTree95

private theorem packedTree96OK : packedTree96.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 738 29 4 :=
  .split 2 false packedTree41 packedTree96

private theorem packedTree97OK : packedTree97.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 738 29 4 :=
  .split 0 false packedTree28 packedTree97

private theorem packedTree98OK : packedTree98.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree97OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree98 from rfl]
  exact packedTree98OK

private theorem numeric310Signed330TailsG0S15Grouped4Support16 (p : ℝ) (hL : (51001/16000 : ℝ)≤p) (hU : p≤(102201/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51001/16000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (51001/16000:ℚ) (102201/32000:ℚ) (102201/70201:ℚ) supportGrid310SharedP102201D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP102201D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S15Grouped4Support16 (p K : ℝ) (hL : (51001/16000 : ℝ)≤p) (hU : p≤(102201/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1841415930639/790515500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((182914584839/158103100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(6214539253593/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214539253593/5000000000000:ℚ):ℚ):ℝ)=(6214539253593/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7057520834669/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214539253593/5000000000000:ℚ):ℚ):ℝ)+(((210745395269/1250000000000:ℚ):ℚ):ℝ)=(7057520834669/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51001/16000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214539253593/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51001/16000:ℚ)) ⟨6214539253593, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7057520834669/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(51001/16000:ℚ)) ⟨7057520834669, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S15Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (51001/16000 : ℝ)≤p) (hU : p≤(102201/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((182914584839/158103100000:ℚ):ℝ) ((1841415930639/790515500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S15Grouped4Support16

#print axioms solution
