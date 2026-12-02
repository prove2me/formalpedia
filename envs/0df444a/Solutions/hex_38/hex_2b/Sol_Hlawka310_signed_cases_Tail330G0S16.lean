-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:24:09.731378+00:00
-- url     : https://prove2.me/submissions/d36d034a-7e1f-4497-8b3c-efdc685b761a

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

private def supportWords : Array ℕ := #[426593687616394852515740631444279205184152532684223505842238810882064457926260366001996871995748942444640848019916615946863396268399805488128584415711795319591487375483017860111112467607684673892997663783892181313440149889836776695059766135411607347184740977440296170682232461863297998705121896180082984256787986987941856730171384094647192322831594921584692433793830296472512472206578589104007153687455499763921664,
  774093210839744472780968690421456822456064003723531936617807219421178888705492977211617947372208916436114604058025355971151549975278381014115305631859573956713917742098976407585612190817602054427812831020714097204048877871505602866882788232884540091240941201243420705448852505274567651737878505475481632730477995812719418347846776562028987062550937791446708103002938882874448100674512143094141962557692887849719054,
  874609835104356087912000689505523405628087197769580611121068671126340254672568816158017184320819220374102823131056895059068076376826102742362728603859789277214450274067005986926570793785979748097849786327944795374572738580807012661271857577250632887265801458990126540403378525673432800770376446931599872657497542548707438060073707929251727662702235231912162988533254481590353898806740254854715905376743537577589859,
  469136667862249822593061372858860009049699468126707655815554927387863078922991912817967824564718511400015159529519731887085887891594773284425661450533635010934357254727748289883411219173627503588713004038825320242860866112946266530361298991016661251947347008500734338342770174994316676919299760096867736070495064124221939335200398810236180367602616815636929057596551721789765561910714090515827181081486784167161467,
  939958097537348465289153988010250861088470460627497279898479277096719373785820342477940153671375652533236067032478791209849980819592553251464738786945446262162941062762892066755878998764221734344693254724576192196642831388806212926962811910562201172540596875309884325902413184428804773616302265429674434313457672020855090587056495575425214107461533834670560572965464616985739102982073673570922853511209814703534606,
  1023517824503385300578854873073337650642343214629722989353559717132008530722443400764007097206383876336855354799290607362421651506829418654231496192824306849351333661398352866031215616472543662800923207791641337557076906625507845280577277421859199824438741133737672458014481714896964888720762966202321069243897220893931192808825880699262607929854921458997106319437141824741984097424067056638163212951647760883523116,
  768191528155394896058392283885800773205928101352549751874107124038016782502974712241121818027420041347828165506353372604356876749254562876721600324324664281121028188064185446191124944464284803048455226232228244209429145506993718935347884187891555699344796087383975758616158900091295661710672583829807592344852827796591106175070330532128159563827790316524887132949918050905293128388508298702152402487737055154087664,
  697256709064965690535101915229184872420807517017395210658456993802458871864301855365494802801843557586182849238352304706460101968654895383111860177245021283186940252087839956566681869263714050263396585152085917309385674368542623792849915620384309913664601204130711842182281328784388099377258565594127441049983177416973807390843101590312672694526086476432523699556611268362636051316210111441443911613766624734089989,
  1161487243179764718818209624277461048756694645080877662891575363339513259078086120800452854536766533173352168376089310126436213315747142330441331629470396981118682174906164233508775480074081107282957656344947352950090727508600342743350228837579164709681082576820146896985919599526463839422512619751507666498181745816494619927473213876172405256302310516017026820447172672558021970547430004015912072173408444972771752,
  341388434526581307507532131799878925263160754689860135428890568027213672727930591633485021857437410301441552168061810292224761032665669093645933105781399025154777407983427812866841032419044348312002028613859031528238988552884620615733490044127803576755055250785466778459821189527408458715198638480081240843894916829858998611276162041860979518078386998220180509458514102327802241004708875532495264242641640069776309,
  428514558850128874511969034751345076354758092772870195786915381346660467158971313044618326217585469665119654469756221786414244843465398519497598192971197106342800051213226870296279097057691392020684190511973925023877371858742096298665111113792581754859354529489583454998658922933592779576912342885371432410009794896639897727718096925822946562688794386176669707382449499491057818682972933711189980306790972308544638,
  1046183132436070408125260407759265468500302925636342998123886754120871740626774636381046195373130214424488232857658326276828827363768923892950772160632623206440062246311743509569309867108949072872961294178330147892783678178237212274843418569285619623414393875614877577645828327228853132460847368450699080583372623069008104393853184487574221858039052990485838339929853884535999575435444426487356011456673026700804714,
  1072382583473509902509992493006958710125420834379305577830366862380152085088375977393948142297123454544989074073886272780499492750553508415244725126154906559984202669182364716828782975667350833511219631213213282187842448743914776173416844711355325160345471946452453525490187997659271576859997149630362014430218050772291128271139924801301669946276859463284062449959386826223291696417869630601055101594895771364242890,
  764484667180400865235756841965594947820650630792262893088601122093993996892067300543989942596006675303532377066400114362971479133605254117625293955422455165441906199885420073848436518685598984933924476676261431390567934283304582008383657830533464682917487521663009714418336536786966731854121729805850161222506836931999185106200648975441692965003418759570796075556313614895274165981870483107864175017017794454906808,
  720608430649049879014007427678901393108643506314562744450348493792893718661547640810568549878273238605719678665768747184302004686688845601404522404073959726898089717944652728024032292794420446449672787893456918961082275780900476656207992351273853924745995647869454170572798198562518506004330230009852514365353447450759545079462020173499134840963314082117997694869993336061813162383986263482079910317909155912057268,
  1097846885488933205591285059707678614486029532212925780116716698277094314067347476643428721078716437906925465840314197739538828471498976481724990684401768092596893142203633408666558239128787284926875410296844359259630917121912216506839189080827716172573419104513004324467896241878448303214594131594227266167989305988851923771710855695031173004536602724578350320539950527817756621847077208229540872677260130469781025,
  641450915400853549398374017182847793973856708315558274304304313371758931866990542208714670089958511656465561694828236170045841981062153528268107678242512717091134011326406257632294261923478421568501020286449057136798990196420961738710662784584841589358146687303313003031442321176751771581943224983751407140510778264711329484826340661165518561139999649435759472185383337004058542413424123259600237999909268325793927,
  937322824350044361156789972124712363452801780264739715773511932226303877610659856254602115173164427814921281793857915532015572173338882720626283375130225317706314743987553584633669408024461899194699171875538413199236911917525277392174246116384092714003464005768057482122572135271156325936849030495004927262359034870503845171010238122193115726070342112404254760785865871788626337748893724865451218984906193712375078,
  1172630959007728522508908958269848127472021515146014684334606690577355857016467009367744410745437031003833759077401957969927178596303946136038867500698844711534244311107116417402387394176026598166478470750852584369641712443126614675120576845822955922375574593138058269902045133662724983920433992251222348800577028480700041259227923935808986474192914128256305338214279941126991163610211123288074396703031900860007306,
  880799168962793256908824440143918132621861843173942603362633003172260582587953682810778609020035283959865352596112655329154750269832570961049398770171672710924714690170108706221823956775075184378943586039930359868466195372491804634811480542235217883923046830045393695006198937053066085424487058015746188577358863277647561756861265595778660148057984053296209999880866414105860781992433268117139190784338100647478850,
  1172011840033234757746484316316275060246749289964083973925425401101157320363326841242621733191748996108528059005497545665002100171460482391003803418374675781247251991182002007337332334735750462073493129624454444439666451624081810320586096837953284057985064025430481272947654273493906282689811132805020143231355301136061775670562351799407527977793214552638631510805015756751162685200235929705341706274019947213710694,
  843230519447384862055312200419789240206392298869678561716448786779242343705108442153381963805734160746425248347029112083849890919916371434643369606354626915290695548195316878801155592834548182588914148623002526897284343430224013890866174033272488261144318586720664908961616667064512782006993685448239853677080096391469056929372574090072485539126928987175995217119760678608041123391417817048762322466318548799733371,
  772654484440401294931421165596058150799157304562055285568336716334139788959011775683409422269114605100016428800201262294866288915040383047561677250874167725668426540548426894229369123298201031973031257665066649574165309749247449532666028083309591395204725472008353457222080160281206681119976868835870923077232870699169401312393507634804410883334866123781552200172361054244699806635145350754480841265420861102069370,
  728280657767975632952532049861052867655744806256703243004850759861274130587008455296212119471720272921629960098342419706458858589473903715522911850681815197269539061480774586849262866236785262094348463427456789959101018346455375781493788093112079689277683275133314108086917390869430690129493736924128061220220951412727508535532220587996346982604715009176896328221630040752315635179150032695186359462004248556225499,
  594505822434300977366619365669259942275145896240387852930726978987061748071205595187114892815264657389918185721150571967181997287173101988933350347318004894481223169671480540983436659421603626109367795244739556485908256519157055882861850840058340410523436373280172699243047422902336665252653086522733335121248656500019865418293363550967093361228907962769078905095458972603669721556335628107698289575753614983897033,
  1084487281173620910266979063890147878390447323428944935475998279596319642765564409633122954555744355312823118494785568921042547709322100876022540696941063179350603742804866795704710493667503931758167657589280985402578673670861243729653346554472025084090273344271333127476352157336085870240196698845364606920636096502942723161667130966780449635000236080342054151417579496357974107326882302037966852939368573162784998,
  578099344761092069594813103308006745984849614180361161612133513636150383203000046650814332920634407338470858313085438329914361109915582663886009508265020097622430751319456724410900186240364315229188014026963918009226283803274578922553774798244429318219611603678817597658993657297836627218576012414703034061393411795768230480258821325184777238075524201380106848685185419841339007430453920368071417397542191080442028,
  735276390475995393117489454575504740912144200037759310425640941276546383247187669610271833098031689329400847329792256467266674577719264782102252161779200783665028001293792275703828782260278724541776801411113918076212689828643846868367609367706393801379037151331895932270574462970553548746644848518131209498517520086021911286364666776240191516095053008621090316277447660802908918436660739738554528329630624775556935,
  1035286482107615479846297583426489801937636338756930586414543872024447958275472563114581093369305930225335759230185763902659028834447211996600470754604983955058064645889249917309948713546860126211652457381916826460263847332364229397280502865350775384861480363319715186479361629374171635076507193183485658207436115931169452775211085646243974935291683053053780163649565926321998905319475901420339172536715932232728513,
  1076338599036252684947755344402636351347427698603496827527791810936790895595526524450659919899802171864601073138282177205852066757604615331825234380427191102151535974784298607929681718952843166321284199408490079550490199347820177025112973535714491029942241868663477302502978869168993776535953115691289755775663946350667592490097254293587573713752273652461781414463438145743368953071969020606651965584366927192295325,
  896247638024104971337506164588228902004529685389317886109877949342455298897883182292912135158015468667715507084681782201852301497861689802451349633996162328421870982646148842901129706569679490895837094328773674871789838565287618475508662428591241855755601322727037011531813439648405788486348396410952766776762420056804353221613275022548073165363797788820922976304412024765516761966241331722590663841997970798858050,
  1066788703784780616691274254394241548774597456866279252065979387581351935476177740246352317076536780049131153340034165066087544293426292206243072528064408829463752221587332908597347704017201004816595642644150266482798099098172288533636875786352001241999311101583917324852667070781852293530943518637734225035997207129541013018273457106608083724552155747935702789546287033403247765799090096315995173188951764186812117,
  583239072261991347774967670830642546904686027175572050264617603621702903643260124832193106279153539502851947649296592908616042626317184711741643504245197092139289467606076853181344527035625939128806630796401235656291241899158320609910226603004338345961099129926442986802568198673526665673955529886401576761637711464102447434227785245429984149000854002934715651079974353945932922090208625434977770196440221151603152,
  606413735884550702094600617763788270137542884064413538681938461188994937146663285816320039689383524567022587978357021763502526361781942243535817151244991033890235923499701176975939080847593008500389207234087996586911509719433482141392845392095321341092194286488595038091676643285836591002136379209876514829896225096677630195498085084666110602217582956334471467815144480096997222880979529853498212225626558508445951,
  794476156380651795009415936234296073491193003046346199372454665013579785427983624194591624983396415681676406862163540272894567100862290280690545610208115064107029314076652732598938890932427441778634635198131869933465996208252248931518904449534751145079691585178685320885787845810416555273916833339503629393402000144356460084134606730369204340015163115431952214808344870654653455678547514058641587544975633795958589,
  1110534016845784320047153151257012889936704912985952661926640619384045062915867758911925207018793446152533717667819588958489606975885837872516850017943565831044724420205303297971157511908638493732479615053122612943857569700844898992952543122216780295612854892916012248035411770911657587265033040874210111261489944239915761237423924357061988795278086593703240311052202920246772864651616078781973861891787549562540823,
  760598826631000545024936500276700427984775233306720911594073709594492272334381977593941140519862134276032433360296151641202143172514918132583778239003241654784850086091199985205072866189955614465949591424768341348066451151457307012158762396608603824600479808042205587094401220528481595083739478596522789597358645655408794117438944055218153045504832464153490471724756620013179317743355082158863746851913886043346305,
  817822642600900532746219110682924052094708755611482192867153823766026620343271698854473786502590684007841773092542274518511908962281810457176698339008544320549261372113364865935338612637160350775709489868197138083111881911115520130375332125272766620768206022528747594375695295017860658105225540965840568090496851311495625951706761550194113464175098973956261320247527512782659926513261543400757203723271301617240805,
  432891132641297671530736425293593027487510114839865473715466518781419652338253684709886045728689369969412893100592624458284073162013491160729177242870732504163007237851647020731694997944271712301240227952260642346838295799421577070183935044744938587324248496852030716778141040898952354208937517846979163351543002019332770922368103418354404052333051070217272156717584164240025200502733166788485191212492222415124928,
  822622693897392379906599740100826023525115444659984893996618082901668024330034699671618347113011801466185632648408385379966300135354624848390572078480842555797809922230094226791696924947794550680834160599893024783831518564642271727330405601826449287519170865628364464013192773570517005560610086996194070575875360897030619184315339263287026535639596606637526569827847464054880685115807960767630382113393710589170866,
  723662966790419530420618596189962421863808944086058710594900360367051052104667422904135437411270551106092587539483192226203471036897003828793001199663140311179942178813452747560152777783639884553571463461507876990454853420396782990692153970854619548254407938796321470739030154600638396409245087233490795625506517370994818886522786905142233674006700473934593382413689753716012168123400586215771209489359514343178102,
  1118829074479809951797483792799646084387392151076260692120046161276772718784998491203030795624933332669764119002338401524003602125035035497191018182777380282959588862778242710416078023693500822387637478738443737161950192646848548519182174506493255504250818538824239063013749847378124173261212671166823283347490755320072545766151402876081357549977192059016933704044930909367814264494802388635553585631170523248238300,
  1110674924360816973353348936316686006744021814215343426068692002487854522023073765273655542978149138250902006288689940339973734180533229035646144613379273965689003013110982176308954455718762916529093832254000906698949599738587636857694221028131776458246963873774686346857710495720102295664347199105911352449701501270618233336159821304643224047624773097372715820778395188319087054252537689164444732325117218856773729,
  308437814797197122954106124052213987831111076697620711384784926212249801003470]

private def model : ClippedChartReplay 128 691 29 4 where
  core := ⟨⟨(11126713383/9600700000:ℚ),(1227102615813/528038500000:ℚ),(877/1250:ℚ),(484763396349/2000000000000:ℚ),(840877669317/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(1489819/100000000:ℚ),(1489819/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872203320983/5000000000000:ℚ),(5856777/50000000:ℚ),(1477789/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(6601687/100000000:ℚ),(1489819/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9744406635531/10000000000000:ℚ),(6550741/100000000:ℚ),(5856777/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6601687/100000000:ℚ),(6601687/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8236351703659/10000000000000:ℚ),(41874653/100000000:ℚ),(1542199/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(1489819/100000000:ℚ),(6601687/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9744406635531/10000000000000:ℚ),(5856777/50000000:ℚ),(6550741/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8236351703659/10000000000000:ℚ),(1542199/25000000:ℚ),(41874653/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1647270338681/2000000000000:ℚ),(11512143/50000000:ℚ),(41874653/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(224220636101/312500000000:ℚ),(58779/200000:ℚ),(1246243/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816802778999/10000000000000:ℚ),(12592513/25000000:ℚ),(355741/1000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6601687/100000000:ℚ),(2423817/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6650546553659/10000000000000:ℚ),(1246243/3125000:ℚ),(1246243/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2423817/10000000:ℚ),(2423817/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8773183753659/10000000000000:ℚ),(7784503/25000000:ℚ),(1542199/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432537516349/2000000000000:ℚ),(26305647/50000000:ℚ),(5294541/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309095465801/10000000000000:ℚ),(12592513/25000000:ℚ),(12864123/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5203474565801/10000000000000:ℚ),(9083991/20000000:ℚ),(9083991/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8236351684017/10000000000000:ℚ),(41874653/100000000:ℚ),(173491/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8008822703659/10000000000000:ℚ),(10411091/25000000:ℚ),(2189933/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8773183734017/10000000000000:ℚ),(7784503/25000000:ℚ),(173491/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432537516349/2000000000000:ℚ),(26305647/50000000:ℚ),(1184341/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8544319653659/10000000000000:ℚ),(1237377/4000000:ℚ),(2189933/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976452009783/10000000000000:ℚ),(26177151/50000000:ℚ),(470237/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(224220636101/312500000000:ℚ),(1246243/3125000:ℚ),(58779/200000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816802778999/10000000000000:ℚ),(355741/1000000:ℚ),(12592513/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(240611692351/312500000000:ℚ),(58779/200000:ℚ),(58779/200000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6309095465801/10000000000000:ℚ),(12864123/50000000:ℚ),(12592513/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 691 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3425635503065543405333040337480293970547187726787177353684985900809672571924814221699937082737123068689760581218870901537905711099524467927765899488655665842501870618562613832434449450989871131668950460328057252140104778353442350083593151329722624 (-94699735682946984271954371/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421415665759854154494725260685123921121399422828580193990675603855852668309786632026635363396573487377852204527348108669335404092640165460547071007095452274665972321751341014788282292099670290437786043248486820557036170707058661874198683584684288 (-94583079740881141724351457/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425554340827368693749635153256382578292441805350873571499657850571378046603117868419278857337740902889880842294170871186003173978889298674410602627146927704689881240805859284813305678340042809671225371029011443958306369131280408029078440242176256 (-23674372986316097688221079/6000437500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3425620994924765616867773125594808067024072184974984950443654133677365372872617383321454948843102043053865871091923923759022864172140831554321295850170514962588013002325275373643119809477291537695681453414786777928154598354209577241804552523706496 (-94699333660053422312657859/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421403215326655260891461131798115658713366893096479942392493346331512471322329464946440171285116973753267680281134047635507738781878244035272534529164706783943062410644521989978134899766495502709043771430901035596370442675130354596029686647939200 (-94582736013136554623132859/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425529570195627800222983991793306412955559481357040333428015918749247774315108983049181534624631297836072767543069155234030307930936373122464822529848864193073961355693850704027218265665936567326972681790060274538310177561613592361832894693589120 (-94696805035707288189251457/24001750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3406522655524017555763644109114641787935897649077867181974988797036561105257698260546863095271420128678514769604485105931856196485347892904554434418926841244729327698474665516026774367774656440667649556213796124548573186295285761213499365749022978 (-94171370933086874464204371/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3429333542194928591055774165374350451760371720426891095101343454722821411356438640868252126905266742406801281984330099866412988637118883793351654506331855115348580361687692124366194349521916706097182093788425564750222768915704150924896847330926850 (-948019644517242388881/240017500000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3425390271206615483265368554564533870185780529151198358045826904484566581583020055254964394114172378302105744878571040581109269951024760143190490791466710694183345668816564038874188998440988453422626958084963498432455483637961888831813556795891842 (-47346477446558807738651457/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3418960716430504975842787669445673051177559339700997928028186074129045137199555892032267295512268932076989354072560671840579960625127718586828236446131588309421840492101007255315917817797834457237684933588740733658280001113576929515531357578776706 (-23628803373441723486183579/6000437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420799733973548232224956369763848699665027310520142867853864806786266344208773918770858274082202639444793795408769999425647317265619101004260115040746784622490249813501679945536597094000422236960764135539901340328583815127482416490169647201226882 (-94566051297709968933632859/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3415725140567744215175380255049881786675078791298634247050296654647995759625668856076519997807772053461465048911641711375192626706434166693037523670217785145728900852037334077823284690075339052137464635492867228600478690317997678495586838229667970 (-47212885003233303433571799/12000875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393122837723311551567790302352384390881974314550933799811067722394258014579743014194479183209603399889312063813091610499688750859986591635497145059614649054386952333992153315183341491626500560278440374047862483420420525211634462139431349437350018 (-93800939236170058943201457/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3415885068726408008464791641659296055072734805829842917179024574877303505007247293290888199764466633168170547915257326495838675039710830897864167024910882273772674837620543487573404442293502639854859640033109833314758045265399158317169096570916994 (-94430189768039903351614461/24001750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3428163175427301037352544438939596354883781360858814618604991512160116957789463841042701803811475939871878374257562014107769225951067482807306203940840851338588969607654036808236918870585529696525663249832371533601698142475644622476819138227593476 (-4738480685123582140790601/1200087500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3427552322792614278020567364934527050519497986313239568908086140815172832203725730383662787299798844065030167245300878188444448426916975943197640062311740587255467487463736897158622458664567165736823064239957016430673968598189466419116037929820420 (-94752723946566035434961547/24001750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3385026670042952106781948671865691740971649599372868824686746852377224291543456418308730838429312184869160072541472415207506611649778861541928041174253660469697045234702789709282022976794323079986790724848548499856691639852686818659179171491254401 (-93577126894488792394451457/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248665019529548802589763845207947718784450937275669608594166404221389072157830675066900084158305616941546609572585384156762283399942526718052699060344413630228529437768648953019944502231669269159005207422596399704871659819968060699194013389439105 (-67286916517586073520862787/17033500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3349036739361699016990505138513998277613503188093765744363487018522087014441604268984577469140683106016384514173847001370894323627424762911153628639751738684655872566329392324442932699043844294662145714037599604000245936975978647532394449260396674 (-92582205507435566211025473/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337878676757009685676282428924904139056036214603280815606848596013383057896542490701869945411437495113473994655494810723799033689253290141783894130775672564480485359670945152330832066167960808480382610752475535141126655106956051636007402048647297 (-4613687385796912207576851/1200087500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3364822221654286605525516345049436546990772737400263417420492484742303445896627187827549514396888194822361206275832576585050967000730389451204972047407315238339071228909938952733754158822771925728250837041031675255163408571044285779005244336459905 (-4650929428413341340500601/1200087500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2581234438661049040927086239686653783721244514767483500250883542896496622333409250577889073394695275659209630275909039741110680781581165833670786122173921143294240507374790922794844147513350137229197377883638963995568346385203486853194213309845633 (-2073847438553484447965439777/528038500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3401733927190091875906938262084193349775048636094729748019380741475510860452151931427926141328132542431764253161964609687410795390564030131480720112876733316371195660864352776846555769531289803054484210503388172841432872663022265116709503857975556 (-94038988060709724126145629/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273835758183346580327503844453352858280401252154992610368702194863043808949767129563381696779503811808659544582339386260602514932323153954132068524781438697512380496464279599541025797182105345292647935374379728789579388872455409158838754820575361 (-37086861310720661541714573/9600700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351744448113144282025151730466641016574738751737795906000616136461755632834360059263198841186048338903072298025523192417923604457204014814528364204074363907946672893614211061264876345977177621212769263810484153724060659978550175791831069229179140 (-4632852917653063769915601/1200087500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3407915306804028034523192657665708576994505873419116725550449940478359238494592218261713509488495815125278192721401685665092687437044790947334036404760119679803399690018299981109896583802279774347885639297570210487130341317636643956688499864277252 (-188419742144961168349960173/48003500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3116749137404611628874718081060545528542110502278945426660860350414910593565375704049412135860087105118796361106231609029982687552747688443209232606155279968537073284692735822402186529259110725775919879071888706269912790133944932908688277700047108 (-189732944666853830082608307/48003500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1885711851596934038923034512568747910981723814620010657776834432967297465875581002994458753048138690542619757770072738277924624453377421989287406361439566632961757172542665025033752420320208619892694000025387193447019491697473897967790987591024769 (-189758154383683536301790397/48003500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3390975242184228418263025267786288914933795952018318710656665098237109964133005026898313868370915696972994764294966772064420045791116004227153266440828803639419650789442926605575636972761724311395659058979873134897641191199543583355852521451151620 (-3749662875383005739142747/960070000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307007749499561023236328814448980696298828601378873468949922685506848161837242191449231202799079894809147839588142497002049709222500169930956973167075718173691490580382068790124331135575005995130178830643303894901235465216395798320438359726407809 (-3656813559525045620754747/960070000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340746417854844424570274820872788732119342465706265379183115571089093850922949196087110607042196835251616603894396937019559373030200216677743137321848294140029521198541773365211961379002106586101729759399821172696648580359822826063011245753512065 (-11544127921817728029206001/3000218750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3301017919018981611470352583327032852544303552735048075323043245433453684940736783097010733818608128369611554559344732722783792092724363163926700043544186079894313047574208646502998202682746623169043107978503376338304891651142705437074878017691908 (-1043254321998241068371512107/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107832751855145684040961007817325464930118901315088168896812031392962795414683148837533582724988712379398390593045504691580551504658353895747013334520829670420651444487117928941424200590249847579836369510496591744989898043616353498579827038228609 (-2070155284266089204784254799/528038500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3424443022453175995939870174397321892012455203218748342120824647303381647384715758864791142219121046510870127913006107050132044058437770324428000406748753190749593680566235201592899032018944068877217562387296749589906404086114367243955214896718085 (-94666771961136094930473567/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338449469211236870311334399879010763473200657538747663095617660925126394231411533418634212517962384152283285961148505951031160386121791459170680952570515233634421619030909719814554609402384782424822521959469577178492798536896295077177754111828229 (-92289528227765938494812493/24001750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3415799191993653358388086135662920340331674922916842518942678584222510660470685157297885705687426004653421510808670551442171944730137906134697656171491541590074888864712465491360977793549452321158969420971878105758602664481752315593303783704224015 (-94427817237326358202037493/24001750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367875234575016330365113628814089770578497494417624282389669539360657441337138863895722166820953623985142817494885183275680149900788965690903463174173406492107694677905349990241954032947884950477290804489977052081882961121589123221016679793385601 (-206231763979998502529932377/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1380309515328285563292859048863546120453006899106329327116596278742795646650151688318646266336002363642869361049865446235141501364911524205143330585663705319328294821255682314118580634048149906489104184495443563972900512437435683043218781847879952 (-6480632654680058711701053/1650120312500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2742184001691725457583311378015359823001909510377231097128575417647874829733487135080489955855804361850078303691314653017676040496479655759821449263728445447325331565356841204433491255898386638596328862372825831322795432867361525098047784597184773 (-517324405774825393810705203/132009625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421057338124881103598334869230006054478683189186190101983309268207987209077909260046874304487877510658652289629147131904163669632346208101905636393414393965548238994447732920144653806447302920116885997519793728170422460601114761847998493004001549 (-94573176533538611973724167/24001750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3199546992635730093246822599569345458106716231859568594307303122298063625646156688319856217911953434372088847553475336072608955028441278185886889744978584832285078857885339957575162990340972505515256850478360475797860781282085347633956929473245313 (-94712388189766141860507579/24001750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1902807989429553645155625631029322733961905608970138592579424536799820677195737136425837835568612914744282698288372226659229376050087778051969564014706454793939682988858473849682036161926485265175387926544430387313544850382414735095691184314478865 (-2076166321574083304768382447/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1375725489828063323385902744613246790839935848619729475531010123606926437973407552397691704890972332848343231627723837045918902093167713141736574847682422204059836317214488537088261625520569426383601077125893701317812941901174978477992536071008530 (-207233150624649291720461199/52803850000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3382980891958626735936490792924298557863980214855134220885059629706605169427427695765080720379522664830467900751531378937431330499606613969807324641899192842229185975111327785732448035314904925681531170705369103785417856072417205382434927569309965 (-187041144616523025740338161/48003500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3331910673604925870998933836627412320832675690340668906549780869792784472714271519998075226094881106351106496472439721433139788736750531198182327683991972665733687229704109055805791919983533999204918357830774764122846529677610801586917708339474561 (-92108765461920689547664377/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2681429820767766957842662613965759377944412440326209986855890131513276800695782114057386207763208056608639145333299965987191341712578184444089113141969431175164942206632902875492881027726392841016200132977138032085006996526500724446124051655463041 (-1038055349899318608089482263/264019250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2721600961155475044504509871302693280406254915966960312111091488466711908059362323116722078254998041799709203970665216418351144087631657204409727206314259476418083340106143018252685487417293986729658334730640676886453147276259572765931113847841029 (-188062684587916508774631747/48003500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3394265803119129243409087380144188956602692829466712565066018935721685182559613347256471312782552143226768793776102475795976722851074644937326633338470755658936432988075671756445006559284398655413695676249922496548661881297599359264010265197166853 (-93832538885079265102264593/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2826134381542477153187222710031269532430599563298938430365284305709705177024920158600747582627214396555225324063280313496082648810747216928220483576115932547240064538877594028141830996668127526476410849977626125823468859637262603356072321211838725 (-473983461228030942411/120008750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367090570767241175650268911291033962726972266279754620364786245117588483039699004304473000928562532544967502593877941665600785370152410429170805821122047527977048652765509357899351208703268057859577075168652144858711022293362620036325899107336453 (-518440065436320784827588321/132009625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3392093567182961738212318930395624102024925468354644704279058246276665771072410327245415982351110714635908704226555283333372972835786895057531626052168457190915469512894973781280509724387613733418063590890832032858247704066437578933450910254485773 (-187544976384578172466388253/48003500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3071937163159344905167072185360756981021169172753179718676515848997708811676105626813213065841975448188230900685331223575524720632072863002637178359325166263726457378009122972190601851064795326468733460416818776912850839105265122048381808968724746 (-94049152292282854282809057/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392537834993933462833375302863581644541686582979372854986142905836417371118984971316277703482464424664418645920717548506603876599699992188138796698951277871900676412710758310396911403079636818277067569970992242567631175522859571498698813169725707 (-47151022739000204655916719/12000875000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330702486692936486735484998309135035130533730181427950705723035826781021492175404563355295057136578136702477246140315501927284324392772233986950649441067573378042834149158824312775251763025329683020791923451265794472268200507460453378315249230093 (-46037683188062968904717751/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420895039695462516104118902538872914658236299908321897078393087922276794291773162997099379388664872670956555180863041966476952635354414573857908334220972777706331029939205961428517942803061837248887950587737453072475568941431793518647197371379981 (-94568687176016013960804309/24001750000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3393057538066346133314873275849300295278611632013344826527473708074293079190426120328729882826415302730787825909033177395674227562700536188599411574128269783785593029738641868328568668291538031279682810023152592100959586985626352257853054276534403 (-93799135646381700843281319/24001750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3390151794495630643030071413137792671062789440746984475605299616714912669860571927237996633612281039396784428710347940739227901970672649002598698507892640944501929163029180249010876675632874915675674964357173881232945627985205276193722999550906499 (-93718808167040534886025473/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328211696786010898595888491008993793064017316537688540334020386496573674623151983620314095959065417085860752877285084655964027078534324129692525579127990750122086534103051344299379787470579219598353632627071514984581199267903975163571444417483028 (-416710118696349975337629471/105607700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2802085666551668472067742711618757615607346785065650188978130368362712385236419352239253166474766451528703158765062787481773187975191317182492464097574379485517203379244274086434454384579238107087993073795545766193733248178431923217685376175038741 (-47219940800496341672794299/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2017620414534153599378427787445265687768263889682232258931788245918163817248023781877841939306987030170910674670248595182161427303935273067859860188293009485240806945447391784022236101415144735021540863405962784806478185849897317139460616458723606 (-2080045257675127871782550907/528038500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2321409239442736680095426804717707681224381595932375445770932679136365946435800090632505434226399229319705440657252214289247898931446299389588405920004995091760701771333449821605966012784505092785763812165628824256682710690808861144553583982797077 (-1040216718287923559741693691/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1376711913166295549692259458021043318489743284377759894923414086376412838942796328063227037113732325705689366852020594817800576401125622514001752013112241537865379938239875440115270219008173986907393547524470624792995549049006254041087697786388758 (-2083814040369644477359461141/528038500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2818018261912681686501612740766289869542807036503728311910927766736651343353422143517900272647772567368521425295154634434556322038068280283787523769291444774170174392417585961145032083882057627913282935569199020801463996394182953351576074387845399 (-2070372070717851905100666243/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1918351391541910120296559304754706924692048761704120569622190182770590158109201099119167422356857911878727631678570550711773050677104618644004081181575543395639504878682498938077737821530925186090136141070771402168107353571969591801246681351942423 (-109292546682695704076006319/27791500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2327898858442606144491530784903384412761460630672479795876856143989496226146219641476922074102636712562742473219835567131746920692557785957010004374805819264745175837502582403308177283741763359591647885258065363353837259273099749546387339860893975 (-94805349137787426629981481/24001750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1639557592688045246255770067906761292882639676673304945506304854008519869568183020189194703759393182469882329557360965564007612604527127049898708643259813493345664741258737743805910603708227341288305323815485180187795606627294493716163077242741016 (-109407253105745180181850467/27791500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1105946377642687668214451351300801885029152556382452535800881066890086188991915815975460508668858648225972173760472321990776184787296204733020531025037440121090454133743929808421946237703694617915827155973412169409597626516782473711857186577395992 (-2067510680675350575603408933/528038500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2862995634172202047631018212761790805745359407908541528056665194409653371265739375232842839056994833821282307930101499208018744669510710423507427750123773289351646764694494316141170030678381887073957380318547435828507564186189982419395972463452421 (-1043385886761202931389362423/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2309283507290407545549935548346807943734105882773684866210861996628360824468848620856286253875384257229398016005646854850075386064518269422064162409430468647986052617171123267145906015304816715718771361857039408113796415997945756828798122358595845 (-521164457153000564932105203/132009625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3013158381511126351236904158921941582351185030594879457992783030165569786284889394814557434573241109809173389042278242396062577725467668750114771106399766627983183336745106271079524847746135623730573863937143035682051588423998381262785601502855429 (-189512589321898801419942813/48003500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2591858226609303110100526605765954528000089606443858443920593871742851874740061326170036770577709840257472597821654850979993695167096073103583555102411497637767004878439787945334405663461306422865985778029310102121262428466773813768121224994160911 (-11841153322727818334949297/3000218750000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2183612116494137327301148711963024027449741204880102649928046665313408248809375648355962289562265320289895061068109277914630007875640881213487560444452596385635740885891449566491593693387482682530334986221253351223027548314653246912334473460306191 (-2082663231702972398114310663/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036405904242115635739066686897467661960209171785163908906403979871636246194951439378832974797261274913126393996314781659560795807442292517106261394636542231650954042091126309758030156789082001102985787978936866573916214577440236457538157276983567 (-260584114556869339865748081/66004812500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1655967628301225957432132070520808080785567951683705588602337562032160614122115778433997095674082113326224569127353589803881641205739008417860453942588110256383272591618781364548470174905273012047243296534067531286568325236935161477932159488844048 (-1043849038505559175279382469/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2156076003908000672511471752127188598650242876785663671874180687709160482224054870750886219937541687265355176549192167576418668569349141726822567295409673275045737577916091680990998648457919248813091785247551582512430283327117472796037126921130256 (-1035827643893376142964121543/264019250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2441937116652776908725116805628476832243663470648590268811644748838437166655107915354073918087976588906054795196748450136096746331992889290944724669747386523606490905997237220597208361397252998450835600843358510865865070563758589400037275998478597 (-93982235678727861605626419/24001750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2387044563213152759729705714097351037612310256676397448039611904079773314508830148744659658803627237353598171962886807130154346902377937884938149159082069726728964081077514580729033084920209985778721123392484925724758714649700877616868362201522307 (-130029984283825107617322243/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1868820598926537334327198475127373344314300926632391802806882362032280205399735539188155702807308912747693911478664312963028302536827603134774018973427667612523940028329622180470595517510778195995892344639418951424577973926536087073224250234667283 (-417370398230980205983320387/105607700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2559393122963768809959139038444442410244075015691260549532812724090065207122252420016288756909982678065088980415421758687585151846732269165202486777737605618825229207849567494087551082181015757887438346635031904386736908969741817071823731229966615 (-207389577735167592888571419/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1505395292966375068356269894329804375954942053470722990400595925348826557230720882308374723851660764432928079664699967581403447054790376359741667402338220699493148988861884000455101689798289157207882225996560264976901126508999395486903853621219608 (-1042279350325647690774703851/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1242450140213691036150481042385787414691536639624562813888459678389434231953475051545557487882813512257849854207004630561985272065683771804692824168678399149133320152261679137647006161267388167171300402052377006812869755768041509335200703644295444 (-1018207083807415338782082207/264019250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3407074511859132259823953369152962643187928724100908653339836003060468116992989193524003213341316797418857674391882832577528978264008990631402883814445294200920816593307903961545526239052979042660785472952842836163515377584887082077304078919758107 (-94186628183641004807478843/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2011241911743545412487023810623156476935356056548648670779499063522833721504831228024097445231637926342148259857174132515360932971375546527117715142966246433025298051892928810356981652071280690023514306592875822713848773927357983653386078110490753 (-186876063211310018351245677/48003500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409624871098120142177957848507955476025346045998230672325852572785885303225563425062291576072128528314297470802213133755529445168472831893856838629226942723753867455832837662377749773943839037560790889260627205046679735235163486190107303096660097 (-23564282544803951551743981/6000437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2387061858375587542967060195938375326080017171108019167913798092847101441090421635265958119155706363461865550594884826288446501927554411182055497648876681867930006149169864180021873922618644009763016661606663498330159291742298658511147935237521691 (-1031748869941809228684892689/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825472384083943946249078843367834241085637302767638284097357281714043289656687818542186657724979775183124086369204053516661613041347043211360897979339328640491371111470755898557153539190974117489577600426841418221687582057260784355352928563654785 (-511746867597797725360007463/132009625000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1842173337873690000849174652253747604229486624970766825609912730783289159930658700850160724707587217679004727981376126280184724314114571779998710825938580153508850791375691824176597469417315784263444108090144344978178618210909776656175039637799185 (-93999440916753417751511169/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1844412201860323726822735927724745181188577588199236340661306709789248735367347587102048936049280235074460339368425654972455087127033888221075430414434273859102918017644516942665580367308507922321358265340660807863581528705966184273705653218705682 (-46998634974784179755231103/12000875000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1861482865794054787201592839304316718753486734320019908173911475370233298107207430230487809431021070980381861555222033074453594882142308624170036359510231458306132496991483893836343658877736268878696952450450242799129459728550884062446342623060241 (-2083319152841119942666988379/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 932765331918284640624066335073015574522386835544428647202741487562643493545547759315067449488360783498496712692784142098367151132815099761655293111168024039667346934183043267216551894347431601997688315474324588557496961524920192160926937636790546 (-1043800657190725917588857949/264019250000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2200558171908154092198105534870793530030629185418917297414977926838640469539335727702191784271572630319544291180501278383461831635240483058475085369525445355231141780607473539196379757130617297007080980067290562089710326315793192595426804786544923 (-6850889923600904594240991/1736968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554443488037168274353808890202692722516159230360074435230778467160654078581952538314534760337842374063002206999039097639803244980357179009143499300291313199372642938702255627465529109211045986803711583004051401123959057725524066137070261319684379 (-1039113163230888728303341701/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 936325739062265875721569079355954507043649938276689506781193194904679450037874034560247042698916290208708932813142294807629183670631258769847123460500490261366200223650437406793684069366269164600720174075568825343154902087435582747796672187740289 (-16202134393076539293095289/4125300781250000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 994357755187864553886381108310956506861320062482827810484727582658520292662340032055735878995919585149077008782059848768834524195387971849134892969144941898305573943001899753733246499399235543083772571429305649288516578989713039697417970595586321 (-2081954472541683842754359679/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856662006896189379962906032907626062090234898458464003995594268632323328830394886129806011901155649639816254394497207120465901242049161243860104222084988963637922280340361370384088958366380209817573583207438966419154678420028839478594514352148754 (-188097892641063627386480307/48003500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 850364457968305053458312263334323028524285141021343485502123469351038323511611508210450791606828868894527896344415881764276002861662993392218467371631081363307848847045568356004125960120613485910673341780419044597405724257049976225845910607880465 (-1043198820483402692934808251/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 814335196420670648099490567855831489990134113855274434504633202688346319140393985918031751917566263442970884001622743780611868559615284783937838454492945252430132008213272968855944037194617514404954018312509067279324610362705965847332144482750738 (-2078962448214301652926432539/528038500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2870228840969062802542723813477982375086597716082050017614807122566567116316114080171295102807609540782162243452012112857656365499674375161842963871843289604228877116303844220000066352446781799274714445835710543789156373454359819953323340023025930 (-47170475911001952668529693/12000875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2733304576737885051256428698913441450805438556026320220461535148688212684551273073073510618242476680605162269106640934317007123019346934230353024336494595570692805708284159584376788078541906595840042123860639692080716412247410444964658289051468059 (-1034375972932612936458505203/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312935964289880164672984867073831855007317647668231844521536738139414955591466700575863445561360525405742202838954591271291187410000879049576140914735085920125679965880530284878076453606454683303504188707974560177539179691179866304708554185613441 (-1026645777303290617615841019/264019250000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2649181870389134161381537689866757902658528957932282997548312083597208800193906899638645780959821524370843841807052117524170582432772834640884285604770059567555961286756282119466952374201490624332323259462223474043947005964335570854282189906022667 (-37331532126147427070723133/9600700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2200327552377729038668955669063199125353652249366338090786341669946314363718654499891865537012698984994914504552574047812437461400525515905259815412085167776790971977505218460297413342829331085430162225915635710372284542367808271425407460383244561 (-2065587332330880774476301843/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2128759440906453333816664882761763813746156253094669345565359032224399840618188604361465976234546039246454646193820126684504170965538422681021650348132673382788973932118649157473241519829259125439556836495344062100239421563990420014038837624492306 (-258621080827229819827108113/66004812500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2255401444553610029504852011518370720919527100836988060877103495112392360633943762537488689385387321861753057303760029375764186371547048858242008972124983417611495694618052534431572856838426056164728324659937841236281407750458649564929686934507803 (-37803879026964827676656583/9600700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1368854283283500250362547017249580440789985577316119329742285115437705721050218365743162811173105212061504134567376483955752337419421372066989934710186334216192954020068874570215405033943435810635564115905533698007384669283669877183319221654888578 (-46275839420803476266614719/12000875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1463897660504357351609795644425259746505448310840887081546199952385003951602459193661702411783670425438171332643781027837610332261285516489112247467306036859807372363154877051646709752625516738334492029451191190335030734276769473841163085553914123 (-93790045006483780254625383/24001750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2623958464840088876878463360905370841039617913106911704437933691745266258230129682954613753775622610687597562883194251356337973216458522571853666804628538950436430484682379412893837222543491481953745122555265159955850496414516281567419001804718363 (-2064108917336781698606986329/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1871606057768147132110811413092093408650048367022167759459026866160500115566155244853028015811878156938967697886454307833391675151122700167201624154309550251330044944290998909535238822059118918388834531862545865383001485906520788806456261310230811 (-1033365481454989374873889527/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1534910816055684530322823418139320708081785069270683268014615588129475527164937235112616415110942560829063055247304408439504991159035451597872053493052507129067134569469525385287576474215729537703478242816199347729527980633264787567070958280220801 (-516926806908533180627802729/132009625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1840815875997971002665390907469202875597730542190062436115653154400782175595299664859428940484336941512973626594060604137805037547263505342316543951357639227850120092294564602235425621514000452307549832885641907092790243995664558347781619173318923 (-1042913279290041706822428999/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1030153558089554297564266370395456118524179445176997304464827809870590691065582369232203367332890258128659543643965169620288392284850875600420378277750114234059134319433425057441319473022379419619297085257623454486951095235051099287038212087075083 (-207340891134696740389474509/52803850000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2755660163048301072613943614824189483676836472891955118505058437186970274630404769058515804206777581067436684345411065713530663124686127444246403686133446898840639917377512479924468912043538988273110278173380605588095430306503338895781989394464897 (-208643631316251599121646581/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324233299836650390107205394471610647079726730045874553123056515313717382267494020661423517467209615909428241111037392244351677289845032077745136560874819497807216133834141210650877660309711387539389929380116087097209813115759466849452019352199434 (-16075538368009736922390171/4125300781250000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2291515827472989386137800070192236969561578735429555827693533791989261727392326694587007665046601789523043098296103179715654907608162405161710133104690143625965866884128475241888228123190757978758836595052400629505247217725879592626976167543480449 (-129762307500452452871735397/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1652095960327271820228394910968304090698672744284737065127631691037831515229732362130615250046567529314524264962480493541681608277198674699387886615850774358537176090986391962652919860699089120051864280577558866331137861684464165881549727469191442 (-415153298027473237750298379/105607700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2055536932541744460236257039426848168081245332855971423212512445101837740203505142360692762497195351724510963843099977508794294027581325021712661229724598215624457310838465290304478896045193712946679146772676273900099808865321259493752370694852737 (-1025119439235301888053115983/264019250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2153860946816647104811871674256682941938889899315229643910065690484192650954525320148600327975918105963135300490614890463160677811135850367750349894011444821155912849211039497933088686177704747794430870224166578786224241388626223990914370013118593 (-46990334892924846874675473/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786095232305445012476437680412837440387600853032803507471152467938657290090323546534622245876706608187789850942573375734948318780320325382576386709659316296267834535803452907766300448972081244792650458926438108378182131453537985590992348879393035 (-417520932395722021754287479/105607700000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1939115666626691914885782829916421961109747688753158927532733048662707263973444430905349178213573650018169640443205723859997001716277593005934668139545545146671926211849830135671609521024876734258757764497627170032964570077219360545596321439015178 (-1035318614058062354088783147/264019250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1541518766264805417174468566766331523941083650833416422173186058653791059868916882149925371432224457302680616278158889802517837570994902550405296742952766884332957987018762757690970856730840231187874113473741381595816469323594857302508922849763601 (-334435161657653330965533/85250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1193941168716293948299467089673247437780457392848812785703843979613982066027627929763308654492606153584201827985497295562068780600764198838297814815110109354403178404208260312444109521420790467747104207993963091790267892024322989052293470393274642 (-2063607570459017733813131649/528038500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1312946290224087436009144599742486520469307351863690558513112481186761031900837609271146391642432048151370693271965538874113537988604755844448270559617196834519831468047102041074693049076668617074239353649907394686253514417103846591105038040518785 (-1001586818751956978352844797/264019250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2408084961817477270220782336475546570617246678449971541609686453779459408226047983000328667052387052076363078904336649291141438421497028505694955652187644231689560787153693261061300745262040320208329351887826538028640224954856926473078480281481345 (-414884965766414898778484499/105607700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1912204706440569521100913344837326471493780425812955386703968037733288703726955725867581530719669861249465102849179481961089133181962821970443577200654621661904064114238432742739785258334409776147361247334588258637233813791912606296138057731076225 (-2056053219243052353402913281/528038500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1948715445514734684794086001356516928713727985868343292859888523611329649196786377997581113024370718841129114362504682588109564069062761623196579183704711971101610546499773667253296462734225351098015177768839473706308955112338921567708423955746945 (-507098625342428268254823999/132009625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2294869630357276766327260142840752481391222015775030434758059052228739193961987868246601213233494026294600926338830861932725455709551577106380509893853668578629593946223797841586487321715975300860991048989787397527244725099911947348956576511140113 (-129249419295628141543347753/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1756637559450727134241309197804355422622033661210181110904165603358959000741158661038437793720918136062292542349231565639307320620540439752585016015428889531894940528004886280070311227243241365036120377775304464807343384047469648522295280770752786 (-1031725329039012782000500089/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 478677169562628409235164289137150190952603165944897055423820709497542997364098129889958390544396179128608068907824135043531583868021789009554268353178825653060383860853596165792003253950418785023446949624147638290212060323349820934540284743962891 (-1034334519408373691588786847/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 350452111567084241919945177092076144192812001313246558667410596108847572959152247763476693495869837750356704382421644481142796633793251286496755623650732852656579123337248935530999901707753207695044252156212125421504861180127829622598138084376705 (-203331593426561863040429529/52803850000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (102201/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤691) (j : Fin n) :
    Fin 691 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough691 : ∀ j : Fin 51,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h691 : j.val<691
  · let offset : Fin 51 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough691 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3425635503065543405333040337480293970547187726787177353684985900809672571924814221699937082737123068689760581218870901537905711099524467927765899488655665842501870618562613832434449450989871131668950460328057252140104778353442350083593151329722624 (-94699735682946984271954371/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421415665759854154494725260685123921121399422828580193990675603855852668309786632026635363396573487377852204527348108669335404092640165460547071007095452274665972321751341014788282292099670290437786043248486820557036170707058661874198683584684288 (-94583079740881141724351457/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425554340827368693749635153256382578292441805350873571499657850571378046603117868419278857337740902889880842294170871186003173978889298674410602627146927704689881240805859284813305678340042809671225371029011443958306369131280408029078440242176256 (-23674372986316097688221079/6000437500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3425620994924765616867773125594808067024072184974984950443654133677365372872617383321454948843102043053865871091923923759022864172140831554321295850170514962588013002325275373643119809477291537695681453414786777928154598354209577241804552523706496 (-94699333660053422312657859/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421403215326655260891461131798115658713366893096479942392493346331512471322329464946440171285116973753267680281134047635507738781878244035272534529164706783943062410644521989978134899766495502709043771430901035596370442675130354596029686647939200 (-94582736013136554623132859/24001750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425529570195627800222983991793306412955559481357040333428015918749247774315108983049181534624631297836072767543069155234030307930936373122464822529848864193073961355693850704027218265665936567326972681790060274538310177561613592361832894693589120 (-94696805035707288189251457/24001750000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3406522655524017555763644109114641787935897649077867181974988797036561105257698260546863095271420128678514769604485105931856196485347892904554434418926841244729327698474665516026774367774656440667649556213796124548573186295285761213499365749022978 (-94171370933086874464204371/24001750000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3429333542194928591055774165374350451760371720426891095101343454722821411356438640868252126905266742406801281984330099866412988637118883793351654506331855115348580361687692124366194349521916706097182093788425564750222768915704150924896847330926850 (-948019644517242388881/240017500000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3425390271206615483265368554564533870185780529151198358045826904484566581583020055254964394114172378302105744878571040581109269951024760143190490791466710694183345668816564038874188998440988453422626958084963498432455483637961888831813556795891842 (-47346477446558807738651457/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3418960716430504975842787669445673051177559339700997928028186074129045137199555892032267295512268932076989354072560671840579960625127718586828236446131588309421840492101007255315917817797834457237684933588740733658280001113576929515531357578776706 (-23628803373441723486183579/6000437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420799733973548232224956369763848699665027310520142867853864806786266344208773918770858274082202639444793795408769999425647317265619101004260115040746784622490249813501679945536597094000422236960764135539901340328583815127482416490169647201226882 (-94566051297709968933632859/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3415725140567744215175380255049881786675078791298634247050296654647995759625668856076519997807772053461465048911641711375192626706434166693037523670217785145728900852037334077823284690075339052137464635492867228600478690317997678495586838229667970 (-47212885003233303433571799/12000875000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3393122837723311551567790302352384390881974314550933799811067722394258014579743014194479183209603399889312063813091610499688750859986591635497145059614649054386952333992153315183341491626500560278440374047862483420420525211634462139431349437350018 (-93800939236170058943201457/24001750000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3415885068726408008464791641659296055072734805829842917179024574877303505007247293290888199764466633168170547915257326495838675039710830897864167024910882273772674837620543487573404442293502639854859640033109833314758045265399158317169096570916994 (-94430189768039903351614461/24001750000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3428163175427301037352544438939596354883781360858814618604991512160116957789463841042701803811475939871878374257562014107769225951067482807306203940840851338588969607654036808236918870585529696525663249832371533601698142475644622476819138227593476 (-4738480685123582140790601/1200087500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3427552322792614278020567364934527050519497986313239568908086140815172832203725730383662787299798844065030167245300878188444448426916975943197640062311740587255467487463736897158622458664567165736823064239957016430673968598189466419116037929820420 (-94752723946566035434961547/24001750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3385026670042952106781948671865691740971649599372868824686746852377224291543456418308730838429312184869160072541472415207506611649778861541928041174253660469697045234702789709282022976794323079986790724848548499856691639852686818659179171491254401 (-93577126894488792394451457/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248665019529548802589763845207947718784450937275669608594166404221389072157830675066900084158305616941546609572585384156762283399942526718052699060344413630228529437768648953019944502231669269159005207422596399704871659819968060699194013389439105 (-67286916517586073520862787/17033500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 691 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3349036739361699016990505138513998277613503188093765744363487018522087014441604268984577469140683106016384514173847001370894323627424762911153628639751738684655872566329392324442932699043844294662145714037599604000245936975978647532394449260396674 (-92582205507435566211025473/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337878676757009685676282428924904139056036214603280815606848596013383057896542490701869945411437495113473994655494810723799033689253290141783894130775672564480485359670945152330832066167960808480382610752475535141126655106956051636007402048647297 (-4613687385796912207576851/1200087500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3364822221654286605525516345049436546990772737400263417420492484742303445896627187827549514396888194822361206275832576585050967000730389451204972047407315238339071228909938952733754158822771925728250837041031675255163408571044285779005244336459905 (-4650929428413341340500601/1200087500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2581234438661049040927086239686653783721244514767483500250883542896496622333409250577889073394695275659209630275909039741110680781581165833670786122173921143294240507374790922794844147513350137229197377883638963995568346385203486853194213309845633 (-2073847438553484447965439777/528038500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3401733927190091875906938262084193349775048636094729748019380741475510860452151931427926141328132542431764253161964609687410795390564030131480720112876733316371195660864352776846555769531289803054484210503388172841432872663022265116709503857975556 (-94038988060709724126145629/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273835758183346580327503844453352858280401252154992610368702194863043808949767129563381696779503811808659544582339386260602514932323153954132068524781438697512380496464279599541025797182105345292647935374379728789579388872455409158838754820575361 (-37086861310720661541714573/9600700000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351744448113144282025151730466641016574738751737795906000616136461755632834360059263198841186048338903072298025523192417923604457204014814528364204074363907946672893614211061264876345977177621212769263810484153724060659978550175791831069229179140 (-4632852917653063769915601/1200087500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3407915306804028034523192657665708576994505873419116725550449940478359238494592218261713509488495815125278192721401685665092687437044790947334036404760119679803399690018299981109896583802279774347885639297570210487130341317636643956688499864277252 (-188419742144961168349960173/48003500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3116749137404611628874718081060545528542110502278945426660860350414910593565375704049412135860087105118796361106231609029982687552747688443209232606155279968537073284692735822402186529259110725775919879071888706269912790133944932908688277700047108 (-189732944666853830082608307/48003500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1885711851596934038923034512568747910981723814620010657776834432967297465875581002994458753048138690542619757770072738277924624453377421989287406361439566632961757172542665025033752420320208619892694000025387193447019491697473897967790987591024769 (-189758154383683536301790397/48003500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 691 29 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 691 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3390975242184228418263025267786288914933795952018318710656665098237109964133005026898313868370915696972994764294966772064420045791116004227153266440828803639419650789442926605575636972761724311395659058979873134897641191199543583355852521451151620 (-3749662875383005739142747/960070000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307007749499561023236328814448980696298828601378873468949922685506848161837242191449231202799079894809147839588142497002049709222500169930956973167075718173691490580382068790124331135575005995130178830643303894901235465216395798320438359726407809 (-3656813559525045620754747/960070000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340746417854844424570274820872788732119342465706265379183115571089093850922949196087110607042196835251616603894396937019559373030200216677743137321848294140029521198541773365211961379002106586101729759399821172696648580359822826063011245753512065 (-11544127921817728029206001/3000218750000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3301017919018981611470352583327032852544303552735048075323043245433453684940736783097010733818608128369611554559344732722783792092724363163926700043544186079894313047574208646502998202682746623169043107978503376338304891651142705437074878017691908 (-1043254321998241068371512107/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107832751855145684040961007817325464930118901315088168896812031392962795414683148837533582724988712379398390593045504691580551504658353895747013334520829670420651444487117928941424200590249847579836369510496591744989898043616353498579827038228609 (-2070155284266089204784254799/528038500000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 691 29 4 :=
  .split 2 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3424443022453175995939870174397321892012455203218748342120824647303381647384715758864791142219121046510870127913006107050132044058437770324428000406748753190749593680566235201592899032018944068877217562387296749589906404086114367243955214896718085 (-94666771961136094930473567/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338449469211236870311334399879010763473200657538747663095617660925126394231411533418634212517962384152283285961148505951031160386121791459170680952570515233634421619030909719814554609402384782424822521959469577178492798536896295077177754111828229 (-92289528227765938494812493/24001750000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3415799191993653358388086135662920340331674922916842518942678584222510660470685157297885705687426004653421510808670551442171944730137906134697656171491541590074888864712465491360977793549452321158969420971878105758602664481752315593303783704224015 (-94427817237326358202037493/24001750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367875234575016330365113628814089770578497494417624282389669539360657441337138863895722166820953623985142817494885183275680149900788965690903463174173406492107694677905349990241954032947884950477290804489977052081882961121589123221016679793385601 (-206231763979998502529932377/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1380309515328285563292859048863546120453006899106329327116596278742795646650151688318646266336002363642869361049865446235141501364911524205143330585663705319328294821255682314118580634048149906489104184495443563972900512437435683043218781847879952 (-6480632654680058711701053/1650120312500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2742184001691725457583311378015359823001909510377231097128575417647874829733487135080489955855804361850078303691314653017676040496479655759821449263728445447325331565356841204433491255898386638596328862372825831322795432867361525098047784597184773 (-517324405774825393810705203/132009625000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3421057338124881103598334869230006054478683189186190101983309268207987209077909260046874304487877510658652289629147131904163669632346208101905636393414393965548238994447732920144653806447302920116885997519793728170422460601114761847998493004001549 (-94573176533538611973724167/24001750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3199546992635730093246822599569345458106716231859568594307303122298063625646156688319856217911953434372088847553475336072608955028441278185886889744978584832285078857885339957575162990340972505515256850478360475797860781282085347633956929473245313 (-94712388189766141860507579/24001750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1902807989429553645155625631029322733961905608970138592579424536799820677195737136425837835568612914744282698288372226659229376050087778051969564014706454793939682988858473849682036161926485265175387926544430387313544850382414735095691184314478865 (-2076166321574083304768382447/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1375725489828063323385902744613246790839935848619729475531010123606926437973407552397691704890972332848343231627723837045918902093167713141736574847682422204059836317214488537088261625520569426383601077125893701317812941901174978477992536071008530 (-207233150624649291720461199/52803850000000000000000000:ℚ) true))))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3382980891958626735936490792924298557863980214855134220885059629706605169427427695765080720379522664830467900751531378937431330499606613969807324641899192842229185975111327785732448035314904925681531170705369103785417856072417205382434927569309965 (-187041144616523025740338161/48003500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3331910673604925870998933836627412320832675690340668906549780869792784472714271519998075226094881106351106496472439721433139788736750531198182327683991972665733687229704109055805791919983533999204918357830774764122846529677610801586917708339474561 (-92108765461920689547664377/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2681429820767766957842662613965759377944412440326209986855890131513276800695782114057386207763208056608639145333299965987191341712578184444089113141969431175164942206632902875492881027726392841016200132977138032085006996526500724446124051655463041 (-1038055349899318608089482263/264019250000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2721600961155475044504509871302693280406254915966960312111091488466711908059362323116722078254998041799709203970665216418351144087631657204409727206314259476418083340106143018252685487417293986729658334730640676886453147276259572765931113847841029 (-188062684587916508774631747/48003500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3394265803119129243409087380144188956602692829466712565066018935721685182559613347256471312782552143226768793776102475795976722851074644937326633338470755658936432988075671756445006559284398655413695676249922496548661881297599359264010265197166853 (-93832538885079265102264593/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2826134381542477153187222710031269532430599563298938430365284305709705177024920158600747582627214396555225324063280313496082648810747216928220483576115932547240064538877594028141830996668127526476410849977626125823468859637262603356072321211838725 (-473983461228030942411/120008750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367090570767241175650268911291033962726972266279754620364786245117588483039699004304473000928562532544967502593877941665600785370152410429170805821122047527977048652765509357899351208703268057859577075168652144858711022293362620036325899107336453 (-518440065436320784827588321/132009625000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3392093567182961738212318930395624102024925468354644704279058246276665771072410327245415982351110714635908704226555283333372972835786895057531626052168457190915469512894973781280509724387613733418063590890832032858247704066437578933450910254485773 (-187544976384578172466388253/48003500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3071937163159344905167072185360756981021169172753179718676515848997708811676105626813213065841975448188230900685331223575524720632072863002637178359325166263726457378009122972190601851064795326468733460416818776912850839105265122048381808968724746 (-94049152292282854282809057/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392537834993933462833375302863581644541686582979372854986142905836417371118984971316277703482464424664418645920717548506603876599699992188138796698951277871900676412710758310396911403079636818277067569970992242567631175522859571498698813169725707 (-47151022739000204655916719/12000875000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3330702486692936486735484998309135035130533730181427950705723035826781021492175404563355295057136578136702477246140315501927284324392772233986950649441067573378042834149158824312775251763025329683020791923451265794472268200507460453378315249230093 (-46037683188062968904717751/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420895039695462516104118902538872914658236299908321897078393087922276794291773162997099379388664872670956555180863041966476952635354414573857908334220972777706331029939205961428517942803061837248887950587737453072475568941431793518647197371379981 (-94568687176016013960804309/24001750000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree34 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3393057538066346133314873275849300295278611632013344826527473708074293079190426120328729882826415302730787825909033177395674227562700536188599411574128269783785593029738641868328568668291538031279682810023152592100959586985626352257853054276534403 (-93799135646381700843281319/24001750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3390151794495630643030071413137792671062789440746984475605299616714912669860571927237996633612281039396784428710347940739227901970672649002598698507892640944501929163029180249010876675632874915675674964357173881232945627985205276193722999550906499 (-93718808167040534886025473/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328211696786010898595888491008993793064017316537688540334020386496573674623151983620314095959065417085860752877285084655964027078534324129692525579127990750122086534103051344299379787470579219598353632627071514984581199267903975163571444417483028 (-416710118696349975337629471/105607700000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 691 29 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2802085666551668472067742711618757615607346785065650188978130368362712385236419352239253166474766451528703158765062787481773187975191317182492464097574379485517203379244274086434454384579238107087993073795545766193733248178431923217685376175038741 (-47219940800496341672794299/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2017620414534153599378427787445265687768263889682232258931788245918163817248023781877841939306987030170910674670248595182161427303935273067859860188293009485240806945447391784022236101415144735021540863405962784806478185849897317139460616458723606 (-2080045257675127871782550907/528038500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2321409239442736680095426804717707681224381595932375445770932679136365946435800090632505434226399229319705440657252214289247898931446299389588405920004995091760701771333449821605966012784505092785763812165628824256682710690808861144553583982797077 (-1040216718287923559741693691/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1376711913166295549692259458021043318489743284377759894923414086376412838942796328063227037113732325705689366852020594817800576401125622514001752013112241537865379938239875440115270219008173986907393547524470624792995549049006254041087697786388758 (-2083814040369644477359461141/528038500000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2818018261912681686501612740766289869542807036503728311910927766736651343353422143517900272647772567368521425295154634434556322038068280283787523769291444774170174392417585961145032083882057627913282935569199020801463996394182953351576074387845399 (-2070372070717851905100666243/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1918351391541910120296559304754706924692048761704120569622190182770590158109201099119167422356857911878727631678570550711773050677104618644004081181575543395639504878682498938077737821530925186090136141070771402168107353571969591801246681351942423 (-109292546682695704076006319/27791500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2327898858442606144491530784903384412761460630672479795876856143989496226146219641476922074102636712562742473219835567131746920692557785957010004374805819264745175837502582403308177283741763359591647885258065363353837259273099749546387339860893975 (-94805349137787426629981481/24001750000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1639557592688045246255770067906761292882639676673304945506304854008519869568183020189194703759393182469882329557360965564007612604527127049898708643259813493345664741258737743805910603708227341288305323815485180187795606627294493716163077242741016 (-109407253105745180181850467/27791500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1105946377642687668214451351300801885029152556382452535800881066890086188991915815975460508668858648225972173760472321990776184787296204733020531025037440121090454133743929808421946237703694617915827155973412169409597626516782473711857186577395992 (-2067510680675350575603408933/528038500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree40 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2862995634172202047631018212761790805745359407908541528056665194409653371265739375232842839056994833821282307930101499208018744669510710423507427750123773289351646764694494316141170030678381887073957380318547435828507564186189982419395972463452421 (-1043385886761202931389362423/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2309283507290407545549935548346807943734105882773684866210861996628360824468848620856286253875384257229398016005646854850075386064518269422064162409430468647986052617171123267145906015304816715718771361857039408113796415997945756828798122358595845 (-521164457153000564932105203/132009625000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 3013158381511126351236904158921941582351185030594879457992783030165569786284889394814557434573241109809173389042278242396062577725467668750114771106399766627983183336745106271079524847746135623730573863937143035682051588423998381262785601502855429 (-189512589321898801419942813/48003500000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2591858226609303110100526605765954528000089606443858443920593871742851874740061326170036770577709840257472597821654850979993695167096073103583555102411497637767004878439787945334405663461306422865985778029310102121262428466773813768121224994160911 (-11841153322727818334949297/3000218750000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2183612116494137327301148711963024027449741204880102649928046665313408248809375648355962289562265320289895061068109277914630007875640881213487560444452596385635740885891449566491593693387482682530334986221253351223027548314653246912334473460306191 (-2082663231702972398114310663/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036405904242115635739066686897467661960209171785163908906403979871636246194951439378832974797261274913126393996314781659560795807442292517106261394636542231650954042091126309758030156789082001102985787978936866573916214577440236457538157276983567 (-260584114556869339865748081/66004812500000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 691 29 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1655967628301225957432132070520808080785567951683705588602337562032160614122115778433997095674082113326224569127353589803881641205739008417860453942588110256383272591618781364548470174905273012047243296534067531286568325236935161477932159488844048 (-1043849038505559175279382469/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2156076003908000672511471752127188598650242876785663671874180687709160482224054870750886219937541687265355176549192167576418668569349141726822567295409673275045737577916091680990998648457919248813091785247551582512430283327117472796037126921130256 (-1035827643893376142964121543/264019250000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 691 29 4 :=
  .leaf (decodeClippedLeaf 16 2441937116652776908725116805628476832243663470648590268811644748838437166655107915354073918087976588906054795196748450136096746331992889290944724669747386523606490905997237220597208361397252998450835600843358510865865070563758589400037275998478597 (-93982235678727861605626419/24001750000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 691 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2387044563213152759729705714097351037612310256676397448039611904079773314508830148744659658803627237353598171962886807130154346902377937884938149159082069726728964081077514580729033084920209985778721123392484925724758714649700877616868362201522307 (-130029984283825107617322243/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1868820598926537334327198475127373344314300926632391802806882362032280205399735539188155702807308912747693911478664312963028302536827603134774018973427667612523940028329622180470595517510778195995892344639418951424577973926536087073224250234667283 (-417370398230980205983320387/105607700000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2559393122963768809959139038444442410244075015691260549532812724090065207122252420016288756909982678065088980415421758687585151846732269165202486777737605618825229207849567494087551082181015757887438346635031904386736908969741817071823731229966615 (-207389577735167592888571419/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1505395292966375068356269894329804375954942053470722990400595925348826557230720882308374723851660764432928079664699967581403447054790376359741667402338220699493148988861884000455101689798289157207882225996560264976901126508999395486903853621219608 (-1042279350325647690774703851/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1242450140213691036150481042385787414691536639624562813888459678389434231953475051545557487882813512257849854207004630561985272065683771804692824168678399149133320152261679137647006161267388167171300402052377006812869755768041509335200703644295444 (-1018207083807415338782082207/264019250000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree48 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3407074511859132259823953369152962643187928724100908653339836003060468116992989193524003213341316797418857674391882832577528978264008990631402883814445294200920816593307903961545526239052979042660785472952842836163515377584887082077304078919758107 (-94186628183641004807478843/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2011241911743545412487023810623156476935356056548648670779499063522833721504831228024097445231637926342148259857174132515360932971375546527117715142966246433025298051892928810356981652071280690023514306592875822713848773927357983653386078110490753 (-186876063211310018351245677/48003500000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3409624871098120142177957848507955476025346045998230672325852572785885303225563425062291576072128528314297470802213133755529445168472831893856838629226942723753867455832837662377749773943839037560790889260627205046679735235163486190107303096660097 (-23564282544803951551743981/6000437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2387061858375587542967060195938375326080017171108019167913798092847101441090421635265958119155706363461865550594884826288446501927554411182055497648876681867930006149169864180021873922618644009763016661606663498330159291742298658511147935237521691 (-1031748869941809228684892689/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825472384083943946249078843367834241085637302767638284097357281714043289656687818542186657724979775183124086369204053516661613041347043211360897979339328640491371111470755898557153539190974117489577600426841418221687582057260784355352928563654785 (-511746867597797725360007463/132009625000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1842173337873690000849174652253747604229486624970766825609912730783289159930658700850160724707587217679004727981376126280184724314114571779998710825938580153508850791375691824176597469417315784263444108090144344978178618210909776656175039637799185 (-93999440916753417751511169/24001750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1844412201860323726822735927724745181188577588199236340661306709789248735367347587102048936049280235074460339368425654972455087127033888221075430414434273859102918017644516942665580367308507922321358265340660807863581528705966184273705653218705682 (-46998634974784179755231103/12000875000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1861482865794054787201592839304316718753486734320019908173911475370233298107207430230487809431021070980381861555222033074453594882142308624170036359510231458306132496991483893836343658877736268878696952450450242799129459728550884062446342623060241 (-2083319152841119942666988379/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 932765331918284640624066335073015574522386835544428647202741487562643493545547759315067449488360783498496712692784142098367151132815099761655293111168024039667346934183043267216551894347431601997688315474324588557496961524920192160926937636790546 (-1043800657190725917588857949/264019250000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2200558171908154092198105534870793530030629185418917297414977926838640469539335727702191784271572630319544291180501278383461831635240483058475085369525445355231141780607473539196379757130617297007080980067290562089710326315793192595426804786544923 (-6850889923600904594240991/1736968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554443488037168274353808890202692722516159230360074435230778467160654078581952538314534760337842374063002206999039097639803244980357179009143499300291313199372642938702255627465529109211045986803711583004051401123959057725524066137070261319684379 (-1039113163230888728303341701/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 936325739062265875721569079355954507043649938276689506781193194904679450037874034560247042698916290208708932813142294807629183670631258769847123460500490261366200223650437406793684069366269164600720174075568825343154902087435582747796672187740289 (-16202134393076539293095289/4125300781250000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 994357755187864553886381108310956506861320062482827810484727582658520292662340032055735878995919585149077008782059848768834524195387971849134892969144941898305573943001899753733246499399235543083772571429305649288516578989713039697417970595586321 (-2081954472541683842754359679/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856662006896189379962906032907626062090234898458464003995594268632323328830394886129806011901155649639816254394497207120465901242049161243860104222084988963637922280340361370384088958366380209817573583207438966419154678420028839478594514352148754 (-188097892641063627386480307/48003500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 850364457968305053458312263334323028524285141021343485502123469351038323511611508210450791606828868894527896344415881764276002861662993392218467371631081363307848847045568356004125960120613485910673341780419044597405724257049976225845910607880465 (-1043198820483402692934808251/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 814335196420670648099490567855831489990134113855274434504633202688346319140393985918031751917566263442970884001622743780611868559615284783937838454492945252430132008213272968855944037194617514404954018312509067279324610362705965847332144482750738 (-2078962448214301652926432539/528038500000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree65 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2870228840969062802542723813477982375086597716082050017614807122566567116316114080171295102807609540782162243452012112857656365499674375161842963871843289604228877116303844220000066352446781799274714445835710543789156373454359819953323340023025930 (-47170475911001952668529693/12000875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2733304576737885051256428698913441450805438556026320220461535148688212684551273073073510618242476680605162269106640934317007123019346934230353024336494595570692805708284159584376788078541906595840042123860639692080716412247410444964658289051468059 (-1034375972932612936458505203/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312935964289880164672984867073831855007317647668231844521536738139414955591466700575863445561360525405742202838954591271291187410000879049576140914735085920125679965880530284878076453606454683303504188707974560177539179691179866304708554185613441 (-1026645777303290617615841019/264019250000000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2649181870389134161381537689866757902658528957932282997548312083597208800193906899638645780959821524370843841807052117524170582432772834640884285604770059567555961286756282119466952374201490624332323259462223474043947005964335570854282189906022667 (-37331532126147427070723133/9600700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2200327552377729038668955669063199125353652249366338090786341669946314363718654499891865537012698984994914504552574047812437461400525515905259815412085167776790971977505218460297413342829331085430162225915635710372284542367808271425407460383244561 (-2065587332330880774476301843/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2128759440906453333816664882761763813746156253094669345565359032224399840618188604361465976234546039246454646193820126684504170965538422681021650348132673382788973932118649157473241519829259125439556836495344062100239421563990420014038837624492306 (-258621080827229819827108113/66004812500000000000000000:ℚ) true)))

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 691 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2255401444553610029504852011518370720919527100836988060877103495112392360633943762537488689385387321861753057303760029375764186371547048858242008972124983417611495694618052534431572856838426056164728324659937841236281407750458649564929686934507803 (-37803879026964827676656583/9600700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1368854283283500250362547017249580440789985577316119329742285115437705721050218365743162811173105212061504134567376483955752337419421372066989934710186334216192954020068874570215405033943435810635564115905533698007384669283669877183319221654888578 (-46275839420803476266614719/12000875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1463897660504357351609795644425259746505448310840887081546199952385003951602459193661702411783670425438171332643781027837610332261285516489112247467306036859807372363154877051646709752625516738334492029451191190335030734276769473841163085553914123 (-93790045006483780254625383/24001750000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 691 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2623958464840088876878463360905370841039617913106911704437933691745266258230129682954613753775622610687597562883194251356337973216458522571853666804628538950436430484682379412893837222543491481953745122555265159955850496414516281567419001804718363 (-2064108917336781698606986329/528038500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1871606057768147132110811413092093408650048367022167759459026866160500115566155244853028015811878156938967697886454307833391675151122700167201624154309550251330044944290998909535238822059118918388834531862545865383001485906520788806456261310230811 (-1033365481454989374873889527/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1534910816055684530322823418139320708081785069270683268014615588129475527164937235112616415110942560829063055247304408439504991159035451597872053493052507129067134569469525385287576474215729537703478242816199347729527980633264787567070958280220801 (-516926806908533180627802729/132009625000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 691 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1840815875997971002665390907469202875597730542190062436115653154400782175595299664859428940484336941512973626594060604137805037547263505342316543951357639227850120092294564602235425621514000452307549832885641907092790243995664558347781619173318923 (-1042913279290041706822428999/264019250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1030153558089554297564266370395456118524179445176997304464827809870590691065582369232203367332890258128659543643965169620288392284850875600420378277750114234059134319433425057441319473022379419619297085257623454486951095235051099287038212087075083 (-207340891134696740389474509/52803850000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree73 packedTree76

private theorem packedTree77OK : packedTree77.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree69 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2755660163048301072613943614824189483676836472891955118505058437186970274630404769058515804206777581067436684345411065713530663124686127444246403686133446898840639917377512479924468912043538988273110278173380605588095430306503338895781989394464897 (-208643631316251599121646581/52803850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324233299836650390107205394471610647079726730045874553123056515313717382267494020661423517467209615909428241111037392244351677289845032077745136560874819497807216133834141210650877660309711387539389929380116087097209813115759466849452019352199434 (-16075538368009736922390171/4125300781250000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2291515827472989386137800070192236969561578735429555827693533791989261727392326694587007665046601789523043098296103179715654907608162405161710133104690143625965866884128475241888228123190757978758836595052400629505247217725879592626976167543480449 (-129762307500452452871735397/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1652095960327271820228394910968304090698672744284737065127631691037831515229732362130615250046567529314524264962480493541681608277198674699387886615850774358537176090986391962652919860699089120051864280577558866331137861684464165881549727469191442 (-415153298027473237750298379/105607700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2055536932541744460236257039426848168081245332855971423212512445101837740203505142360692762497195351724510963843099977508794294027581325021712661229724598215624457310838465290304478896045193712946679146772676273900099808865321259493752370694852737 (-1025119439235301888053115983/264019250000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 691 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2153860946816647104811871674256682941938889899315229643910065690484192650954525320148600327975918105963135300490614890463160677811135850367750349894011444821155912849211039497933088686177704747794430870224166578786224241388626223990914370013118593 (-46990334892924846874675473/12000875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786095232305445012476437680412837440387600853032803507471152467938657290090323546534622245876706608187789850942573375734948318780320325382576386709659316296267834535803452907766300448972081244792650458926438108378182131453537985590992348879393035 (-417520932395722021754287479/105607700000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 691 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1939115666626691914885782829916421961109747688753158927532733048662707263973444430905349178213573650018169640443205723859997001716277593005934668139545545146671926211849830135671609521024876734258757764497627170032964570077219360545596321439015178 (-1035318614058062354088783147/264019250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1541518766264805417174468566766331523941083650833416422173186058653791059868916882149925371432224457302680616278158889802517837570994902550405296742952766884332957987018762757690970856730840231187874113473741381595816469323594857302508922849763601 (-334435161657653330965533/85250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1193941168716293948299467089673247437780457392848812785703843979613982066027627929763308654492606153584201827985497295562068780600764198838297814815110109354403178404208260312444109521420790467747104207993963091790267892024322989052293470393274642 (-2063607570459017733813131649/528038500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1312946290224087436009144599742486520469307351863690558513112481186761031900837609271146391642432048151370693271965538874113537988604755844448270559617196834519831468047102041074693049076668617074239353649907394686253514417103846591105038040518785 (-1001586818751956978352844797/264019250000000000000000000:ℚ) true)))

private theorem packedTree85OK : packedTree85.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2408084961817477270220782336475546570617246678449971541609686453779459408226047983000328667052387052076363078904336649291141438421497028505694955652187644231689560787153693261061300745262040320208329351887826538028640224954856926473078480281481345 (-414884965766414898778484499/105607700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1912204706440569521100913344837326471493780425812955386703968037733288703726955725867581530719669861249465102849179481961089133181962821970443577200654621661904064114238432742739785258334409776147361247334588258637233813791912606296138057731076225 (-2056053219243052353402913281/528038500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1948715445514734684794086001356516928713727985868343292859888523611329649196786377997581113024370718841129114362504682588109564069062761623196579183704711971101610546499773667253296462734225351098015177768839473706308955112338921567708423955746945 (-507098625342428268254823999/132009625000000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 691 29 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2294869630357276766327260142840752481391222015775030434758059052228739193961987868246601213233494026294600926338830861932725455709551577106380509893853668578629593946223797841586487321715975300860991048989787397527244725099911947348956576511140113 (-129249419295628141543347753/33002406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1756637559450727134241309197804355422622033661210181110904165603358959000741158661038437793720918136062292542349231565639307320620540439752585016015428889531894940528004886280070311227243241365036120377775304464807343384047469648522295280770752786 (-1031725329039012782000500089/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 478677169562628409235164289137150190952603165944897055423820709497542997364098129889958390544396179128608068907824135043531583868021789009554268353178825653060383860853596165792003253950418785023446949624147638290212060323349820934540284743962891 (-1034334519408373691588786847/264019250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 350452111567084241919945177092076144192812001313246558667410596108847572959152247763476693495869837750356704382421644481142796633793251286496755623650732852656579123337248935530999901707753207695044252156212125421504861180127829622598138084376705 (-203331593426561863040429529/52803850000000000000000000:ℚ) true))

private theorem packedTree87OK : packedTree87.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree86 packedTree87

private theorem packedTree88OK : packedTree88.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 691 29 4 :=
  .split 1 true packedTree85 packedTree88

private theorem packedTree89OK : packedTree89.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 691 29 4 :=
  .split 1 false packedTree84 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 691 29 4 :=
  .split 2 true packedTree79 packedTree90

private theorem packedTree91OK : packedTree91.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 691 29 4 :=
  .split 0 true packedTree60 packedTree91

private theorem packedTree92OK : packedTree92.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 691 29 4 :=
  .split 2 false packedTree39 packedTree92

private theorem packedTree93OK : packedTree93.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 691 29 4 :=
  .split 0 false packedTree26 packedTree93

private theorem packedTree94OK : packedTree94.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree93OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree94 from rfl]
  exact packedTree94OK

private theorem numeric310Signed330TailsG0S16Grouped4Support16 (p : ℝ) (hL : (102201/32000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(102201/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (102201/32000:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S16Grouped4Support16 (p K : ℝ) (hL : (102201/32000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1227102615813/528038500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((11126713383/9600700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2484763396349/2000000000000 : ℝ) := by
    change (1:ℝ)+(((484763396349/2000000000000:ℚ):ℚ):ℝ)=(2484763396349/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14105572320379/10000000000000 : ℝ) := by
    change (1:ℝ)+(((484763396349/2000000000000:ℚ):ℚ):ℝ)+(((840877669317/5000000000000:ℚ):ℚ):ℝ)=(14105572320379/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (102201/32000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2484763396349/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(102201/32000:ℚ)) ⟨2484763396349, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105572320379/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(102201/32000:ℚ)) ⟨14105572320379, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S16Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (102201/32000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((11126713383/9600700000:ℚ):ℝ) ((1227102615813/528038500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S16Grouped4Support16

#print axioms solution
