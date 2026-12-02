-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1S4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:32:25.439774+00:00
-- url     : https://prove2.me/submissions/bec74bba-ae32-489a-88e1-98d6c1d8dd36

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

private def supportWords : Array ℕ := #[1017728822963359351804092582306676878698381368196271052942388269479045207813391357363299824725447202563590284127766899046783791920594702608297455843543950494945560836837400726158683642748159248036278046869098426504806221696706011353840721679414688729229333732806827069049258001148270773926814078940575988225441307312275512228850557374777293931830021606680007519299189156430921695485364426053778881864631691647573720,
  807812229646083646195050329964765462707436014827775918826627663034482444363536302439172605974148604558205383983017525557463396809091661912030149919713748984062080078624234125556784162066135004516001689108868462616740769733479292478885920011677791014661557585547290347156966968815709670413991199432675933747777389434014859055380048363679431022833071059887635100338050333533977584281156410165873256874700056832675318,
  422733477931042517869651034605149737593548948714442209495610420950208471314333665621203861834284066692554204475279595996548578422504714468736470410829597337983440191625469419451106315191737749582299510873592599238818529978897149244058916424122654090996155946375836879649316906250544669735307938436433956350399402959440457571480022890750555142706287878092916920751962171402556260933035984982768860134167056080002024,
  1055781219090014850395116588245539459487579342986042393740967222206455343166794062933299882091283009877634724337563369582120334211839851420096567445093687463854845870753579554635661707638780333537781042269908138258529090086857062205404003830878498499515445586062593231675104369118240838039373429211023795996960097653903654366918175713524966150612142604629212754090205929567523771660330790368535569963253196382781867,
  913788240908578799748587373053467106188880272512773378613279125200394386954113223151798031787182935104212623586764901967088670289607439091696332191446948798253199043184626951327438241840088410636637039390560486421516565500158382949676459499430440108927786156242956063378351404659570062273787153407900116340087504173267691382222733788235898488361987341609654253753794491595981396747696502321556667366535665204743156,
  458718720403598731888985924542453871439892593090601885267360986270183222152766819202884997691146512208460037032763309621077403879178323847380811368055455329099808494376212499113598697107912699398119168273453134939333798641974387667544583239904822313582100094086904196008953045450489698016142876445570692201673387022717918174805115502684785787281105895486720916045878075312744660937001018486724944591148263712010464,
  739701038918914735651008348180713177568690838361217244283809959067580937303007383708149949563024255569066218119434110815335369517513137685641220815187600078834648881962197056584314692840951627864406215543272171620846032588140167942258372539674481997299707022424234988527288754609323485685523805381287829192810101527797351680363467605581840042259419955018310012086249592919204973564996546233639474825829602273093560,
  1010613410636617469728208914721212378564257010850013373933627443204327451834488296302166179216128749273095693640267583840272159392265256518709973232909105989146929836566132279180851311653050070582719629278545782922552901951749508833748530226266498308462152008061575053794016045797653323218317017792140520888945203832329829148141109355516748457030404043843171014351589858160186836631766156168041760622592711610284246,
  929517308209998617445321642082624885215378000418234630252990438644715380214416221026476261325498516447856596312417016843703502013749223431097373028985282460450790233510943181389967901837854818222039326441871022262611324107459104140888292422913434596426825382257984606210212584269581454510523799056686051729107444654086418955964622553536905272980124209241678900281386180530708547087547963652737994510919011481762383,
  1006501337989551035245313953323817391480132575213535796926405065154096108087104036028484501539993042674898251989803388505608345678772488017200476727344336624811061225579887769404562774990141905968425385245365555286294973099583391487316353881713673861424971897070157890996631926579962941597561205500953388707697701111011939675329001022086146283445929288836400040453590782440352702467856611081337300330023264125102781,
  759271669749373801908522093420697033382616471071581769806024609599948407555592318833451041808802798719466139540594312680603811981782617507907801015023796737943094257210321090815236610559479213200462731141070219581140819177099347118997340608570742703514236578252153514134398662126505942184695716565518874882811688752083573641366664042805839928961025843913775460040704390088741405731725132595369982536966279997996715,
  1107585713820198379051717849215471189268778911950025311309290536548844300591368600567296104598313360172167432287207899745854686884140066938968926866213505727720606267962375668525903183324372365219022198187633952225156297888028284813913711716949798195179202311837501533707181086777831031596403100605138645565053310590775382226603334469707024237011145473229201226689880916706748231447263461872326218880308763015391183,
  1183226098140695352878863673251467248491038744969467372332425309794707285228916810655933450611586542909624274585626741370108444353225861420796573693424050814167394583038442022907307683526011882756460980982335992167559527104511791893770375385456613865265838507072605425815397908343354508738687183404572933796752313461951438899816832687007887505748392085245686172606820862772168487430743599555336244115004121075511091,
  613639176671709360267173255736591266711055636787805153844414399655021098809323584063613037442892012363950320330587778156290208680033754654758191259654535097332056229841853557705744280879044673721208140096091028280253599022084606919522325884413181360926680528089731961807784856935095866275900868399760526474983127264821462235604445694715782986206852894639683526531777551520030234569236268542329328402585190705533114,
  794537686454234830580545149321688192057718581035813918319448270541234921058601055246865309238445909237234091558012050470277563622181545738854183786984938382715338809095729331301601839472291142280282358160854901895494212959892511835590082854056851445182801003379824710282802961341959693055424750651409816114473733258261074846270115199273213013971690284934927195941330592688468737899567913412638746111276296408522036,
  997006891080242640794160111473430523929652773609159406243316081737785129216254340411923663534034063882561640773358049289351888491462325419260504053663572402978038875360817412522846290362423771301089147501262590056134889523328086240288669442177495705927005788883051038806098477241080384205599427809069885742371568735993743799094812663622323836241996997976360106441252292930052954497461461282639928027770195683761611,
  546661338057972853994870751806268447374810516405836821197256641435610652591701844825860353633465631577681182516756577587594953266419877183052482523864707299686244898235118780108926221183224221857448905778130113441655786396656649539708754983926871413684061801630147707538587358379866999823716910333221908581969149823567708606330208034794537567527061814664951854259090383825848606349292981007822595653898856963988276,
  592246922021469555823707330698639555620152723883475014818393173018141915939182660648604992424640664765271992530776142196873813994841573694047840275153000403329017077018223536799357653988829653988935359131282107677711832603065670119698077976852805811698172281793070333509118456340008031007292390294314035839925828532360602549295495287606347663238354763862395906578545277540876642712678253558931481232831326247713775,
  983745514148925741040556261272020226459795674459796495975242290602709018380144732205255299231691972752082477561861789114781969513025368045741358452215539789085053528320447746061451855250651602104878265915111935751910248418556812034374429067203068911835955483455562771064243954804091097659741280863759016800148868954090948486636866138750622271443099888815061183489608195436870667416757263442392019115306822695473525,
  590606913000956319336684990923817188718757885658828730009541866604412079029407092005107634755100710612476020227154995452252567227751363153130135609633139923349342665130976473837246421197114186781285328903838579944747218963107974099123695741114774043601749103440230009604686933754775120116469182423815098758842934199858969098924869624098417478791864301277446594705811192076745540516087719969199894620943056571985363,
  575458241116348389345066030760693651254486300527482247744100743732325475559101979306897448781899397035578346241273461059833377954643853263280220152082883612576680738145356997928330323659500682649105291387614308487819328598045823421502544786796374396988999339549948494824839103462314275877310452183363861940957129614197557294220692268692027389165605201900527078961053311942676875848539317836535321092401328116293741,
  497795686612973115404344723730097712517759566276789981693786269900465443330546982088886179223389021555049503545017222709176286710854225094778922254226256284528430978330152251994305345840199418051165844880344253854642146205008905031070119016701391883737385035306529573483871608708834174228304815164532157906918586331806068201278319205178135729175862928450160100021042939214435772311851694523540840597623466543663188,
  984946342529074712813328282570648309028990445072987322260911027014929472438489784722531880091966338084113499781206141356355224867092482060035238254402484914897344844137778290438503898687987360350846588988436940847960115230952972098385542384739143133133375710453992933021963783481635507990531606631427046840784147467059724774448284986783851942020138421856778839088370864580541175061564957690324456923612296521269585,
  1024459336107127400240050280616414733340359674559909378766637156903167315074234773756493736758170643663884805094261664202411032732736026085940560478282260960116102384712330079651589203014275144086026853372686874931773227564180372444094774234736820690409737916124656636034443082097383812078096655017198112176023939823756564319504721073597852513509316916163973439139103861225388436385351522841871302317829659740416721,
  853185861003719796026613140100191184631482312540845272954482652656137375914199833744445109336433522873993052662268857029888340480249782872945108549091068279745000791828720368049008512845279325219156779463117471415510813850361956340522216487894585080778621978733474260976690459968732727352553459634735823490032527613353056631182902020880956523764752149471465772843294258548765355430792255811207243163591006557176189,
  562103798352969330476349200250327427603129369989756657173265786237076265017691747341109919864937572974309651783457581123604466931655931350870960565686981024965490089828180443445658065488666787106303478041481723539664759477661547950558282047092461934237000487918527750490424658326067128235718336328965198983125029162378632967843314730940346540297894997525432826984068817249071956234146703682716198307923971628852693,
  984595993562193133014235300620949543414132870492165202620232068680573412901020871235077469358585908570926539073102689531046848705655302191489577341940821419847604985719937637681433943724149271997726211602147425402788672939070129797534249244024391617868185004614844053041418182092864982412105752325137623708043636737979149407239534912792064211710355226749052042058207433638832107198620146691876622021498149340678468,
  539568841757958387418450582529643309856936492863157150200683978936227556313587198122775446662476324962346530279766322241127902298080066788124748218729406835058720129998966570376279278075232294683613188649376329248971803829281135932909047068862678595730936497393766497860057504591671427422835897313620532600289414638562942294676626724611545336482062136290371273246145563688303629863166188802455102904262596019805861,
  686361238907838265018335483080416886076712696130147212426893458720180892128996796274471138241893799482646839347613080514644508163609141023611323029443109523475456283109685576636648266447135825693671785530053842212767635640654275043445762453961841712844417445479876044262600533400452430125563006843615550304591481601055143923552789216856142820793578731433115709322768832622553957465919194222105980136999323238042449,
  460448987275865537421634535162194841211189148574785169702290764840967847391386216095257747698641261444352559722241229854092471485466522435788846754139446122427608779191017194444587554788400838428823379399982512209822005783437315362176735054825008058032546779257444506578305884837964986004291056227732542163418443219999834563578815911098483195328362621148431496723205003831572114212406758149737270476331208962474892,
  383662188891157253195380208524208170664522365659727366650762899972414306587549046809218339898067640167204722741598278073942907228877977293740771762683121271729127470010319151088366104034294717055077524432859498802082961429708750250305555703386194648137346584666480346475464386921719399601830154002980134983948658625844984005969787893183303319203664825922234108336449254661693448810107526439118620184308742243948034,
  1091744903834967284743408355386889538684771890335895517877481498373844897711301670737701553150467503292079145822848386316181947935505743304670483457125374763673673553944309127009077533927086116801696567553569587342554307338527436178600038769889069882788923296527825405894612257197666837288083528182441107848033116570040055847541143688014756331982012643217985016314145846369732578970923192929361003944252337170616032,
  422923209715402420157132161358381869220765379678827096906648242006543037366232204176050869807976765745356607485384200145792398142216682594220994762446635795811112537217338383934858556505866175223090831194717114000642850712911729843664132673117322871041315237444267818371306359099874893354348710708914441870115018245483352878758157305312020315208092556741456750986459155740857152446192055601998210138132418139101948,
  1087498233238834723924000443110042952008823922112415732220853915364687256886048342717342946921650694794231168404142777379741991370329128159194588551730460179457651409544835219354935995327542969955852281215660831701585974898848705297792968479516899979322257446151501932213309700766684701187997677989339869654426240854687230606950379082676394559898892085775262780659166671585567428730109906857613147529446538785097381,
  393430347721776456961988728398515953028735514079188640152225659350961867699610567777668862244607612980885576631013298755658504186314034047387284266860335504439397708018735068727494663577436586393532947976477953828198012944808632844246402042404623406940974771967882821840360451981426978143194477926472411720765791616899144673673698333954254737201021198993089281010566595120387358700358931119565001986210490529131552,
  130624007199409642968738644551830397688452350906767675240279994589133386913880]

private def model : ClippedChartReplay 128 563 40 4 where
  core := ⟨⟨(30260368813/26247700000:ℚ),(307156657413/131238500000:ℚ),(877/1250:ℚ),(1219835070157/5000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1067957159/312500000000:ℚ),(4267864729/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38442249307/2500000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985050703983/5000000000000:ℚ),(34170420671/1250000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(608791121307/625000000000:ℚ),(74446077099/625000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9502920987451/10000000000000:ℚ),(295448641173/2500000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295448641173/2500000000000:ℚ),(-109440856423/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2130042573841/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4116391487547/5000000000000:ℚ),(210344358261/500000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38442249307/2500000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(608791121307/625000000000:ℚ),(74446077099/625000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4217491286219/5000000000000:ℚ),(1001171891969/2500000000000:ℚ),(212886512829/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1791578707401/2500000000000:ℚ),(1001171891969/2500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2439670140313/10000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1791578707401/2500000000000:ℚ),(1001171891969/2500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1095892748027/1250000000000:ℚ),(98067785843/312500000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3695404117627/5000000000000:ℚ),(252443095253/500000000000:ℚ),(212886512829/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900383921429/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(26957233243/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(143281299137/200000000000:ℚ),(659450647933/1250000000000:ℚ),(26957233243/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7873666164283/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(306107024621/500000000000:ℚ),(252443095253/500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2064110083797/2500000000000:ℚ),(2091614902563/5000000000000:ℚ),(95841327/10000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8270016723109/10000000000000:ℚ),(1001171891969/2500000000000:ℚ),(188926181079/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1095892748027/1250000000000:ℚ),(98067785843/312500000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4116391487547/5000000000000:ℚ),(210344358261/500000000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3595207082571/5000000000000:ℚ),(1312313993793/2500000000000:ℚ),(95841327/10000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4391433059069/5000000000000:ℚ),(77930090877/250000000000:ℚ),(30547633823/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8535216452257/10000000000000:ℚ),(77930090877/250000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143281299137/200000000000:ℚ),(659450647933/1250000000000:ℚ),(30547633823/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1395069959657/2000000000000:ℚ),(1312313993793/2500000000000:ℚ),(239024698607/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1738381371329/2000000000000:ℚ),(740128307673/2500000000000:ℚ),(239024698607/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001101683617/5000000000000:ℚ),(2091614902563/5000000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(289033695437/400000000000:ℚ),(252443095253/500000000000:ℚ),(188926181079/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7599244298913/10000000000000:ℚ),(1001171891969/2500000000000:ℚ),(524312393177/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2875806080123/5000000000000:ℚ),(569191412327/1250000000000:ℚ),(478620931243/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7873666164283/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6307404658507/10000000000000:ℚ),(252443095253/500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7050400568173/10000000000000:ℚ),(569191412327/1250000000000:ℚ),(524312393177/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(13569892433/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(13569892433/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(13569892433/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 563 40 4 :=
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
  (.leaf (decodeClippedLeaf 16 3397628409866222232678053219402562910146821802062225955541418936012800412285939512144357487551049769374362899226363406692754958671828817603089869321395873303519925418865384882042342518649171449278248801129605049309374711182387663041498481886986369 (-513572584754086600429385253/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400914464681994226799091515901208335741113811707408890921424568734423194414388886939647016181293651946053856973116492964616097047087599924112195627076254621174788727341780206943886002325874431768359298240144360440264984081470152582532178811359490 (-514069300861312743115868979/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397628409866222232678053219402562910146821802062225955541418936012800412285939512144357487551049769374362899226363406692754958671828817603089869321395873304248095151028657635862298344088359262669203711450832878205109071493742420999335793730486401 (-513572586276397944078443343/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400914464681994226799091515901208335741113811707408890921424568734423194414388886939647016181293651946053856973116492964616097047087599924112195627076254621174788727341780373694191085866545549032296487254699493443390068170994286424161866926854402 (-128517324882430541948464041/32809625000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388213824660280313462693472014405042169661882607522719580308556531161409583007180790817809309822802006104280786491255884297367068621623184061838740957699254075076672336441032859773119592644631229429434912009786585769472222619044890768908269195521 (-256074755862325097422793943/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388213824660280313462693472014405042169661882607522719580308556531161409583007180790817809309822802006104280786491255884297367068621623184061838740957699254829326840621254401779031788021148584878415105979203835485334305632047717179539764263063809 (-16004672291405734449223209/4101203125000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3395926685698475014490144106563249149103804167233297231197130319576797932545356559522867273707374412349932328679066464600163090603008081183359106777309981835968623921840477968162390912849759821879712729940530385882397255961087023023585132271964419 (-256657678027390029593855133/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395940360337448253172449866194586914575104003558376778805814379508039688130822794208526823039311363748776157737525645620013006008215706690533742037640619168545542467182256953238409904490915563315858025068544099313724130790416223852666052047081731 (-20532697105085356526280111/5249540000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400554261667962516124477836176947026116596345081950951814320337997219768157881395583999980561359994012041652657608770299901818069875425218140126435884054720098805528010880646793364848189761356129247725180443751202806506088216993098836497518207104 (-514014852522398278510457313/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3385494264555057622395488461936857290438343446502690653243228027098282768048751761440297360864812668207091419310073447933615839957740266576572523244219913603075954358277103583106900247268446848802797411923026579461262753391418462492990337287000324 (-511738440199868606177898633/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369282706558981076290319273532821848230756871297372299110222962260196220587592148962008675205674326151519737056157035503645545294041701451162115539150799443613468701468346000659227580789193055331113046143450201564038666326453003712932960236380420 (-509287956792356524295581119/131238500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395812365716655010673905783275061188807687580389534719586911000842595091110583801911948127907123964544874454339072742607298244187984230285274470608753875815587034497796598843505760996485229278594617608601426135365037713951849348700485277246554242 (-51329808254617719596443689/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391703149728529826765963066077583280101895536008284834125440139389689089767667580941531476213435525551256740984789433647132377164935722154587297850582937856749943929067644976881914413494130299599761358233696666010326116572930633807886064104046722 (-512676952321955567933743557/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3337948795096281021833074095376681503038724178348310639619179228990747862102965835704734533583467427568467980473051781600098526159831328973019479613202105213639521937234309971048312440708553674360949363937744750349007672857244907010698918221463682 (-252275827166246330124531501/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3348590763802637479707959566784188678571577538346384232628434122808074850407726937218515784119349359214673416832418797543108085955762458845621273175459233078000656880487823997883206711421245115159731221178973500315330800868871518024403897565405314 (-506160251889174767534658501/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3327558622075559205367833074840080930223085411537951792312229217772695835920203416434377611146082803174880868972502784599644715394196343248605792889406885901974515559646351408437924393241948266855913211192169218022284078252010822233224396942286978 (-502981108954037909471181081/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399335343420245766265479951698484935969923900091003763160733380234570000484545551596106030153188226797207430309783124168759676402489137345439417060437752658732202038577227926817943927566895940415945559378811107654397949926682833837907444125733129 (-513830597400836599308838317/131238500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3397238956148251877692422021888305258817214213058002603401355505592819079653085567152565594234146372406487623345555778882058321777248631232776847872690913908977896249206635787888047299559111482505017301594977249800400410264602558445628334608552201 (-256756869217116031875479919/65619250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3338893387062719882831636717875560573968474774099298014303147492108386068090523146977172837476172460755839941030715450712016611276135722085848223340575099860825476779210479648669330413491404051936706842191720498747243610492164678220349805726281857 (-504694426651778972911114359/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393936231296397652094085740436939434936488773548887886787468137198617634926257504239053782024632792468928188958053029572019834891216413149296732627395645082961285374112174581996996604643952894219902118936364696506030903335740748359924056750362892 (-128491576185873777846947067/32809625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2657866490343195372118260099805107121579217764600713608165169806234447782713324779513408343702354306470561595803458034516936991496089771753620538532910425082216010882695710022588092567036889238409482064018553420409356158524431267115159736391061634 (-8258796059761497009586863/2116750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3306668227749042738406086499661627893688997405260922611963929750816274878268441295356242729247771202205305294237794950621711467971414870083584985496648352860896691540504509283658213528325850959967384538584924655902715459615978824247136954406736137 (-62477925387026033621123637/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279835616732506900008393181875130834203199153303198885613307640143929645464300233072409138445275180372729530090129041537158710631115590958401863173835859625964824945500150323137599125716383114971932847203959253459652726457706994893764851780985097 (-256616039612716975223407803/65619250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393214210358587299510882241558247077157782681073553419266084857570816301059072612932728459857042200199179649460840455618107396903828102336283833103120380285191759747896592777397317907496421748409387865656459439796252655861655153093687950135816321 (-102581070930375640192155981/26247700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399245247084607109778347081227118126856835766790590295728166215594283648137855200718856756673752264103450061365570692284833274025711341776598169311154506218295303802749529083953335016082649298014177430392011766056466491574291297158057529057022218 (-102763397056374292319422941/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351851266578727431026334579970980800589748909033911913550238442350793802666527803210174916779399644817695712832680353691470458485404522096010361449011159414764078187163598886161757224565689154575485610125953162846792288116068166822778622737715472 (-253326548499346164600880329/65619250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3395500557901123673449737765822380163935424135447289577904579215922370933575001883082970653869195178502809007646912465942401341493931028469773679016452119907918688199396614424879913349290082154252368708027459237630940095700285970638330269541142801 (-128312740308399032539093203/32809625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3362708252703612670983746292583083338547791587832041368843252405665227381615563527710796472582594230310370850862037048289943286976501289180769234385572724927860627535407883954351445665255041069153959437128498933401929967949555677295817385231061266 (-254147104228524362677830147/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1819657406653707853303188866428645593311794032207530869121315322351080688921951141081908884990164913983865790380875288399737142174111032657766621951101677975749151363654860860353299238261359419661749013226720139206497491755341945031121939441561876 (-512327520245059569078139701/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2607840467421524057596735642041321646003550915177122948298011161781338374204285198855123384599842169046954004512750835721049631834736579193636531583188577388771295665979295001975950682793156318975520651835784844710356141193764866463313576109609234 (-508006214530017008628957981/131238500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350987862897395176999086648263865983565350832501346330282994502413344633138296778272349235534984243512069870475279482883158384514807375849637297500515726840206233080732392154874384216228375678738481462362058358766733331929662508362201280817537301 (-506522598408656975659186929/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443385664647525505972753232603587244239657147373712096994028065474429742210539381504939362140994461461334595527713921448053741181930185257648234535092709662143407091783768915906382375117690727792642976619109558490030367030744626988367416773427478 (-1605395389210241188500753/410120312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2529379374171052633778079131242541398829493383020494564134676238010161492694819439479572296462094941814252657820793625557329691100544674521787101048359830364162268903950070737790900684230714514413552860604698044184955450761573248406130183727739152 (-510355227558581349712171077/131238500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3398393460334669430286349216036507881524458863167679389211150042754495027107453645544734797055953864619835935426559044109027262610855935947538635696534096719332810060065693357181040780000542385304284915345061355900206750153172296858777842836410634 (-4013189356666164941516037/1025300781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2916648692288320609800516379123297863209912389753607452522521286718020291091830564185579883279849908289471222535734024291031108192262521689345703387473354280907987034338123376840772732800649941186450367988932743793493224367887456990064417856954640 (-3185175045485068897523289/820240625000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3367493594936459087241347861344996316153964401506719119259162154669286641770480524903950547265390733901430362385316467376097279483082566778111038689907812122359481835576746403551989664304544959385210164178494238090949775863679598165639581957746819 (-509017531198149774257151657/131238500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355113696827739206294283085057103254201723946854938449005544124935573027399080455331348901124078045764311025536259506528896334322626237327124810232793737540605642873542938992432500476410935390027847654238244651708022361085697706221031507119116568 (-126786555497152554560474757/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388193195490628625875004098635280308231266618071897150231896779743512061501678143711514186106283945767456790960195632044185220883941155805134538853756295888241761460372025691017519828237436618224544453785300627731330648258670098975951185108648216 (-512146399585004782129872393/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2987820890402644297603816179082184271095981700175323446071296271741796099600701536195359483195992172718545049461301069033695357452923253865257560890555189668130054989919416351428677719711751486270236505408758270357469362343100551413281104945811725 (-255658570394260541010720189/65619250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2728734147735842319495838470347152249336297400150082647484438369327377579296696800747747542107433065842420876179392447929727050282013500701458205344365401074053913334358188128746852359869472424931233247872956207705498802274970875997784071685607705 (-128340019860301507981899639/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986062212945353121335345458073932419238061622910141664710160397184717824407329549239990928301480275879128771464882774678499296748465659570615570532042049400905258447748970155926513075591218486405535982459692994241729169108211650601396718723993883 (-64204011160817151082588713/16404812500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2714652681740962873235800561502481063188251307730013766890540724112260141104883207504999629523585177205283428163669223995862689206656155780512129615206020917496348758739296994208663374423964940852515335159315158493811140939062715993948711202156828 (-513685899474162641315315271/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1960978679417810800689229466507781220164186486422840695044969799285152377325476699157608838181321759830104350450850604339629170675885823599318392366990469370000262258770848240284631624985171181735072099545643606971877127495160010669341178602467611 (-254926934267302792923694203/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1201403119664520266679048693081543919577438402835494152726641619770834651740340231234540674743926974246923170868090344909094608270685105289778192326547772023347790961873599893569112772080427853821817972601798127843057491652196934447101479318855966 (-25412891978590048568272089/6561925000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082835277388876661089513391502010203752816377559326042639325802776762880766071124253744043863040213534833052752904620719888779430959831997344856993918956369361660941170025058431589550407603157361198000377057333922943861046031473473741929680396576 (-102038277670491571672388037/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2104225028786230909107623556238755083315699874062402863127085185353851354355617896886087438746699669009667665078564607907977658102038531706851326703245496739279632618538664034084970454736927468875869216570605461890739945188049480811066927971762461 (-256276121821655098141321809/65619250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2850411293699092263612010136077402153141412189299846080569935772115084005849396631565128051826240848087260392587757385919514629824950195940125972206186527788013624263782316841630208585905656367058511300923325168631629891698409721965747487550017824 (-511685617394826064201885617/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656220350327009113459847610936566832166254839653693208055237504455154461119803752880321145224909849971262197495395318866925070882413429697827153680324345204379205396116328103251510932259876866828030172976040499663631239387168193313054675843440928 (-128327147731103125845043569/32809625000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2026138985300677629287890287057839124012433196895604093468967132886525484106377166615177065443497764703128764387130345183015597183703163531684721349797595698766490481580680074140686017360884235036582816296811424200851363136651259498054696898019615 (-513247912656206733013808559/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1101546582088104212910436065541028702836328343394703787504255369005969856928348784263438957970749893228358945452995931455455038346229977019901554581455377872288990212224903995130652401107005076334290635709072039310998535745682187835587585666838815 (-511303231307068245463075587/131238500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2421616967794927945672732656389852349153122825814892892096205749449158272383089566969237889565008005211126659057658917077446055711071607916283630132363291724125621389504251784823832946232897751575933232249857991615477211868667214999205229028249879 (-31946798288232002487050847/8202406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2376616023062510401260503954278114016965022483056309028491378218506775278498171958357959265511970065407668959211909306840322635970711431358487375410716850037509278229358782062022238875981726797550420952415776560415864339088587932929382572284776728 (-513624439613769607629826509/131238500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3395285019543966748545280728735094329011651912316092642098022784641430894937140032275261727307710148893792700824715054906838195781562674943918646411703405722186156267588738363318894128658229101276327196576368331669504604781865518817287521755164963 (-256609187025681333496972179/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1952414057676609873669091708033092219527323394030956469535671054590559948131831959725344561211474947264281816561839299761789719441475404230536025388335633878169750965762728916635812812476003158515148452445059696100775086704759416607772462690844964 (-254386510179614354688443049/65619250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3372789352836597842768978752197141537610902177310459912812952682591134489815407038408686131469675911612626211339069538827941640298286825200181950919272915074420496074517615598048073766430023982424093018420360434141251205521058982778003174125183253 (-20436462830185393915074447/5249540000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3315728262125061842762917886960567344614407608182590110355390921365739935914467879682806733147258023886195745203890647221178501839477519835075038770810162723974578592582720585106408263679988623321617088677044572180021757891300982968083977422758166 (-509682726571575566439024681/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889013690853121446005927123601351315064401748101935849679614382111113707772590556664484181309125240736625311100825772435536290902382132346702824193871458349352154363041364840322004522976929089916811328602579957519212203480644720305138621030441238 (-63942226405729495945103463/16404812500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2208755115166016345618448947426145829362696903618269815222535824839028542314564045053601812314601294880729924603769018717021980448163545056887018727246378155335885103783504518068895718429162733553821743903459846766588494867337930534186344921399589 (-51388576081647469209392877/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486062400948563378760082080991119684537977647349778403680706881406606223005619935583318569883087744553229562337943043593685388518598149830778084249863441166691158734801120061334090105526197523778447747377296920657549987373933539784993527688565030 (-513378835677137246311300653/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2269360724393393025261346981621400372476362561435191004264696937566803151641480308499286734130218937260527821870226867247116067864345530645471424863399456594142525699547391041177533221929576987082295218994080492513381555494951183228168384002572581 (-256531871395250586287955219/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510269898033055577346404220190012239215329850177915137157982266124378488773551904978079132517818434549731848749119119399049241613124399306423757824318541912753252494851459902683807681994683192222326337667918749428266223694100503732463813139554598 (-254922514324800064555806213/65619250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2604839131612649240765214645548313685149066250346631944188276099226176992668534798896126864732746904709015362327239592967630059969432305075133558168248975529329998162610188069927217671289775023339470972314169540434537583528836818382198836521636133 (-255024137190361850592597381/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1831134075323018036508042595223313655917305423848840188050302541591645925154024754723594703633787076505919736711316093288682553507137062445820750915655765755051959492124992704182792676512477387751333549508897497021036069398280614190894944792113445 (-254851414742644561273979019/65619250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1661468505785968828246410867415224062775034735272820362953461457215559940139849324969257983833718321205096869049485789935255700070592793389748599780766916123082658916874389731487566900529967023697983185501131581829261173354434541685054395542749478 (-64202779754169732939079593/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1164369801006109868335967153416618846646855537303843927696591485193219042173366372304530563654928785520277732220661437626032020325389966981916053957242581179565489117871663336156443249385273967121510873636668776803792681212425745918575694569885990 (-510309534123141951834829623/131238500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 850503626722660015079861551055504867762499222737995094652984783785010066882738879410854336163244029248732183333161672778217942842213627189067626631854091338873842385987678346455471896780413638470616391462008256946346329589142238850018241713176868 (-32101278984527206972684293/8202406250000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2857637103167441324526188468186120708815720031573728983617702611054713320660611250738381915310340977430009352847654859110601906711998433475641661556267418087306495735866249218115015703743326465912642454356615604700442709805459092267288129920635157 (-507295225534327071612136413/131238500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2747499711541299665669052162087593971130367344381227915794416690871206606039742544192003590391213673857654310307541775704684958939402489408661992690388308587433853763186157263420161672812580801437828638181019279802453167099573223487812872110530689 (-508689604447198217742273981/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1612265722177444826142562657366109708051938005824206300697702405486498005437261692894306661395736120624058038827616974254562270754927703692443205956928785816361697061663200884533589835480331109625197117375958628858144264862518409703195458714325270 (-510630166069239946876915437/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687632101370049681375990250443121734012089725717764852020379417715345185425177449619854537542045140626117588716586622042992437889449958907207400488747615782446518401242158051318000235612956389223632188080240386391514267401338479565919245340053782 (-498254003933138518380938919/131238500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2249465088423150141672814127111858565259138374306059035875267747079070397154157991248962172109969947657925229721118935813561479554653652356691591456083353999054554630041214200281311249911483213917150080202715772881662696780356753860244562009034881 (-505026768035842860315212811/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657902915302643174840142061702969193176508063212416977038224042899898303180131293796092190355846902910917710833058438094492407203638038346087930112491130707812150524892480222164543321100911916006372053595109323984134375043182042356398346558443798 (-256994567624933739246986103/65619250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389638253196572891736347786447766355200337893631239705348763471973623049926686136808158446297113760832335127537634083163524479154753562840111295769062312014011222496111924152055234107811954839488719329844748426502670296794270102368485269167558925 (-256182412268324666382518307/65619250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2626053862328689839537536721570833785912651692886162229876708001525716021336808882080014004630064862405728230201404357024149568206430908028930525106767257351509553526094650786231560624671240521364543276101489221844539183139591193435466124411191577 (-12842482563078871860409701/3280962500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775667004717979770916357248329439720619430266221213977512586489707529056953043022777990067696397394111551185792006844922593022160986979703399894266338572632168332979084930641171389630441386559356325064028744144108790750136580894876035852793090334 (-51315020959750379802000999/13123850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2062161865350124478196557667320108398848091993670655563756344430470141706499137775445321706976976309416988310097209545610152520035683487543862519670783499441956341826196507915149351894119450457197850060775446390568457620443250843132576642811560218 (-63989167753783096686494331/16404812500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428669773545061366392185325928234854461836228042019026920083794291079729858710882736427602302690236349195227775064518388221877233119873589514130566501581513864138622335261451449583421388233753855881378914773980106130832565935762470217503023194240 (-102579158991990281707417431/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2002517153468229649941647482113918233971715157832041180310786032973618283155525340008206642353792123857535274454622209267344314540052375556217174444781688972452054405594828486626818341535837820743604071591631279046577837547701457370692512472199298 (-508225048337777185786358013/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2459999074700908204843712149321658428387278744903325805792584955830612963734874232368353647012293517330419518993131759098100965345014148508881807671929239483456536597501356398476524273959552175223835024036699996953894336850458076892073102210560285 (-64054325724376865782069257/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937997862566586051334852518239731388429678433699449239046628506730581888979675389004793229256491200791909067970700629031576732114008953974358186467549758813410560139098286456320426042763289782174197925928242132112558496041325124187685449711345951 (-511704484462861795313133147/131238500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2839509194289059246764615175087312763084748608031991967700413265272560245349898753104197668108066623598148328873263129378230907909165888796469159219633787432263506607769901581664760023405194006455675215380846055287836605758682569508987923394531597 (-509479294805563067448315447/131238500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2515280039981247525491989026470063678378282806769990744782922721713459923362276715117090891228738752841519465559750559408720426374336694383520507554990517028515386637895201310601949540474169118917765331361454980387833693721855882906736319823675671 (-257020128629172576071735871/65619250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2714737933347364423095624695999824226535667942819288305860022284995600195165648423874678179896991232416924790521763731626086695185771801010851250968688415912936191800943663719481487890425827053613963565965699547864257668186388927216959816698138912 (-2046001074874141750908633/529187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129555226753926968364308301233675031506390116964287981151878383697001070756420322260290596656929045405208005209885184699941650878492255107227791045559136480521144261783428143825036341416272571973740193524850862856124510266093547407946678005457183 (-255767939026978239413613213/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1224455904187142988062939350669964895595594760494493757128808991497743902638922203313903129717233991070766146041106186008786863126130281988341634027342571779348029834480788961095624209385581097895204692843948109555661222728842947229854993767665953 (-124130053435096387285857117/32809625000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3072601620378808985159779049180931460730115695690205197127330733652163789837468456527981495628332903526681229420697532506927234179034327473816044392673294204132690828538103254644226794521187293933341330763042651855269097249510830785037355831087376 (-511390440846479456381495727/131238500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3378277024527131929515355868442435438293349803250565981645591178472066650928146146167253750907429955749506796830245995040929258545264041236492112902294618193730645075347876612292976126729332420043694399765415015077740634278636579433916823220818211 (-25605793661771979259127589/6561925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2546522630902535559360043512757530433934641114361872410498010123077354012575118797076835456913661342723247949649276469095494875817878463132342331005533183102675939289637274491670326456783117492708820933257737398319359474845828283289273118581739812 (-507806519952141786731500911/131238500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2227520652924542739031150188156266236492978545247207728938742004914416966082569468022611898727622499044878040934634208402133185868255733985755965992434385262098921119324643190006965368671950431901132020710288678744881519184948378631822418127016066 (-102693421941948890473430469/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305164535052397107642443397360104921018423278738445280994767448243585209988197967882961149934197656538355365374364988924307410086859764654708166427013703257669947878690753242650828989885014937885139319061251970688096943515001192646425612082389284 (-251320674792617953454689731/65619250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2258417262456330751498794166352863431019337332459535736539703765415397729820407050851577147205406373855597956140450136544700183377238515523224265896905357082350607208324372050738640402766714773985591197862519300475994401676002688626369578025984293 (-256452964226879894580700761/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1659123839164076095330504927352145247892900584714043781260797234145236346143005804358941956690379446103276271655336305848462094512315069692059152248216900121717319114443735473375070807140820740236690849364883485110390041028351243031041275464868134 (-12785998253325060875336517/3280962500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1322480222469605441918311450367668096438684069216292687898235844817882037330343758802616586854946480426772101249482240774537874108772441360200063997993929128920843453519525125252954940861789100235578706244309545765291616244490650481465993111236900 (-254939665167159235294994163/65619250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2531654651767753371592804615132923826102822602861087010555775483735965160110247699660370368045156500384825406346643583136684475513366707355652443987406535570882601004571666447768364354710613240994737031877045894067020506969427520098329214256074881 (-503281964253047323155121947/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2452363651189702259412196866018328342091680670658165011676620992510924258427094620281397107895641756158685286697681621602068174611919783966598829350308277271059308708146138133181799196489605298109282727604130826918839212847264985544358604663513366 (-31941516840939295613199393/8202406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1428185989191019703226641358531025896038073650759912159883475583155289201933059292323873183872665724917980542464497851698363418211953185839111791231708050309093895856017747314711032569451895347091775530922889091008546194351128276869582555502416144 (-490935298165395973651853481/131238500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2647828367646984667194255038664668124541864476852989395555302237719200140962737198973572424420142785905794702050062760060782817370661833939101726963071708845215691683575002417427730652277876730890958045617936271109195489764794751838020414608642177 (-507982621013521070889783339/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2038357340340988233928648871356450297541988914099200351850876248731274603320858167076823467800124131892947818912222186199888392219943922144160751666047459542919942723398560260142824380744890701402337489857637131705300429662895043747573277684609318 (-31982443416887565587757933/8202406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1336441273500721896238723709653548753949334264659969703456404747772887345088733521361736161891663553732945015118613772300123535376251581869928547453972334428032937498914343733483684651006551486110602946784708379598822335555065453386095925999980836 (-6369418670268223643653353/1640481250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1228375446420970260070950311369487409929565449349466963312112482604125946090171457254464191206952165987292070505872206078243543099207243507449599689505534127593187079445406948016536794478345718034734695807881664770727159409920933483506711122219280 (-61838314654629103563064833/16404812500000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25401/8000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤563) (j : Fin n) :
    Fin 563 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough563 : ∀ j : Fin 51,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h563 : j.val<563
  · let offset : Fin 51 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough563 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 563 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397628409866222232678053219402562910146821802062225955541418936012800412285939512144357487551049769374362899226363406692754958671828817603089869321395873303519925418865384882042342518649171449278248801129605049309374711182387663041498481886986369 (-513572584754086600429385253/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400914464681994226799091515901208335741113811707408890921424568734423194414388886939647016181293651946053856973116492964616097047087599924112195627076254621174788727341780206943886002325874431768359298240144360440264984081470152582532178811359490 (-514069300861312743115868979/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397628409866222232678053219402562910146821802062225955541418936012800412285939512144357487551049769374362899226363406692754958671828817603089869321395873304248095151028657635862298344088359262669203711450832878205109071493742420999335793730486401 (-513572586276397944078443343/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400914464681994226799091515901208335741113811707408890921424568734423194414388886939647016181293651946053856973116492964616097047087599924112195627076254621174788727341780373694191085866545549032296487254699493443390068170994286424161866926854402 (-128517324882430541948464041/32809625000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 563 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3388213824660280313462693472014405042169661882607522719580308556531161409583007180790817809309822802006104280786491255884297367068621623184061838740957699254075076672336441032859773119592644631229429434912009786585769472222619044890768908269195521 (-256074755862325097422793943/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388213824660280313462693472014405042169661882607522719580308556531161409583007180790817809309822802006104280786491255884297367068621623184061838740957699254829326840621254401779031788021148584878415105979203835485334305632047717179539764263063809 (-16004672291405734449223209/4101203125000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 563 40 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 563 40 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3395926685698475014490144106563249149103804167233297231197130319576797932545356559522867273707374412349932328679066464600163090603008081183359106777309981835968623921840477968162390912849759821879712729940530385882397255961087023023585132271964419 (-256657678027390029593855133/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395940360337448253172449866194586914575104003558376778805814379508039688130822794208526823039311363748776157737525645620013006008215706690533742037640619168545542467182256953238409904490915563315858025068544099313724130790416223852666052047081731 (-20532697105085356526280111/5249540000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400554261667962516124477836176947026116596345081950951814320337997219768157881395583999980561359994012041652657608770299901818069875425218140126435884054720098805528010880646793364848189761356129247725180443751202806506088216993098836497518207104 (-514014852522398278510457313/131238500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 563 40 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3385494264555057622395488461936857290438343446502690653243228027098282768048751761440297360864812668207091419310073447933615839957740266576572523244219913603075954358277103583106900247268446848802797411923026579461262753391418462492990337287000324 (-511738440199868606177898633/131238500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3369282706558981076290319273532821848230756871297372299110222962260196220587592148962008675205674326151519737056157035503645545294041701451162115539150799443613468701468346000659227580789193055331113046143450201564038666326453003712932960236380420 (-509287956792356524295581119/131238500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 563 40 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3395812365716655010673905783275061188807687580389534719586911000842595091110583801911948127907123964544874454339072742607298244187984230285274470608753875815587034497796598843505760996485229278594617608601426135365037713951849348700485277246554242 (-51329808254617719596443689/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391703149728529826765963066077583280101895536008284834125440139389689089767667580941531476213435525551256740984789433647132377164935722154587297850582937856749943929067644976881914413494130299599761358233696666010326116572930633807886064104046722 (-512676952321955567933743557/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3337948795096281021833074095376681503038724178348310639619179228990747862102965835704734533583467427568467980473051781600098526159831328973019479613202105213639521937234309971048312440708553674360949363937744750349007672857244907010698918221463682 (-252275827166246330124531501/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3348590763802637479707959566784188678571577538346384232628434122808074850407726937218515784119349359214673416832418797543108085955762458845621273175459233078000656880487823997883206711421245115159731221178973500315330800868871518024403897565405314 (-506160251889174767534658501/131238500000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3327558622075559205367833074840080930223085411537951792312229217772695835920203416434377611146082803174880868972502784599644715394196343248605792889406885901974515559646351408437924393241948266855913211192169218022284078252010822233224396942286978 (-502981108954037909471181081/131238500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3399335343420245766265479951698484935969923900091003763160733380234570000484545551596106030153188226797207430309783124168759676402489137345439417060437752658732202038577227926817943927566895940415945559378811107654397949926682833837907444125733129 (-513830597400836599308838317/131238500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 563 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3397238956148251877692422021888305258817214213058002603401355505592819079653085567152565594234146372406487623345555778882058321777248631232776847872690913908977896249206635787888047299559111482505017301594977249800400410264602558445628334608552201 (-256756869217116031875479919/65619250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3338893387062719882831636717875560573968474774099298014303147492108386068090523146977172837476172460755839941030715450712016611276135722085848223340575099860825476779210479648669330413491404051936706842191720498747243610492164678220349805726281857 (-504694426651778972911114359/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393936231296397652094085740436939434936488773548887886787468137198617634926257504239053782024632792468928188958053029572019834891216413149296732627395645082961285374112174581996996604643952894219902118936364696506030903335740748359924056750362892 (-128491576185873777846947067/32809625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2657866490343195372118260099805107121579217764600713608165169806234447782713324779513408343702354306470561595803458034516936991496089771753620538532910425082216010882695710022588092567036889238409482064018553420409356158524431267115159736391061634 (-8258796059761497009586863/2116750000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 563 40 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 563 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3306668227749042738406086499661627893688997405260922611963929750816274878268441295356242729247771202205305294237794950621711467971414870083584985496648352860896691540504509283658213528325850959967384538584924655902715459615978824247136954406736137 (-62477925387026033621123637/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279835616732506900008393181875130834203199153303198885613307640143929645464300233072409138445275180372729530090129041537158710631115590958401863173835859625964824945500150323137599125716383114971932847203959253459652726457706994893764851780985097 (-256616039612716975223407803/65619250000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 563 40 4 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3393214210358587299510882241558247077157782681073553419266084857570816301059072612932728459857042200199179649460840455618107396903828102336283833103120380285191759747896592777397317907496421748409387865656459439796252655861655153093687950135816321 (-102581070930375640192155981/26247700000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3399245247084607109778347081227118126856835766790590295728166215594283648137855200718856756673752264103450061365570692284833274025711341776598169311154506218295303802749529083953335016082649298014177430392011766056466491574291297158057529057022218 (-102763397056374292319422941/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351851266578727431026334579970980800589748909033911913550238442350793802666527803210174916779399644817695712832680353691470458485404522096010361449011159414764078187163598886161757224565689154575485610125953162846792288116068166822778622737715472 (-253326548499346164600880329/65619250000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3395500557901123673449737765822380163935424135447289577904579215922370933575001883082970653869195178502809007646912465942401341493931028469773679016452119907918688199396614424879913349290082154252368708027459237630940095700285970638330269541142801 (-128312740308399032539093203/32809625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3362708252703612670983746292583083338547791587832041368843252405665227381615563527710796472582594230310370850862037048289943286976501289180769234385572724927860627535407883954351445665255041069153959437128498933401929967949555677295817385231061266 (-254147104228524362677830147/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1819657406653707853303188866428645593311794032207530869121315322351080688921951141081908884990164913983865790380875288399737142174111032657766621951101677975749151363654860860353299238261359419661749013226720139206497491755341945031121939441561876 (-512327520245059569078139701/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2607840467421524057596735642041321646003550915177122948298011161781338374204285198855123384599842169046954004512750835721049631834736579193636531583188577388771295665979295001975950682793156318975520651835784844710356141193764866463313576109609234 (-508006214530017008628957981/131238500000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350987862897395176999086648263865983565350832501346330282994502413344633138296778272349235534984243512069870475279482883158384514807375849637297500515726840206233080732392154874384216228375678738481462362058358766733331929662508362201280817537301 (-506522598408656975659186929/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443385664647525505972753232603587244239657147373712096994028065474429742210539381504939362140994461461334595527713921448053741181930185257648234535092709662143407091783768915906382375117690727792642976619109558490030367030744626988367416773427478 (-1605395389210241188500753/410120312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2529379374171052633778079131242541398829493383020494564134676238010161492694819439479572296462094941814252657820793625557329691100544674521787101048359830364162268903950070737790900684230714514413552860604698044184955450761573248406130183727739152 (-510355227558581349712171077/131238500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree21 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3398393460334669430286349216036507881524458863167679389211150042754495027107453645544734797055953864619835935426559044109027262610855935947538635696534096719332810060065693357181040780000542385304284915345061355900206750153172296858777842836410634 (-4013189356666164941516037/1025300781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2916648692288320609800516379123297863209912389753607452522521286718020291091830564185579883279849908289471222535734024291031108192262521689345703387473354280907987034338123376840772732800649941186450367988932743793493224367887456990064417856954640 (-3185175045485068897523289/820240625000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 563 40 4 :=
  .split 1 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3367493594936459087241347861344996316153964401506719119259162154669286641770480524903950547265390733901430362385316467376097279483082566778111038689907812122359481835576746403551989664304544959385210164178494238090949775863679598165639581957746819 (-509017531198149774257151657/131238500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355113696827739206294283085057103254201723946854938449005544124935573027399080455331348901124078045764311025536259506528896334322626237327124810232793737540605642873542938992432500476410935390027847654238244651708022361085697706221031507119116568 (-126786555497152554560474757/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388193195490628625875004098635280308231266618071897150231896779743512061501678143711514186106283945767456790960195632044185220883941155805134538853756295888241761460372025691017519828237436618224544453785300627731330648258670098975951185108648216 (-512146399585004782129872393/131238500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2987820890402644297603816179082184271095981700175323446071296271741796099600701536195359483195992172718545049461301069033695357452923253865257560890555189668130054989919416351428677719711751486270236505408758270357469362343100551413281104945811725 (-255658570394260541010720189/65619250000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2728734147735842319495838470347152249336297400150082647484438369327377579296696800747747542107433065842420876179392447929727050282013500701458205344365401074053913334358188128746852359869472424931233247872956207705498802274970875997784071685607705 (-128340019860301507981899639/32809625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986062212945353121335345458073932419238061622910141664710160397184717824407329549239990928301480275879128771464882774678499296748465659570615570532042049400905258447748970155926513075591218486405535982459692994241729169108211650601396718723993883 (-64204011160817151082588713/16404812500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2714652681740962873235800561502481063188251307730013766890540724112260141104883207504999629523585177205283428163669223995862689206656155780512129615206020917496348758739296994208663374423964940852515335159315158493811140939062715993948711202156828 (-513685899474162641315315271/131238500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1960978679417810800689229466507781220164186486422840695044969799285152377325476699157608838181321759830104350450850604339629170675885823599318392366990469370000262258770848240284631624985171181735072099545643606971877127495160010669341178602467611 (-254926934267302792923694203/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1201403119664520266679048693081543919577438402835494152726641619770834651740340231234540674743926974246923170868090344909094608270685105289778192326547772023347790961873599893569112772080427853821817972601798127843057491652196934447101479318855966 (-25412891978590048568272089/6561925000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 563 40 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082835277388876661089513391502010203752816377559326042639325802776762880766071124253744043863040213534833052752904620719888779430959831997344856993918956369361660941170025058431589550407603157361198000377057333922943861046031473473741929680396576 (-102038277670491571672388037/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2104225028786230909107623556238755083315699874062402863127085185353851354355617896886087438746699669009667665078564607907977658102038531706851326703245496739279632618538664034084970454736927468875869216570605461890739945188049480811066927971762461 (-256276121821655098141321809/65619250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2850411293699092263612010136077402153141412189299846080569935772115084005849396631565128051826240848087260392587757385919514629824950195940125972206186527788013624263782316841630208585905656367058511300923325168631629891698409721965747487550017824 (-511685617394826064201885617/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656220350327009113459847610936566832166254839653693208055237504455154461119803752880321145224909849971262197495395318866925070882413429697827153680324345204379205396116328103251510932259876866828030172976040499663631239387168193313054675843440928 (-128327147731103125845043569/32809625000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 563 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2026138985300677629287890287057839124012433196895604093468967132886525484106377166615177065443497764703128764387130345183015597183703163531684721349797595698766490481580680074140686017360884235036582816296811424200851363136651259498054696898019615 (-513247912656206733013808559/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1101546582088104212910436065541028702836328343394703787504255369005969856928348784263438957970749893228358945452995931455455038346229977019901554581455377872288990212224903995130652401107005076334290635709072039310998535745682187835587585666838815 (-511303231307068245463075587/131238500000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 563 40 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2421616967794927945672732656389852349153122825814892892096205749449158272383089566969237889565008005211126659057658917077446055711071607916283630132363291724125621389504251784823832946232897751575933232249857991615477211868667214999205229028249879 (-31946798288232002487050847/8202406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2376616023062510401260503954278114016965022483056309028491378218506775278498171958357959265511970065407668959211909306840322635970711431358487375410716850037509278229358782062022238875981726797550420952415776560415864339088587932929382572284776728 (-513624439613769607629826509/131238500000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3395285019543966748545280728735094329011651912316092642098022784641430894937140032275261727307710148893792700824715054906838195781562674943918646411703405722186156267588738363318894128658229101276327196576368331669504604781865518817287521755164963 (-256609187025681333496972179/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1952414057676609873669091708033092219527323394030956469535671054590559948131831959725344561211474947264281816561839299761789719441475404230536025388335633878169750965762728916635812812476003158515148452445059696100775086704759416607772462690844964 (-254386510179614354688443049/65619250000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3372789352836597842768978752197141537610902177310459912812952682591134489815407038408686131469675911612626211339069538827941640298286825200181950919272915074420496074517615598048073766430023982424093018420360434141251205521058982778003174125183253 (-20436462830185393915074447/5249540000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3315728262125061842762917886960567344614407608182590110355390921365739935914467879682806733147258023886195745203890647221178501839477519835075038770810162723974578592582720585106408263679988623321617088677044572180021757891300982968083977422758166 (-509682726571575566439024681/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889013690853121446005927123601351315064401748101935849679614382111113707772590556664484181309125240736625311100825772435536290902382132346702824193871458349352154363041364840322004522976929089916811328602579957519212203480644720305138621030441238 (-63942226405729495945103463/16404812500000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 563 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2208755115166016345618448947426145829362696903618269815222535824839028542314564045053601812314601294880729924603769018717021980448163545056887018727246378155335885103783504518068895718429162733553821743903459846766588494867337930534186344921399589 (-51388576081647469209392877/13123850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486062400948563378760082080991119684537977647349778403680706881406606223005619935583318569883087744553229562337943043593685388518598149830778084249863441166691158734801120061334090105526197523778447747377296920657549987373933539784993527688565030 (-513378835677137246311300653/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2269360724393393025261346981621400372476362561435191004264696937566803151641480308499286734130218937260527821870226867247116067864345530645471424863399456594142525699547391041177533221929576987082295218994080492513381555494951183228168384002572581 (-256531871395250586287955219/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510269898033055577346404220190012239215329850177915137157982266124378488773551904978079132517818434549731848749119119399049241613124399306423757824318541912753252494851459902683807681994683192222326337667918749428266223694100503732463813139554598 (-254922514324800064555806213/65619250000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2604839131612649240765214645548313685149066250346631944188276099226176992668534798896126864732746904709015362327239592967630059969432305075133558168248975529329998162610188069927217671289775023339470972314169540434537583528836818382198836521636133 (-255024137190361850592597381/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1831134075323018036508042595223313655917305423848840188050302541591645925154024754723594703633787076505919736711316093288682553507137062445820750915655765755051959492124992704182792676512477387751333549508897497021036069398280614190894944792113445 (-254851414742644561273979019/65619250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1661468505785968828246410867415224062775034735272820362953461457215559940139849324969257983833718321205096869049485789935255700070592793389748599780766916123082658916874389731487566900529967023697983185501131581829261173354434541685054395542749478 (-64202779754169732939079593/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1164369801006109868335967153416618846646855537303843927696591485193219042173366372304530563654928785520277732220661437626032020325389966981916053957242581179565489117871663336156443249385273967121510873636668776803792681212425745918575694569885990 (-510309534123141951834829623/131238500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 850503626722660015079861551055504867762499222737995094652984783785010066882738879410854336163244029248732183333161672778217942842213627189067626631854091338873842385987678346455471896780413638470616391462008256946346329589142238850018241713176868 (-32101278984527206972684293/8202406250000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2857637103167441324526188468186120708815720031573728983617702611054713320660611250738381915310340977430009352847654859110601906711998433475641661556267418087306495735866249218115015703743326465912642454356615604700442709805459092267288129920635157 (-507295225534327071612136413/131238500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2747499711541299665669052162087593971130367344381227915794416690871206606039742544192003590391213673857654310307541775704684958939402489408661992690388308587433853763186157263420161672812580801437828638181019279802453167099573223487812872110530689 (-508689604447198217742273981/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1612265722177444826142562657366109708051938005824206300697702405486498005437261692894306661395736120624058038827616974254562270754927703692443205956928785816361697061663200884533589835480331109625197117375958628858144264862518409703195458714325270 (-510630166069239946876915437/131238500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687632101370049681375990250443121734012089725717764852020379417715345185425177449619854537542045140626117588716586622042992437889449958907207400488747615782446518401242158051318000235612956389223632188080240386391514267401338479565919245340053782 (-498254003933138518380938919/131238500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 563 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2249465088423150141672814127111858565259138374306059035875267747079070397154157991248962172109969947657925229721118935813561479554653652356691591456083353999054554630041214200281311249911483213917150080202715772881662696780356753860244562009034881 (-505026768035842860315212811/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657902915302643174840142061702969193176508063212416977038224042899898303180131293796092190355846902910917710833058438094492407203638038346087930112491130707812150524892480222164543321100911916006372053595109323984134375043182042356398346558443798 (-256994567624933739246986103/65619250000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree38 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 3389638253196572891736347786447766355200337893631239705348763471973623049926686136808158446297113760832335127537634083163524479154753562840111295769062312014011222496111924152055234107811954839488719329844748426502670296794270102368485269167558925 (-256182412268324666382518307/65619250000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 563 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2626053862328689839537536721570833785912651692886162229876708001525716021336808882080014004630064862405728230201404357024149568206430908028930525106767257351509553526094650786231560624671240521364543276101489221844539183139591193435466124411191577 (-12842482563078871860409701/3280962500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775667004717979770916357248329439720619430266221213977512586489707529056953043022777990067696397394111551185792006844922593022160986979703399894266338572632168332979084930641171389630441386559356325064028744144108790750136580894876035852793090334 (-51315020959750379802000999/13123850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2062161865350124478196557667320108398848091993670655563756344430470141706499137775445321706976976309416988310097209545610152520035683487543862519670783499441956341826196507915149351894119450457197850060775446390568457620443250843132576642811560218 (-63989167753783096686494331/16404812500000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428669773545061366392185325928234854461836228042019026920083794291079729858710882736427602302690236349195227775064518388221877233119873589514130566501581513864138622335261451449583421388233753855881378914773980106130832565935762470217503023194240 (-102579158991990281707417431/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2002517153468229649941647482113918233971715157832041180310786032973618283155525340008206642353792123857535274454622209267344314540052375556217174444781688972452054405594828486626818341535837820743604071591631279046577837547701457370692512472199298 (-508225048337777185786358013/131238500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2459999074700908204843712149321658428387278744903325805792584955830612963734874232368353647012293517330419518993131759098100965345014148508881807671929239483456536597501356398476524273959552175223835024036699996953894336850458076892073102210560285 (-64054325724376865782069257/16404812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937997862566586051334852518239731388429678433699449239046628506730581888979675389004793229256491200791909067970700629031576732114008953974358186467549758813410560139098286456320426042763289782174197925928242132112558496041325124187685449711345951 (-511704484462861795313133147/131238500000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 563 40 4 :=
  .leaf (decodeClippedLeaf 16 2839509194289059246764615175087312763084748608031991967700413265272560245349898753104197668108066623598148328873263129378230907909165888796469159219633787432263506607769901581664760023405194006455675215380846055287836605758682569508987923394531597 (-509479294805563067448315447/131238500000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2515280039981247525491989026470063678378282806769990744782922721713459923362276715117090891228738752841519465559750559408720426374336694383520507554990517028515386637895201310601949540474169118917765331361454980387833693721855882906736319823675671 (-257020128629172576071735871/65619250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2714737933347364423095624695999824226535667942819288305860022284995600195165648423874678179896991232416924790521763731626086695185771801010851250968688415912936191800943663719481487890425827053613963565965699547864257668186388927216959816698138912 (-2046001074874141750908633/529187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129555226753926968364308301233675031506390116964287981151878383697001070756420322260290596656929045405208005209885184699941650878492255107227791045559136480521144261783428143825036341416272571973740193524850862856124510266093547407946678005457183 (-255767939026978239413613213/65619250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1224455904187142988062939350669964895595594760494493757128808991497743902638922203313903129717233991070766146041106186008786863126130281988341634027342571779348029834480788961095624209385581097895204692843948109555661222728842947229854993767665953 (-124130053435096387285857117/32809625000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3072601620378808985159779049180931460730115695690205197127330733652163789837468456527981495628332903526681229420697532506927234179034327473816044392673294204132690828538103254644226794521187293933341330763042651855269097249510830785037355831087376 (-511390440846479456381495727/131238500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3378277024527131929515355868442435438293349803250565981645591178472066650928146146167253750907429955749506796830245995040929258545264041236492112902294618193730645075347876612292976126729332420043694399765415015077740634278636579433916823220818211 (-25605793661771979259127589/6561925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2546522630902535559360043512757530433934641114361872410498010123077354012575118797076835456913661342723247949649276469095494875817878463132342331005533183102675939289637274491670326456783117492708820933257737398319359474845828283289273118581739812 (-507806519952141786731500911/131238500000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2227520652924542739031150188156266236492978545247207728938742004914416966082569468022611898727622499044878040934634208402133185868255733985755965992434385262098921119324643190006965368671950431901132020710288678744881519184948378631822418127016066 (-102693421941948890473430469/26247700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305164535052397107642443397360104921018423278738445280994767448243585209988197967882961149934197656538355365374364988924307410086859764654708166427013703257669947878690753242650828989885014937885139319061251970688096943515001192646425612082389284 (-251320674792617953454689731/65619250000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 563 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2258417262456330751498794166352863431019337332459535736539703765415397729820407050851577147205406373855597956140450136544700183377238515523224265896905357082350607208324372050738640402766714773985591197862519300475994401676002688626369578025984293 (-256452964226879894580700761/65619250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1659123839164076095330504927352145247892900584714043781260797234145236346143005804358941956690379446103276271655336305848462094512315069692059152248216900121717319114443735473375070807140820740236690849364883485110390041028351243031041275464868134 (-12785998253325060875336517/3280962500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1322480222469605441918311450367668096438684069216292687898235844817882037330343758802616586854946480426772101249482240774537874108772441360200063997993929128920843453519525125252954940861789100235578706244309545765291616244490650481465993111236900 (-254939665167159235294994163/65619250000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2531654651767753371592804615132923826102822602861087010555775483735965160110247699660370368045156500384825406346643583136684475513366707355652443987406535570882601004571666447768364354710613240994737031877045894067020506969427520098329214256074881 (-503281964253047323155121947/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2452363651189702259412196866018328342091680670658165011676620992510924258427094620281397107895641756158685286697681621602068174611919783966598829350308277271059308708146138133181799196489605298109282727604130826918839212847264985544358604663513366 (-31941516840939295613199393/8202406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1428185989191019703226641358531025896038073650759912159883475583155289201933059292323873183872665724917980542464497851698363418211953185839111791231708050309093895856017747314711032569451895347091775530922889091008546194351128276869582555502416144 (-490935298165395973651853481/131238500000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 563 40 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2647828367646984667194255038664668124541864476852989395555302237719200140962737198973572424420142785905794702050062760060782817370661833939101726963071708845215691683575002417427730652277876730890958045617936271109195489764794751838020414608642177 (-507982621013521070889783339/131238500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2038357340340988233928648871356450297541988914099200351850876248731274603320858167076823467800124131892947818912222186199888392219943922144160751666047459542919942723398560260142824380744890701402337489857637131705300429662895043747573277684609318 (-31982443416887565587757933/8202406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1336441273500721896238723709653548753949334264659969703456404747772887345088733521361736161891663553732945015118613772300123535376251581869928547453972334428032937498914343733483684651006551486110602946784708379598822335555065453386095925999980836 (-6369418670268223643653353/1640481250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1228375446420970260070950311369487409929565449349466963312112482604125946090171457254464191206952165987292070505872206078243543099207243507449599689505534127593187079445406948016536794478345718034734695807881664770727159409920933483506711122219280 (-61838314654629103563064833/16404812500000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 563 40 4 :=
  .split 1 false packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 563 40 4 :=
  .split 2 true packedTree66 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 563 40 4 :=
  .split 0 true packedTree61 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 563 40 4 :=
  .split 1 true packedTree52 packedTree71

private theorem packedTree72OK : packedTree72.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 563 40 4 :=
  .split 2 false packedTree27 packedTree72

private theorem packedTree73OK : packedTree73.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 563 40 4 :=
  .split 0 false packedTree20 packedTree73

private theorem packedTree74OK : packedTree74.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  exact packedTree74OK

private theorem numeric310Signed330TailsG1S4Grouped4Support16 (p : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25401/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25401/8000:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG1S4Grouped4Support16 (p K : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((307156657413/131238500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((30260368813/26247700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(6219835070157/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1219835070157/5000000000000:ℚ):ℚ):ℝ)=(6219835070157/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7067055454403/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1219835070157/5000000000000:ℚ):ℚ):ℝ)+(((423610192123/2500000000000:ℚ):ℚ):ℝ)=(7067055454403/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25401/8000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6219835070157/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25401/8000:ℚ)) ⟨6219835070157, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7067055454403/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(25401/8000:ℚ)) ⟨7067055454403, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG1S4Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (25401/8000 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((30260368813/26247700000:ℚ):ℝ) ((307156657413/131238500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG1S4Grouped4Support16

#print axioms solution
