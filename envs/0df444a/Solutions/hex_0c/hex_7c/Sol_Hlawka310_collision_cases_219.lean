-- Prove2me | solution 1 for Hlawka310.collision_cases_219
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:37:16.716718+00:00
-- url     : https://prove2.me/submissions/c49d8fee-cf15-47d0-9f28-40cfdc9abeb9

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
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





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229753962435, 10229753962438), (10461157906628, 10461157906631), (10694198412365, 10694198412368),
  (10928862367981, 10928862367984), (11165136958817, 11165136958820), (11403009656264, 11403009656267), (11642468207377, 11642468207380),
  (11883500624990, 11883500624993), (12126095178334, 12126095178337), (12370240384102, 12370240384105), (12615924997943, 12615924997946),
  (12863138006361, 12863138006364), (13111868618990, 13111868618993), (13362106261225, 13362106261228), (13613840567188, 13613840567191),
  (13867061373011, 13867061373014), (14121758710415, 14121758710418), (14377922800571, 14377922800574), (14635544048226, 14635544048229),
  (14894613036080, 14894613036083), (15155120519401, 15155120519404), (15417057420863, 15417057420866), (15680414825598, 15680414825601),
  (15945183976452, 15945183976455), (16211356269424, 16211356269427), (16478923249297, 16478923249300), (16747876605434, 16747876605437),
  (17018208167742, 17018208167745), (17289909902786, 17289909902789), (17562973910056, 17562973910059), (17837392418375, 17837392418378),
  (18113157782437, 18113157782440), (18390262479476, 18390262479479), (18668699106056, 18668699106059), (18948460374977, 18948460374980),
  (19229539112288, 19229539112291), (19511928254415, 19511928254418), (19795620845381, 19795620845384), (20080610034126, 20080610034129),
  (20366889071920, 20366889071923), (20654451309860, 20654451309863), (20943290196458, 20943290196461), (21233399275306, 21233399275309),
  (21524772182815, 21524772182818), (21817402646036, 21817402646039), (22111284480544, 22111284480547), (22406411588394, 22406411588397),
  (22702777956146, 22702777956149), (23000377652941, 23000377652944), (23299204828651, 23299204828654), (23599253712079, 23599253712082),
  (23900518609210, 23900518609213), (24202993901529, 24202993901532), (24506674044376, 24506674044379), (24811553565359, 24811553565362),
  (25117627062811, 25117627062814), (25424889204293, 25424889204296), (25733334725138, 25733334725141), (26042958427047, 26042958427050),
  (26353755176711, 26353755176714), (26665719904484, 26665719904487), (26978847603089, 26978847603092), (27293133326361, 27293133326364),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP63D20N64[i.val]!⟩

private theorem supportGridValid310SharedP63D20N64 : supportGrid310SharedP63D20N64.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[625017363153895500586219189425365891229350259309623094754668933172328494934180175035012250734284347038382636463721300632455046496317740902506163320816432427725396288203025395502257980099509717000212773022002379142151797908785804547206547825726184476091045934075358919917913222285690463592205448190643094813290555492326799950043933289976730627295489272042027128790204120115927237902477233230093252047655473112309479,
  987000084335772338931882148887817368422645356720125137440761035824771619708062742597845368039933494542027279796778560745689151736272929512215173445027232859768821453617166481481558671208570391091167968485970414699081191388305220894638529049285869751031586247675079007419067870260993819254554280156642670290426138383278266824613523745944854300886301539610597652331589601630063884468609055080266414184554146650567319,
  616798217175560869648543700189143441696497891335259440867958330125281483995420578035280489510333016912614948610700998562297247350973578670207381763261947101530179149555869062406368471108057027413298183502770880519133459798178127508297756765864884836717617870812445087106315653379091759633511416742136676401071714910698124420239068365416116411485272498084341733373184782566252737266817704840514895949544150323164875,
  749334103665753606290303533758723424652444811683294332366976859458140199954760253833625175834555392355519941698335666096414418064457868184808062110210611879876505874258638389289530386897370235347198388323699463195199798716062383676649533799010659546813357306954236301574968236891950683475511389017199879704157760277011139638484750815203988630074224703937131497333706176115538530945449653336731563706906581956382876,
  238788345269512646743009182562819868389895748091322688656677544523088281228953573217712489346532956027276289257356826709078088578489272187912794998636391863145395654172072033397646666483279341967511647768605006864906104292338027640888647425012940762125313921803517737420307834430251188290961088802628445293566387764657345501195452424607649177467566715646118609279544427830514583978362803496201737030096345873097290,
  535124874779839736459451561405003690034635451395415977020802312354691563023376141576955855525741968903094744693055121498751111367768777832290509674671408077960815325636609491379297231226173950624429804691990241829167690821037760462080297614285702627400476329753081406521907250415931064867670944598178414223459806109892359435007603581842582871286185500338101199473133562003722416807602811203661492323473819159599618,
  614769025539618190295393962870226886836423696661596399307980240444754425819735225767987031672681880102955855109618961123001888318866786695926228644274875732396130094847750874666512818002784880620414125551157942215320494221762164509292342224897252692747777646562266416139476665944434319886969417285404773960594034989359000269064484072349547604393890450915971619566009103385021381358506893563330438752486146997831195,
  543507732502066826909569341801323310980032442851065738880550448846649895724719531849791200059423206630378993019461982479708849155475914851131636433376176412422438567435284495274979533674243244886086248799365303347070054486047135060214288915016146706139954739735276592303353814505728271583802966985031131784086373301479767301542284023863598100288242319317518297977411913729008282085420168683904914426911746757774841,
  667448851091844731779903545351122834135542440781646910787250648525719454751979964029055983495494945121320380063524558569788086011000697928954772861793257198778885841607446551211228914447972579766135217503910744587899651628774760992701419888191166758794281717861527104045980911827312986166355069743487828517015922420335647456451392591544063949367020908569968924468820696420611065374368940161561325271211362783434383,
  463705399181150527123071011521356462796390548292355888715453373995177228287761031397032647255169192441752085011679209192340874989076551136435841846197929504381434937417334914924557233812925038380999874540353412978845476462102657792134412631283603552491706474278291847602976476429807639894727633054939105015473610109592454078263448113416794617712057300086724127513640553449682955604457137114282608853205821101326096,
  460970068812928427566703860258651440713119844829446301395088636754156077088681676351273784150363006669208352184904316905883681234540001006251839060213400185818988489183299101894561153067528876911286644056443196235425628127742396992213257419586246793380150856736561480632362249863040379667147365258136884997013897846226261592374241581261367216430360776700822645663927820133659890169867124726095255051794686155829611,
  745120320702575156527570729595511962474414678455933270905235610118365457225390521407775448824611781993658586448919976015350614303696638650191459739796759429709724341430154269375019087507394431507165237771972647610834089004994968746272356488510995947933055975865978081210650888385231489697182870906495014691146036325640803530954951343062242067207636154676680421254335066614599547146137139064062119082430249207331527,
  403115595028492536585184023663737105006039170765716743722996642606391716688835144968204585075513767934872730948419498671126126656017371237415873913631502021404618359061143361076508222143159113748402599911728453267970559492190712497729245581317431942754372388442446859932904818757628257419575740219231766464399911140630391667018783364113280247177931505844470089693492042399046992222477172136780844128710976793911851,
  427811262989810114908317390924507982974290220281449181968756413068300926826418372771153308593476639292898327647925719272676808747381513364199696768497204309147575295379647117487639709317771261714931601954673278392334701686301240693865091543194162097084562788724266772693308628353154935089675922155475512461249101790662810414963250542485638538743123785945346512690894377272456996970167331848832318475255680187824119,
  844076018204468817458656631533794168583938663162823154950817921663538668101130486258403689282136870635613438846595907725109843768249933875495197719697047847945807381276897426400903939799274198895739298108461513809669650941364114956464707918851490397557669560213314658675976896092678203906788967979632422654558258521328343575952839033620598463735989180985194131201260473554696115730818232152728137324730161780364732,
  629642426804297695391605873078649773834086176600592010787356693233346258392472605682341305089879894282545755622885665752273246417527918845271178961429936953136948845089894946483215452388556388618970380063995764348118238149611345715745774561306597018476840375538476944893000256616422117066852118097658397108872892481557257765612689599265824805329077302031684762234578602502166683191608669243669695673997133194643651,
  613061705985582481609762972803696525987451639224220524261103642878055355623002536001703767148980166098613129918133665740861272833913415932688419652506427492566087354629853379111688771455541833823667530737977248048886215265349276679618501638840472273896360311033874838981664381443126365585733922103221876111143679548281556088523315303627281049391338776462697939158871227762774447562628085482569164618408895366222145,
  613488486961314518384149676116538419970467977868009638598594871320231964065697240052186736928393648213918805250949588669361886726366417633567096459415274244667139551172704278695530509210775279982818844583889356796760461753130126074782715464732142133575814426938912030289299966357232703493735929758452993461890819317348789008960867296768037654578745932332331394586840745693592670371288967211219505648155264676304275,
  919356772165757506049568854644145246663418102677410912224164989388309097352703924705100297126994893039055098463633631493124507317734783448345433803859991114102573620144409106471207455468711438048756338105580637198843794716240293980880322758624594745667683592637963322961909821743560709585794870821751844633522247591763372566280514008617904534114556351916657167175890917842843164211924340550364676404396420048950061,
  449177001380024598640779299916505845508345061666061011005982417672710147048071078583577310047291976213923834096153609659031570010771782343678586253689443170066889017401881217524581402770164894494006641525283818858939465534909054924167419025742609169267581015534858386398341879751683846253232775859894778148546131367860568814888948341957108716823610979110751883267956089777870960685756917076851744001882309327440991,
  764231200185881222263068162670772493141895128939207188904513172471256626068153236655747462840286358557312232795129118996209254644560189300380056262921105515203064757156188742037239470046229735097128004335482605381057823398523123709671488113190814218371260449352762045114766158609317419230133049272916060179940551441674209429542409160484828786825739951677107338742237148006606849624516568279196729003572650726317407,
  757975103034860775294064823433650182596227682171254421636827567255782423951731696248841303219907289003135390449818362504903243719123984050909065966014667788569100599878437230240737879924079975779948579289094474355223573611963133701065260786013030170063759637237746408748638512870933692248335953565840403907423982753097450603509933693758025104556473459369253056491429866497499811573591594180216332614647888356165339,
  9902901648494799141767452741262720338913184410606372218533744288570358035589385961324308769926137844446264777562208754697845286792773698986765389212696606615212281727040212268706669085571975254860256223441088245384634156624287889083168401689974212639641268472978980396018316292834988054180098397123132075758571]

private def model_packet0 : ClippedChartReplay 64 364 41 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N64 (by decide) (63/43:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 345429559930174157131095046247465795666228463750053274439435764546678060393005399442438115886450602141756163655797319952523778358297708023004111417734757226384545381674877658927077665267202001062807273939112867194356097843679181659552011557679234 (-93518777513518460283/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1321595538445336697511990434608724028347956565252681983071696262398126821145377872985157791590826678548839810212745449214663090739387804535234691523898131597357948163538081192838806397802194989615149473282285990741796590027585802423305292527366274 (-1869622127770432603809/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2243336714314568822083244246461919010959404940823402801064503445817980019420582326675664915769861110512090324098303666399458512653095779680036015900386034903692040173248543455278139688264486902177804000413044786078247531068655497057394209335079172 (-927496532980497692241/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1512148559005656447544606585904511242903026804210313969344746357967261885277346461206051059758636353531005937220996199201909395022081145039804912685747257256549572521270263390116263590774386037430769459137519379426653158280911991909717206777102594 (-29324253267809685009/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3078771617483732803153128484214390307616802394803404624097962599909696003850472319481768498802385441529095954688669965447075973024942809383972216364231426414908051277083280920284214723041892175668242865415507664132348547610434065260146705410633858 (-22162676175282684507/6250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 225316740571650065894549150389707768946184676754398182184756027635895407269272129129839327412960370548619887660331380022997802074273420763110329251685639065986799596056720680649782868165453932230397304388034772269088790846980305381673894936674560 (-374017510700144248887/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 921088935379165306021138045281998868513817690843542515097578780558741993457989809304814616893697417398932330106099209995863346969818116774946595101281593189547674600831485767293353450609686419199980062821662179316748283864531644186663378516725890 (-469147510874835045033/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 689087016165436422032642871844872542675987484359971049761236544889925433093606903652783823712834591048247465343811743308445060355382392364458888441766441720573758299715300518980240270876416603742343818512025960921653828630975951712075227244040452 (-932728184852221974009/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 533671566503941895555716304188227749981539219388303927711716193174228930123779218070408451961382738830954675645616243234353930705036054054794925188758986499009932607910694966995576911299954560889853404453778021553620832255800305214947639114424450 (-932741464482419638149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526893660067576891700789313535544757500243206851183162912609548453555190830764705695967278449308369925106730856152542680416135038636235429193737998075941160356257730643934005310942923832297458512959593965493394039352086240937467776873658889978115 (-1883008378802332575627/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1881700181366820807353206909828288585727109462440727193001147157882746246022992295385204924557701697268049087414552764013713155489955291978218410909142059260766491171822900330324365468360783223247945486201357165514817570385829902376283445134401666 (-912647108566759026489/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1771711439578056020951846767890403827604909904246802516951455169441022609062125150858860877443170802706543311696914969866579455811504707986802162678951552176979917862734505870951886279665827834076321800975910019795531221066020986988919491369914635 (-235193799392779552701/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2706550236750141500269490628592029332941229995953986130703569868243024198868208203888036777882377036834197127266108939945308224068924101960279859265744974645918906265586875364025614432776351283982692855156821490380762379067534206924233139762507906 (-373781464285355287473/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834676052588964749956269820045004983506691546880947659369555282959651266294037643093855989137668039852818700409335500793920628243529174722411155320152098927626172824692957207818581199930377618782952943397810076802179169937019862197526773715468418 (-374921842594985719779/100000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 480636315553188563194304495708437432485698338945664341805352039227053229927211419199593393287681064473265067854952930239085892332742115910861064702935918369321488444507018628954757382431483490194677349887183613675369247307744147975530296066982156 (-1876121530819886757561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1012722691141790499296230001924071921285451569524089890773178700195988754700504555430814595652099539362090662991355577051237236227468482679629208595461753118937542032635492529371086084403705424435158406629287902348416805031122902953536834888360206 (-116615359541941893939/31250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2666299835550248332643377671519498924280623377089323136966121479457649345860059211629573183539532339690470697011993974203739345360639618562193210789872755013839639140156677649958097354018713324069169288889313907541535309475740355440123084637982850 (-1860877496081348220813/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 764016692506551059529768239297190932429084973919818656691973811593462063296907402821912267518173816361189284072344537534554305996773860458792531930745541312845580722740776852703433617064940738063318408132974767181699154863618021515470035666337922 (-233432865965875003143/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2299646845947532924492838541220608595958931687129305347845213738170999814534449709533391320613187713050841296708898761003460236116007583029118925111725020458190613619650928874371951218835494024849946871650426230008444954928984270254173722590691458 (-926451545465493168867/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 903293281157446444442744984663737208459388147169034713709731579849017367171394079219385969986881932378133168510396153916834149340327062734044488839244328440617061873946418975281779246645984508744484508484654856572890663541911552917475117080240402 (-29122032609736135569/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 571720975955425938191531627825335775645023600276888066265444433047927378309835539790242227807334452854573275154761943194090369502616763326651185087697998482226597427229362425395061725212321473900031118076767160026269933149695825938029554777186434 (-468187417851165634413/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 986402553500125225912833531960546429420572496655336445411642338557866074875251993701820448700294068542307587207284878335866094639481140998989597498061848454539337542572132649945433446967356229883211814772046851723395269981612161490275455194165523 (-470729219418565101627/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 689834771471448795321284597520032563403772635737518321276196291315403078962878607497071458767550837825850235589107100235036807871391837827186525785502293419616178141910293243936461019838766702862560072203504729744180474380664092781113725620441359 (-468906211602351684963/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 923084677308311954644317783192303629776374121904451862796583241983145998215475610887698442635298907282530964981777831424720083615966455318381833485843712906185242613054375832846219765973951681543499141132989080979150943856474747351112351548190992 (-470356612870122438453/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1968979853939433277426865884311427849701406392092894305139682686481928068550659567996788107603024772066776465074153313696097850568104916650711719091240874022148325191233208985769489048244942367605620565162672223636491702657128596981127529651187975 (-937746374051246047047/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 617404141914506956847822544850189688609135125085374183755765276171875582306347235367797004266491296145421199257175080212614972231304301510813974897973571891046841698405990207206269080164128237157362690106369341415035465704290933074725399586656530 (-235373428562449749621/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977025944720133446088710813461181791655810196048368001148953670400831986751884266143584278789475621394431207850749152510237623611097898823272668688610814017705637514856855357063031917946293101180530756484201456404098015298279247522619641160012051 (-470392702730485582671/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2118262944311845263320497974405336483789070207829908647233500421933607858281573716974783250351600876365780844570011959153894880200160386453710313354926251975791887357035647509715953112106166550906500939610409744940886121039135664747689079062134915 (-1882210856081045192991/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 464550720517258437316428040983888867658254266194528850707201322587891020045753500870582314916730439506477912075734861260087962877687085708129102878073146775703734281191736121982691623900460201309270078853335673747433901805146036132742428824912143 (-235343550906168948297/62500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 825747659404132736132000779416863295274543303256376526304191433424300250476076448912081165728180190139513313084546882574182073852958543935353316456616610746468966562493050282837038834613117943495609238225470711564981868315516261597716947414225168 (-1878616286863918928583/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054459121870686208461526095940586209791238443494026959378913673987124959110715991692383680962562562149615715174549097338338079260197743658337333463741584799180756653851361231172022318860527450417459336233055990145425221694978175129259461384954128 (-75279911154918815181/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1193775145575687977030642513453738007053808644129337773924727018769240006062581433016148050060296587849811982134431723649226407320648248504469883199620592280707127495616090014495595444178909752072374047238332734276694973113821552515432557255512336 (-1868301345550927965957/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1263952663474532276939578963703437590036738141069348045319831372354262870803402530637581127476877815933547787839664246652022750459953414351177541802125932603276304387816723637353092255313167325769558239119977727976698163076172339664521164683776264 (-376607872073686644969/100000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3188690371167883686206022240949540607680595374961445470177716481011957118711674270982191847350907806929876441267730913715877618308740069719110639444958862079526481581090017129151828100365794801242127356239347089380288687761611309408619946470559874 (-918157221722565140349/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827077317854689098052878395781634338608881784153079858664670408065096101568308260212741328724304627058506011787777388312009410704773855879853313421549865688057790608498791094560816042837644652888834023171894167865146914418463623146036774936989826 (-1863428120818591594077/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910149785883330724760314906580625142310407985614928697081289978247691048418158310468620231187069398430772120312167478734765601865470865286307353917466499301361807555472390613654182720862884540377767598592346175369985362119523655199185159954403458 (-470231555956687445181/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3035078541269689482864505373270622219085236874148184185170567055422059650232855960706443655603616441544139290400813180940644753428411418113882649386944877650500289664081844374695870469736562196949725448274306296220885609412349916895213882286657665 (-224866331555200345863/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2906586814790692646358271686696691403245969100711805441478181918561955900789612535654098727077660536747913017441400641564953455398211576309760298841510280626362727496227633372541642906539365913032404927729944370449630804574543749081897635307151490 (-1883032871351759673381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344584809199877654219912387467600417783238237209896441145994059142222478712108121574704335506892605973550260400363436272920286296382529449595132069272873535387263783935618215861319994163093027271006130750035957736833528291967656285819423341658242 (-73937552812804533/20000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1608712399798798739465052023516740226030708910595114499987636700585704094023537207390762720533637907059250124498977241010173034853166274888971617245991630174977122132960013701005460310780474971501143014093660906596097839928729450929497532033507458 (-939435860237421193869/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2656197585308984189012583942044643745665455636176096187359736511135384339608245828688084959284523228932809444289487032992178691494480850140857623380900544952070856834903124139814324127950675008363724179938051982943147545601680954160672949797347458 (-937270339273928448099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 967949839387453826365930010804535162175041348128126580071988816165188585472854892257448899569435751662710403483413980294266157249297164209883621103929636047144129454108729983252746842998114571018430919091291698671733286387503866376100234603286657 (-1877533670222326169151/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2933520696276428243977786639182931370185662869490514668686045762685743112351323272783013122468226159332131023779339304287422664215578290955556877164877804479243527433922188381241536607351412511175951879432436676484606970534187596200850093743931522 (-1881608820144979744983/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2045781497191783924000640551027803462561684178863503231890683629780757479181986275226556150536705611914038365294036794296400551509416509933395651686242194107645859843516897440822090079927366574636264571770756315112282470182415469308137304071569538 (-1879706488149486010149/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2454311492812044401337576232037845842040214325959588218244060249870082618649893848719097530239679191793506265868667467741838031623880219572374109611778621625812773690559746128369639161360990879558749654466928200916861524060089418570610671504457858 (-376595296020820414581/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1822090190044454093190433360960033584469614356689786527662413554204261875823758409047292664785229732183195252440058262166277289788614886951487407581743925485764589033147243664500746049007365291755890689059173301501220114374352682238287451166753052 (-1871778859725942053331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510875984079299965058536062323138384483430391796139616518321228276759702628018865601774500835607297085143218430421438903040911232512099180955759689866462488938834963605425669450819221712960453484072831009531259897691330292674000158898715203596572 (-470720287818910796661/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2271579089445031602286633836248908630409702296090762061108890849157274161937037543702773529278536439594021458365428487689612047520762141985219222005432067739734227724962900248902718168891897691383240056588524110986583065444526161598281010658263324 (-466346169012648375267/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803868564306972488331043816430036870288462632881467058607795100563303989584514733234739377042006087307310610309787234595401942817453095018357993195136843449490655279274678194794265203478705721522185233884530820734408910223573534541520496291823902 (-940815514239294632979/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 988106048859206299869951075539180800652332490842727633599735221079345098533647852419047270374276712074767364979264713784968768532610025537047391706942813263180219079272131617909667292558121452887962558267213002414934036938754614946340512973848864 (-941046250964004961857/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1814534574330991199209611519457817735769586355098998083187087088359699963361213190678656258974637469989460642906726502334436848761052705464455764234291511021257891809066811182220496622463299400712161800938899204258092758586146131772770406256292128 (-468781388144238616341/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1706947854507014174391202908403797923569476104337803335303421546225972505637455154189685973300495171042348568857307516712874661527706044585472890007532959669633013707000732400863189266147239937038169337224757299479991318860344749216510612375740704 (-1878426561755273892147/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2310814571963763672982792422888766696950142542340387404311411062577494505031392559777596332750426128233704010104604085976384008429552918697803735960873226927229482230203489125222654665677911694343274740867730500725510761598948558303587803833504028 (-371374433799150671127/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313463217624224064094344557755643887778678900361052633721693479373879391794884480546744545697193192846694997887349008764095827057669885456367495535827554531215930823886975820766494719575740646575891706101067043319898410165825055456189676778774819 (-941285650338555812283/250000000000000000000:ℚ) true))))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2531280982490198325762916585807304108421282272383047111486675284117805670223816974781835434491501670307401294378001864790217673757089417905443081420829097889710312348760955723291152952910288696258100780908911048830867552755081702906455359544942722 (-1877729901194669656659/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2649644880641317393095703891811413479047997399561361042202602313580545683609450356515890769056537789806792082369239641278052570657189521460222582421572872160211167222200441482324813778679271963053212079506060578570633056170936498904848970567389313 (-75220140739100760789/20000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1912574025880584122471564745725669947714495542555283292783672728145132946334905157563465421339777994055909483476136554445651497493453980940408548648326401234835902198084479971994478611320588433753664882682141216008095473640797679925913726760489090 (-941146127259300701541/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 955601067361731392940262573612117904170253515539799181018539273845603050622600440800612499775452888044691709070166491232663802408644095001221253976839862481594087626066242888485053633818089728648133044291237481588074497258741169529289163048943745 (-233769765031385399619/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2680263569415296907238837810609623047871533457920078547149179209484213234681368888100699246680413857371910916299167629332891852263209993275663023306615596424023752501512561196592075634083228130331300975454873165252382587530968165047008086091309346 (-234769153166778548031/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 743718423071060540909035615510517331399376358648990873292031986504217388059144219181418080132462469136264404404354909851654088912728762305602864722785569669427175664953257663783106341028132828459227198192859326071207365992883161376501159025152129 (-938328163514161240029/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1806984246144598024859447321299120599401945495314385842058749128135375404365125058505507392960654638419127569884835540548965129502876500187732036512207388788497065842963022066383819698811512595699140122066226644498954509821929463381268424899494153 (-23503745602638358857/6250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2025535868604609997594261434359265337148189306211953317654196457266178847852164315663360437954998088149886481802181561620160926438702049145851238501872340582069762288253487572731078515540111101011826505946308402354388823962539662827491598516326530 (-234370148122868184309/62500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 785709983492807674505681248941913901035295379296484994615171737316219141111206029380826623551681851740591562174289900746564716001766884323094664842250060892717499148504799476203075274053476429232649090799365867240608615561556107091419021388304673 (-46978556635328735199/12500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1211141780790672620058355874844415566306167252686621374227424691226541470811014873920853347827863670710169387916519303185267464132351403892990984147158030678497048511416392215905729164499344006657686307157720147487473946971054704087160277597872257 (-470107296751314610869/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 717303891350079499276114328643989357348784770943258546069701420823247123554149184171444665619892387174860279947220746992774053924866287979832706430457917176543389753424424625320372660900292995528295478429303669971808352533673952468836130234667288 (-234938296081700862759/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 505395747113589593478148309109031155446863553756750816195118052525620821083061652595363215970175277983690605963089817369344021001655652289722768663675154261340431751100100834109537709772072085253153604015778235756650223753727509427864921743933569 (-235057717578453780771/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 790001085202748843207935642914753217914728013297726462049432773309005875049080255578150709976800789258793335569110766880808078083768113144479177759557808275899335938147303567186283534824288169081846395694225458829644890652438697195517347847323938 (-935814569400797408379/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2325519132651077805299292672161284357505795917947318653551695200927309368840714019793492002254625000705052928132687479297321231717608818967893825392296926216460192123884958872420942102551992821902003967672287751119288495116425230966331156831436930 (-235145252034339721341/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1200209779503417316812746194284038829427447935272353297855542548292521984157308673819254368337429181124375375711766831156576284024500744514171857263927872834739528179272623365502726970577746038040754448414073760577172710822834339959161865408475265 (-939925195935987993123/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1696779262731529331687681154745908433801301114576902132464249091482318828643356922766590873162398315829215702196813292375722899601768880631772826181840556080525569527720071490509157662268383693891350354563236920636317539017618258797400851681570945 (-940660071517180208967/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 828166090935688908583339347486341581123935735548541859700250834489395191675801907650615203506595218131504274702158603977730675822933423101671601807091017673820854739544710880529653871225019119815165385515992796505706677848920339378254774240649506 (-1876710122590463212863/500000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3175720744485824596773784849134671825264010936628347058447315310388597823857152620482153236848614390111735714116729179080939951686692751490271922092466917377168105164830508500561777700001790458674773235912631856018045108466159454111887902422827137 (-457211366279984764701/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1762129841448115537225622028012098339452503375820459414260984950237424463547093402787696454736745792629605560639400044808030873096259518142800003111547408420864995434433038107567840632474413231556143042288956777552412686192518942417431150868390181 (-467217329620097144109/125000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤364) (j : Fin n) :
    Fin 364 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough364 : ∀ j : Fin 44,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet0 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h364 : j.val<364
  · let offset : Fin 44 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough364 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 345429559930174157131095046247465795666228463750053274439435764546678060393005399442438115886450602141756163655797319952523778358297708023004111417734757226384545381674877658927077665267202001062807273939112867194356097843679181659552011557679234 (-93518777513518460283/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1321595538445336697511990434608724028347956565252681983071696262398126821145377872985157791590826678548839810212745449214663090739387804535234691523898131597357948163538081192838806397802194989615149473282285990741796590027585802423305292527366274 (-1869622127770432603809/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2243336714314568822083244246461919010959404940823402801064503445817980019420582326675664915769861110512090324098303666399458512653095779680036015900386034903692040173248543455278139688264486902177804000413044786078247531068655497057394209335079172 (-927496532980497692241/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1512148559005656447544606585904511242903026804210313969344746357967261885277346461206051059758636353531005937220996199201909395022081145039804912685747257256549572521270263390116263590774386037430769459137519379426653158280911991909717206777102594 (-29324253267809685009/7812500000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 3078771617483732803153128484214390307616802394803404624097962599909696003850472319481768498802385441529095954688669965447075973024942809383972216364231426414908051277083280920284214723041892175668242865415507664132348547610434065260146705410633858 (-22162676175282684507/6250000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 225316740571650065894549150389707768946184676754398182184756027635895407269272129129839327412960370548619887660331380022997802074273420763110329251685639065986799596056720680649782868165453932230397304388034772269088790846980305381673894936674560 (-374017510700144248887/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 921088935379165306021138045281998868513817690843542515097578780558741993457989809304814616893697417398932330106099209995863346969818116774946595101281593189547674600831485767293353450609686419199980062821662179316748283864531644186663378516725890 (-469147510874835045033/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 689087016165436422032642871844872542675987484359971049761236544889925433093606903652783823712834591048247465343811743308445060355382392364458888441766441720573758299715300518980240270876416603742343818512025960921653828630975951712075227244040452 (-932728184852221974009/250000000000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 533671566503941895555716304188227749981539219388303927711716193174228930123779218070408451961382738830954675645616243234353930705036054054794925188758986499009932607910694966995576911299954560889853404453778021553620832255800305214947639114424450 (-932741464482419638149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526893660067576891700789313535544757500243206851183162912609548453555190830764705695967278449308369925106730856152542680416135038636235429193737998075941160356257730643934005310942923832297458512959593965493394039352086240937467776873658889978115 (-1883008378802332575627/500000000000000000000:ℚ) true))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 1881700181366820807353206909828288585727109462440727193001147157882746246022992295385204924557701697268049087414552764013713155489955291978218410909142059260766491171822900330324365468360783223247945486201357165514817570385829902376283445134401666 (-912647108566759026489/250000000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 false packedTree2_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1771711439578056020951846767890403827604909904246802516951455169441022609062125150858860877443170802706543311696914969866579455811504707986802162678951552176979917862734505870951886279665827834076321800975910019795531221066020986988919491369914635 (-235193799392779552701/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2706550236750141500269490628592029332941229995953986130703569868243024198868208203888036777882377036834197127266108939945308224068924101960279859265744974645918906265586875364025614432776351283982692855156821490380762379067534206924233139762507906 (-373781464285355287473/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834676052588964749956269820045004983506691546880947659369555282959651266294037643093855989137668039852818700409335500793920628243529174722411155320152098927626172824692957207818581199930377618782952943397810076802179169937019862197526773715468418 (-374921842594985719779/100000000000000000000:ℚ) true)))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 480636315553188563194304495708437432485698338945664341805352039227053229927211419199593393287681064473265067854952930239085892332742115910861064702935918369321488444507018628954757382431483490194677349887183613675369247307744147975530296066982156 (-1876121530819886757561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1012722691141790499296230001924071921285451569524089890773178700195988754700504555430814595652099539362090662991355577051237236227468482679629208595461753118937542032635492529371086084403705424435158406629287902348416805031122902953536834888360206 (-116615359541941893939/31250000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2666299835550248332643377671519498924280623377089323136966121479457649345860059211629573183539532339690470697011993974203739345360639618562193210789872755013839639140156677649958097354018713324069169288889313907541535309475740355440123084637982850 (-1860877496081348220813/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 764016692506551059529768239297190932429084973919818656691973811593462063296907402821912267518173816361189284072344537534554305996773860458792531930745541312845580722740776852703433617064940738063318408132974767181699154863618021515470035666337922 (-233432865965875003143/62500000000000000000:ℚ) true))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2299646845947532924492838541220608595958931687129305347845213738170999814534449709533391320613187713050841296708898761003460236116007583029118925111725020458190613619650928874371951218835494024849946871650426230008444954928984270254173722590691458 (-926451545465493168867/250000000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 903293281157446444442744984663737208459388147169034713709731579849017367171394079219385969986881932378133168510396153916834149340327062734044488839244328440617061873946418975281779246645984508744484508484654856572890663541911552917475117080240402 (-29122032609736135569/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 571720975955425938191531627825335775645023600276888066265444433047927378309835539790242227807334452854573275154761943194090369502616763326651185087697998482226597427229362425395061725212321473900031118076767160026269933149695825938029554777186434 (-468187417851165634413/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 986402553500125225912833531960546429420572496655336445411642338557866074875251993701820448700294068542307587207284878335866094639481140998989597498061848454539337542572132649945433446967356229883211814772046851723395269981612161490275455194165523 (-470729219418565101627/125000000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 689834771471448795321284597520032563403772635737518321276196291315403078962878607497071458767550837825850235589107100235036807871391837827186525785502293419616178141910293243936461019838766702862560072203504729744180474380664092781113725620441359 (-468906211602351684963/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 923084677308311954644317783192303629776374121904451862796583241983145998215475610887698442635298907282530964981777831424720083615966455318381833485843712906185242613054375832846219765973951681543499141132989080979150943856474747351112351548190992 (-470356612870122438453/125000000000000000000:ℚ) true))

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 1968979853939433277426865884311427849701406392092894305139682686481928068550659567996788107603024772066776465074153313696097850568104916650711719091240874022148325191233208985769489048244942367605620565162672223636491702657128596981127529651187975 (-937746374051246047047/250000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 617404141914506956847822544850189688609135125085374183755765276171875582306347235367797004266491296145421199257175080212614972231304301510813974897973571891046841698405990207206269080164128237157362690106369341415035465704290933074725399586656530 (-235373428562449749621/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977025944720133446088710813461181791655810196048368001148953670400831986751884266143584278789475621394431207850749152510237623611097898823272668688610814017705637514856855357063031917946293101180530756484201456404098015298279247522619641160012051 (-470392702730485582671/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2118262944311845263320497974405336483789070207829908647233500421933607858281573716974783250351600876365780844570011959153894880200160386453710313354926251975791887357035647509715953112106166550906500939610409744940886121039135664747689079062134915 (-1882210856081045192991/500000000000000000000:ℚ) true))

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 464550720517258437316428040983888867658254266194528850707201322587891020045753500870582314916730439506477912075734861260087962877687085708129102878073146775703734281191736121982691623900460201309270078853335673747433901805146036132742428824912143 (-235343550906168948297/62500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 825747659404132736132000779416863295274543303256376526304191433424300250476076448912081165728180190139513313084546882574182073852958543935353316456616610746468966562493050282837038834613117943495609238225470711564981868315516261597716947414225168 (-1878616286863918928583/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054459121870686208461526095940586209791238443494026959378913673987124959110715991692383680962562562149615715174549097338338079260197743658337333463741584799180756653851361231172022318860527450417459336233055990145425221694978175129259461384954128 (-75279911154918815181/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1193775145575687977030642513453738007053808644129337773924727018769240006062581433016148050060296587849811982134431723649226407320648248504469883199620592280707127495616090014495595444178909752072374047238332734276694973113821552515432557255512336 (-1868301345550927965957/500000000000000000000:ℚ) true)))

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 1263952663474532276939578963703437590036738141069348045319831372354262870803402530637581127476877815933547787839664246652022750459953414351177541802125932603276304387816723637353092255313167325769558239119977727976698163076172339664521164683776264 (-376607872073686644969/100000000000000000000:ℚ) true)

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree23_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true packedTree20_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree25OK_packet0⟩

private def packedTree27_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 false packedTree15_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree8_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3188690371167883686206022240949540607680595374961445470177716481011957118711674270982191847350907806929876441267730913715877618308740069719110639444958862079526481581090017129151828100365794801242127356239347089380288687761611309408619946470559874 (-918157221722565140349/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827077317854689098052878395781634338608881784153079858664670408065096101568308260212741328724304627058506011787777388312009410704773855879853313421549865688057790608498791094560816042837644652888834023171894167865146914418463623146036774936989826 (-1863428120818591594077/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910149785883330724760314906580625142310407985614928697081289978247691048418158310468620231187069398430772120312167478734765601865470865286307353917466499301361807555472390613654182720862884540377767598592346175369985362119523655199185159954403458 (-470231555956687445181/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3035078541269689482864505373270622219085236874148184185170567055422059650232855960706443655603616441544139290400813180940644753428411418113882649386944877650500289664081844374695870469736562196949725448274306296220885609412349916895213882286657665 (-224866331555200345863/62500000000000000000:ℚ) true)))

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2906586814790692646358271686696691403245969100711805441478181918561955900789612535654098727077660536747913017441400641564953455398211576309760298841510280626362727496227633372541642906539365913032404927729944370449630804574543749081897635307151490 (-1883032871351759673381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344584809199877654219912387467600417783238237209896441145994059142222478712108121574704335506892605973550260400363436272920286296382529449595132069272873535387263783935618215861319994163093027271006130750035957736833528291967656285819423341658242 (-73937552812804533/20000000000000000:ℚ) true))

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree31_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1608712399798798739465052023516740226030708910595114499987636700585704094023537207390762720533637907059250124498977241010173034853166274888971617245991630174977122132960013701005460310780474971501143014093660906596097839928729450929497532033507458 (-939435860237421193869/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2656197585308984189012583942044643745665455636176096187359736511135384339608245828688084959284523228932809444289487032992178691494480850140857623380900544952070856834903124139814324127950675008363724179938051982943147545601680954160672949797347458 (-937270339273928448099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 967949839387453826365930010804535162175041348128126580071988816165188585472854892257448899569435751662710403483413980294266157249297164209883621103929636047144129454108729983252746842998114571018430919091291698671733286387503866376100234603286657 (-1877533670222326169151/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2933520696276428243977786639182931370185662869490514668686045762685743112351323272783013122468226159332131023779339304287422664215578290955556877164877804479243527433922188381241536607351412511175951879432436676484606970534187596200850093743931522 (-1881608820144979744983/500000000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2045781497191783924000640551027803462561684178863503231890683629780757479181986275226556150536705611914038365294036794296400551509416509933395651686242194107645859843516897440822090079927366574636264571770756315112282470182415469308137304071569538 (-1879706488149486010149/500000000000000000000:ℚ) true)

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 true packedTree31_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2454311492812044401337576232037845842040214325959588218244060249870082618649893848719097530239679191793506265868667467741838031623880219572374109611778621625812773690559746128369639161360990879558749654466928200916861524060089418570610671504457858 (-376595296020820414581/100000000000000000000:ℚ) true)

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree33_packet0 packedTree34_packet0

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree34OK_packet0⟩

private def packedTree36_packet0 : ClippedChartTree 364 41 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1822090190044454093190433360960033584469614356689786527662413554204261875823758409047292664785229732183195252440058262166277289788614886951487407581743925485764589033147243664500746049007365291755890689059173301501220114374352682238287451166753052 (-1871778859725942053331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510875984079299965058536062323138384483430391796139616518321228276759702628018865601774500835607297085143218430421438903040911232512099180955759689866462488938834963605425669450819221712960453484072831009531259897691330292674000158898715203596572 (-470720287818910796661/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2271579089445031602286633836248908630409702296090762061108890849157274161937037543702773529278536439594021458365428487689612047520762141985219222005432067739734227724962900248902718168891897691383240056588524110986583065444526161598281010658263324 (-466346169012648375267/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803868564306972488331043816430036870288462632881467058607795100563303989584514733234739377042006087307310610309787234595401942817453095018357993195136843449490655279274678194794265203478705721522185233884530820734408910223573534541520496291823902 (-940815514239294632979/250000000000000000000:ℚ) true)))

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 364 41 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 988106048859206299869951075539180800652332490842727633599735221079345098533647852419047270374276712074767364979264713784968768532610025537047391706942813263180219079272131617909667292558121452887962558267213002414934036938754614946340512973848864 (-941046250964004961857/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1814534574330991199209611519457817735769586355098998083187087088359699963361213190678656258974637469989460642906726502334436848761052705464455764234291511021257891809066811182220496622463299400712161800938899204258092758586146131772770406256292128 (-468781388144238616341/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1706947854507014174391202908403797923569476104337803335303421546225972505637455154189685973300495171042348568857307516712874661527706044585472890007532959669633013707000732400863189266147239937038169337224757299479991318860344749216510612375740704 (-1878426561755273892147/500000000000000000000:ℚ) true))

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree36_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree37OK_packet0⟩

private def packedTree39 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2310814571963763672982792422888766696950142542340387404311411062577494505031392559777596332750426128233704010104604085976384008429552918697803735960873226927229482230203489125222654665677911694343274740867730500725510761598948558303587803833504028 (-371374433799150671127/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313463217624224064094344557755643887778678900361052633721693479373879391794884480546744545697193192846694997887349008764095827057669885456367495535827554531215930823886975820766494719575740646575891706101067043319898410165825055456189676778774819 (-941285650338555812283/250000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree38_packet0 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet0,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 364 41 4 :=
  .split 2 true packedTree35_packet0 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 364 41 4 :=
  .split 2 false packedTree30_packet0 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree29_packet0 packedTree42

private theorem packedTree43OK : packedTree43.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet0,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 364 41 4 :=
  .split 1 false packedTree28_packet0 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet0,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2531280982490198325762916585807304108421282272383047111486675284117805670223816974781835434491501670307401294378001864790217673757089417905443081420829097889710312348760955723291152952910288696258100780908911048830867552755081702906455359544942722 (-1877729901194669656659/500000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2649644880641317393095703891811413479047997399561361042202602313580545683609450356515890769056537789806792082369239641278052570657189521460222582421572872160211167222200441482324813778679271963053212079506060578570633056170936498904848970567389313 (-75220140739100760789/20000000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1912574025880584122471564745725669947714495542555283292783672728145132946334905157563465421339777994055909483476136554445651497493453980940408548648326401234835902198084479971994478611320588433753664882682141216008095473640797679925913726760489090 (-941146127259300701541/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 955601067361731392940262573612117904170253515539799181018539273845603050622600440800612499775452888044691709070166491232663802408644095001221253976839862481594087626066242888485053633818089728648133044291237481588074497258741169529289163048943745 (-233769765031385399619/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2680263569415296907238837810609623047871533457920078547149179209484213234681368888100699246680413857371910916299167629332891852263209993275663023306615596424023752501512561196592075634083228130331300975454873165252382587530968165047008086091309346 (-234769153166778548031/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 743718423071060540909035615510517331399376358648990873292031986504217388059144219181418080132462469136264404404354909851654088912728762305602864722785569669427175664953257663783106341028132828459227198192859326071207365992883161376501159025152129 (-938328163514161240029/250000000000000000000:ℚ) true))))

private theorem packedTree47OK : packedTree47.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 1806984246144598024859447321299120599401945495314385842058749128135375404365125058505507392960654638419127569884835540548965129502876500187732036512207388788497065842963022066383819698811512595699140122066226644498954509821929463381268424899494153 (-23503745602638358857/6250000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 364 41 4 :=
  .split 1 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 2025535868604609997594261434359265337148189306211953317654196457266178847852164315663360437954998088149886481802181561620160926438702049145851238501872340582069762288253487572731078515540111101011826505946308402354388823962539662827491598516326530 (-234370148122868184309/62500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 364 41 4 :=
  .leaf (decodeClippedLeaf 16 785709983492807674505681248941913901035295379296484994615171737316219141111206029380826623551681851740591562174289900746564716001766884323094664842250060892717499148504799476203075274053476429232649090799365867240608615561556107091419021388304673 (-46978556635328735199/12500000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 364 41 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1211141780790672620058355874844415566306167252686621374227424691226541470811014873920853347827863670710169387916519303185267464132351403892990984147158030678497048511416392215905729164499344006657686307157720147487473946971054704087160277597872257 (-470107296751314610869/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 717303891350079499276114328643989357348784770943258546069701420823247123554149184171444665619892387174860279947220746992774053924866287979832706430457917176543389753424424625320372660900292995528295478429303669971808352533673952468836130234667288 (-234938296081700862759/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 505395747113589593478148309109031155446863553756750816195118052525620821083061652595363215970175277983690605963089817369344021001655652289722768663675154261340431751100100834109537709772072085253153604015778235756650223753727509427864921743933569 (-235057717578453780771/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 790001085202748843207935642914753217914728013297726462049432773309005875049080255578150709976800789258793335569110766880808078083768113144479177759557808275899335938147303567186283534824288169081846395694225458829644890652438697195517347847323938 (-935814569400797408379/250000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 364 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2325519132651077805299292672161284357505795917947318653551695200927309368840714019793492002254625000705052928132687479297321231717608818967893825392296926216460192123884958872420942102551992821902003967672287751119288495116425230966331156831436930 (-235145252034339721341/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1200209779503417316812746194284038829427447935272353297855542548292521984157308673819254368337429181124375375711766831156576284024500744514171857263927872834739528179272623365502726970577746038040754448414073760577172710822834339959161865408475265 (-939925195935987993123/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1696779262731529331687681154745908433801301114576902132464249091482318828643356922766590873162398315829215702196813292375722899601768880631772826181840556080525569527720071490509157662268383693891350354563236920636317539017618258797400851681570945 (-940660071517180208967/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 828166090935688908583339347486341581123935735548541859700250834489395191675801907650615203506595218131504274702158603977730675822933423101671601807091017673820854739544710880529653871225019119815165385515992796505706677848920339378254774240649506 (-1876710122590463212863/500000000000000000000:ℚ) true))))

private theorem packedTree55OK : packedTree55.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 364 41 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 364 41 4 :=
  .split 0 false packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 364 41 4 :=
  .split 2 true packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 364 41 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3175720744485824596773784849134671825264010936628347058447315310388597823857152620482153236848614390111735714116729179080939951686692751490271922092466917377168105164830508500561777700001790458674773235912631856018045108466159454111887902422827137 (-457211366279984764701/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1762129841448115537225622028012098339452503375820459414260984950237424463547093402787696454736745792629605560639400044808030873096259518142800003111547408420864995434433038107567840632474413231556143042288956777552412686192518942417431150868390181 (-467217329620097144109/125000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 364 41 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 364 41 4 :=
  .split 2 false packedTree45 packedTree60

private theorem packedTree61OK : packedTree61.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 364 41 4 :=
  .split 0 true packedTree44 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree61OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree62 from rfl]
  exact packedTree62OK

private theorem numeric310Collision219S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision219S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision219S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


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

private def supportWords_packet1 : Array ℕ := #[634495116646775641804678045781558001499373556437540263689365203212529748787248363333698308180103155265868838442831568562460255728928608344685401900768678132473262065589868319668044356128187632995920090607502576206108945668780866667711081098835393464330628151114672505801997744255145179314222806051111327012232519115774444055467529707367910258883705844636858850437893291071314567104550326284766466845928846044951292,
  613920805178257799863736568562688036984341947343367247976442247296263116428756736998493952075709741857734760015994714914538797507249742023026651957779911802524699657264210360469208669871433598260060684430615665718077962795759120370779856722164251910213849470579012319208314173700880350316248143794909098802847502222881386218324762401424945702954104713183713120621802680571050351298631496662321716643787541657525993,
  614163927041404662251760266220708051035127018324524577160792691866856229949095020478120845320381273859743099766107178891688719669452529074538089393437089330543157186228240604279722709111039068378292108017844401240378168369083719545114939444969637106620594224265203188543634248842293362600343728004999409503402619862127402302885497436224307249760488661309467001740564152659821953414174104540138237259603951350960830,
  484066798749158132080924301043636281429846060665261710024490268266471828488434499184072120139344478507748183435628682311923360277234319916074842233268209407591539828692587655799700031924635041049895229222459406089887887363626371096017955471619206341834571825673248807378614137186023283313189999804065650935075036942708017588861690073415939736073666509011154159929417531045523673050438150147032019104307578090367590,
  595931227954168361847710419819482625554214974652282849979760757020189967484490786212689332366860441718151495580891740051793603308047439084097988573670659865575037848190885460820359427239851562013057198958195005821058759609105621288403622712533257922838150401640857763422721267850678122623809934430972045517862644614998496142498131219045901063022776345746015957567659216858594333425784834941548546124831264494559692,
  653761398149680206466565073305987813503951296961102306124787591475140296969140480422345162968815483839504963494950726025728409287311878815771111932669175767521648011990612542935496136819287377959630347482061274296185653364570488517331808587099525199608668992575059511346553990812255296836160128518632800120811970657175045904442551635649802477640409460919849879822827229610641689116104935931917700956752960706855871,
  728763477251913836475550930087592471462983031998530612590932273897763815727353348648864049530150207712833220443373322655593605824286153716215244022399437268624471378051189061024328479217424983658563810507254048454338454087095508499349516996645427863457802786210529114266434240972432499238087487628397775121619758836692877609891673362677104678684161979781100511085206968496247535844183088057358481974210673848539482,
  394211932409304123439286914217336605291505338313864408477587957795690881354457893302407531383522832986005772817963347628895105378930532018345468923976644847500452285019123472470473342622943320236586253218744311559711963519018207341989295009398784020613611542760800001449549805184366950771811699672963259426542510973111624473319018381938611690501730820015824836341483425864568385528474582870736269382065009551816509,
  877547172783220806086186249666817330914959841868220495991262554238179576531184387232327892792975687872732499814700819329400874296212076513897358786439058551704294927519686386797962300050627081073897488878118377995354752661503939588124442579328192829928441360963126782333871390692118462633356078966074572450424229296606482022346825496360870787744118271852323742225137318849228392850338233092727313349008130688860997,
  322601937247694319608074838830919724343259085367713982593919800370520024808880684672968960768965452390123195201199608162866377277665474173180153505239058361978530425836393015387425003170382312245069594598635802835518878966137640106435758806937314325270501689409358831516656785872636100967923104234980870856749029756168709922703007655627431217372057833843286053942133905552091379406808149104039930393074746204739645,
  879741004369684540340668239926915755676348692134605755287436608438497787337689288925261574461664951958338151016432386347043648157915302691041051801029932944893422328655179521360642393398270748629650325350371416521750715450246417094490283337779331180061569580787676198438672640931696922831337385729268684897305457561376751386803847952591630824174042453134888240851827552386606007920272666712946460030287851129074590,
  982617968427783608834415264056029954629926908172970072906517003416931597322154522917199396490040830939587171020605346485712359845591295745975088037805296843662120053673287863092900676265097473045098295022739622549962476818918468956167428355776520520405877443835892238948936962007433465963934963128642663152209301982776362238816751481103076550639709907302934282137210294972369155880041958899496190855373013380255283,
  532168591053831268787062807054812749177136880849429913406543406077925081362727481231969057170046829834490776886013544024738048465852220397418094444551885120275560179712428966275662827776731767743298280081677946058930793048296268315640273348731982163656904090226995962832363470793668951838756685415428167802457041018534582609587305819925493085705902213273819346715822258272557558353939879438406175090834843416016968,
  513813349721439980779569778019721591535400676756908288087386926295001569648230428447710538198996485103309238550138544350783348878182297348211539651859785324676537444991395899279583510333696681508180406553137762899033060235656553236242094992179374784374239816616642913337018731526596268138232435402838338186170248362173640696253943498515453400994700440917268096929296649532444597558710656313849747963932556214517241,
  372279855202221897462067148319961021669534464040791350200162642244182094842395662083667576810161881359901090216476107803251809119102899703911267443724753754871240342616524745958315179414147324806566387894052162966188640086895639875662147451998996031307284836200336437487483769130204925494657009204751474629230166871197211017098946037398460718518559774240526284586627567626521419972563688271998258962385472867482981,
  1006062342947711729729698351018869940810209151606838723915335080810673728033583800699173283607739576584784271332233631411027616666006381057167217814550878458474936751307377904747990745409240552731509251944860396844495068679071688260706842804630664622425612502387356621354258880123804735961404862402684401239795128925096330987352556407335101659975570778002150372869421554915531209760745213039620013523075218035981674,
  1600786524445442707626386622573474377260679098925810954542347380609019876718763410712061177637233559419697052900072721185709350346086321073741023524342434415749498286738594508808385222171976585811504184054704222386779518277390535760441747207207180089503724123]

private def model_packet1 : ClippedChartReplay 128 266 39 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 898417113274882954368812412874035466053024571646297986109233564245458106426423327797234876257997571498194931057364973516341457931234807937301488448893654642150129342952092071702660551278894581970054975227690898426448900063153437654288789585481984 (-418046073227026662273777/108500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 675584886018276535493036878214115398065458533778406304998611972998025435997583407064332390099540439578192398039560186987381105471475774476490301313736091339821955193546105294139287227272287147068954969387482852235663644964864601698069718192095488 (-52408146428243019887043/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 588177140684076611070217078939426733055372665172265360462374420333681759014573828533065711612031860717265632404085510038040471724217316284102188126843599181515063068583796287809670258499880800803327145534202273940029178714295029005067244231340288 (-418765722530902625729057/108500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267852725951856769107961796473117296165344850489625551477140859288921613322535734634557010377028098840275021529735528174916378002104726217703343371506133160277767311890248498687595489425331567985565346430038560571375271612906217792325111846150274 (-12761653366768024744083/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592573043896502834145493916032416703976982853860036068659228570636067829334101541951288697712551380597057537065255058150170060259433855357485413937909067804249799600951372641104265485181028445217961654802736283140687640154622633953733995658510466 (-41933900292211566686163/10850000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1633869333578965479944406790881864909262913847240925253782337407653770599181306415150327464578368570108102317291696487745628382566135410388076386162525127851759817160664843817317618106584893185647802226291829082106301147163123953451581623200166151 (-52294036338360395715277/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1137728166090440074382745425693377649081743504986480875182576437144318583150863570020111514051697371591894860979360138630592746667052959765843494690917173820628673626902053684441973884812483529212110318338120390082336966464441680183224146732920962 (-41682022640554271392359/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 764518590827282111800455671541345624008600918826661559992650988670930011559249815854524173705348518092187719055835546312815091235633305746457420354454456877800205793315610070661506978674868337388241857384401053586211965257163688625066070743482498 (-83042139761370605179661/21700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 490505367617821667711955666007517025839961347135189778249964244779243872020627151679071360224336370265617308876118361842942435647728486832682404569244167896709847921588362579046841429845496404987844001319832435091114878031407482869942248681406733 (-418899081440245295452919/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1531146435392078235363963132395607783346645600152133867221476398900357648557439248107903995654469050501369107578556757534788627667845444924562791323094504838878390126359722026026032023003278896104472742007776775090255873186107113523769713260503311 (-52383194082493667190689/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2661517749183824178453324883233740586316315838164480180016431561145723249607861618189844276644328506926477190225162966290145154636611653368799874009716097116022017371673631197630962433940534126669534905736929538946769927812738166400485113459986562 (-104787384611116115969201/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 667271278554769644571897626708649325972711417602305856349115521885107969001900882319270969601293046216749245198630743077574245270559162973875282569245435760843609846602424311787728073360188595878057881034136650329135217778142671971102473739985026 (-3736449057386515264451/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990749447737078379851226702494723790455543403084020052158572405198254148685955234014149477076539960936031580847429967183367971924702906971362508620762083160915946021650564192662544271702751855412011932259800762397766737735962396476203228620099852 (-104872737187445520458833/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 615637482746833207312198934577327148111580700484673040490020894411093239123887875247737394580920312021465286470657411284129245618531340627886783160591515086969929023010622489535368251810370204644310472278631320568535232939106042624131148947435792 (-416298855604066830004599/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 966038828126080842674607596239526422515291133859117012472189026041357961955626683805178789518269889465838009009931640408674171170467901148517588069042954904964529143152762258768716818986492310152108315211763450237368530323766359146445695726268689 (-83807925225409341660929/21700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 627220501036961568187406372273343941556724927271996785156739481943650929930712752896018335075583658748032564009631032478788424596124385392282523015432206679967582578603901637800075509967843795090656746721640400530657006034323502977849134217474323 (-209712858504690309350941/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 543756573676633482568114781456021582050886633541223704096508146675461618371680537086306691925413225640046001938742082063907725518261057733920555545630309975212390702015665677826627184680309100654994548165056329975555453752180776150529095721754899 (-5190496500910151828783/1356250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 853675517838201122081611267429536625500298769897081264383719587826697953954687148549876022614368282891464636918920688559817025047659762057632294163371408411644569296520750286736248530037612876130801576646885682619251629020977013215866829034570006 (-104431871527535454620211/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186169988598743826614635664177703175553607709451086716257207302267615577447414357017046977955191010349077849223453311062684740208738352340918272596717065357073683711141556066116559262289027939171393316133052369594079703464712604878087034487398678 (-418747196729207094015861/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033610495472719225095638804988109467767286631459719342506235468989504786224659185780283142597609845520466087447022278376665590304639134981500437068326204896364338880089052668969423435988061400676187535009652363668463552309067828846575543519969558 (-103309429018886462675991/27125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1667191120797536933656549534604576472726274314227945152335221002431707812732809377743735685275566252830520007628432289976052201654817209566622540979327726946713608598814602913291904912395549574313710662930135252586297271764258556717505964898115714 (-104082495007800530879563/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2044278745532836565909425122797296823427403145348594337528340035079025147967814456960296320061639978182238247584493746916288482541515754306692288250010101141507072902146117585464081108033220026469756919335103144360357653120372684152939324448125058 (-25994339769722319322233/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054841230354007422311804415109990447290974077351134464575844569245257180888735042152722380240905449033557807592084718173908023672979811870098505075286969564577188582045045811307166881547716074009363971922713369782428815674723338869793648692142209 (-416876943422318452040519/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2388795906785175645585416695621880823593773724262948482598477122236548315940118754422797206701696977196220146686506747270800082945926252978856681537706176339886476090008089567225021904215508083255199635876164353716941460871370825378144087102918786 (-52153453957323402891989/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1951808570709787005415272144256432790753953513220609923003511311483879152343968205258251275824436666091364903364680941255660256551178847134081632321981213319817670585318173737258571570740001915505835669286881874380775054933361175207779338757112079 (-83758517767873067377343/21700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1836510083818733594036727531236323851664894069744388296386138330218973113678232566248617827922737296918681042423412994091504605904331449390001578098128010045171576101878710194993465754607620434716193396671494940483485020821184548682066607522795650 (-3253499478045401873501/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186397352262745612373219963704296133657426407783910806074151497987120904822514501671251724069400745631533178251834848410280373185264076146378377833214261602509254818506245511858999300316609753483946526165626496921184089911233812502590443113005342 (-416200399551546812406433/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1859344152258571281999487250337742163867311248137289592593643053252865966122513546228299106464028861868832353358763086992298089910074603832605343277368624700630370597049943343547714464898362826333430258364921929374555474639235383132442400218566786 (-103927219137985395616657/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1151566848637941164261785942271239203589690526461110850089668474450734285851543262019698322643551437887036993882698450785195804740000851976961992124934969583840374107009803159289645721604094047391804361237686484868991022971547799845907052371345537 (-209096338721830386738379/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1190517429821255788235719105788679690680943444062884367834444967745347274388213343984714123252544721476433128321787424033218495880554928176726281789899629092520158248342746058373085891704914354877871182782798130328705929197748167355374414978707725 (-41944021751244234977947/10850000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1444183753974341707264945615890597758053936494695862441939715708202607448538313207880022562744568186920954912508448757601362735986808570590207512185198695856303855427900737173173462080345426869243382868516605349537376463399667429479071438631592208 (-26180076788443492360333/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 966919787439162114297709093694234858887151610104399373138617182163583133258842563454203421578453639933862370096012052436976062142981134510370038983930429530011682348391563025807744637473766985180856614182247636352116958175459291670280485154115857 (-209714447355179081686431/54250000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264166954927151280089486113232711780248730318510196905575987909428016303274289119405837427443459967195434359984498401367496653203310508862438766255245487504140372353963535054088126662700015095121198240674925760852579711744071724154033034067615873 (-50989038540901373712591/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2381709370258907514356763655393431929971227723400639636315076057891922010078602891962028013148009199943913497261366664194378582425678194851020753671586076886076603846489940857381375393443979591513545933620468214574125100963932797721103163555418242 (-3298100785220491771569/875000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2076078297987789976619585518829887869826537236177330830236163678311536402128179823176116523895947792618161944983170802830508387121856185885220152120000653150278735411943761442244624211956003665423707190172574586839092373648613873830470734036250754 (-52334132794690765076483/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2131957587328823114270038749196394680874428243067461160650246550460062701007446814114837933625592135867365432216055080267863473725648663312365750481001450518223554206654144952833494873256702241361663674201278780689905989984540573154660964546543876 (-104791885156209902968523/27125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2150388291784479314872585080453692342333584596481676625518806737427513746836396012893493327945096405824825560077366805408445209324221426000828930719319949808225540182893059418127425930352247387106603979867145061647764604807782586181365429007069314 (-104540121671528378030309/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2463013329787746963659840562943688904823989115156523557794464787396121024760863585518051498092092299235881829283006669672423903971841261680182375836066579781541209498046244545520719420961655035809056137385530166382165342944581040944671760492658817 (-2603157337486688470893/678125000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1908810504765713968694537572514489199950960673728011943092147802221801100132738686443612319842609107097624377413638232982997006836351179825723928754152587320626990357028076027338480333526616698868698317441005946278511523295222565856758153877274917 (-104144253205557695365987/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1489980849211272597885615548819420647283257271797565841751214497749009330484134203224543162872289378730628908508713308097324846628600081488771052218754237254608095478565739618678167111952824989680805819368535640447923980754258788521908490398642305 (-209633529546099250907827/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2119893586403861204097896117219972030729732540191457107313432705289648847132680626549688243723889486384492564726548944130910763802334286864360945405030143960961354582146309027589469898596015603405825726005634395992306036849466383817591324851056770 (-209787443695348049050169/54250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1722980261709070070118328773729398333888597132212293567870623999579552231827737832849433390662020777088429806815533750922511196608811656882828564146537733781402843546391252750139234211054193306942014867880479379645144861063835197755116047270781058 (-103830208837224010002383/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1315997766375865586666396466539500535633254574765718259016881547862120661670586447562971541603969336975160295704729207212444263256613820879754339556423510855640788997921922836396565514306205693707820139588589104798891253621171672491017857147465856 (-415972221818136710312337/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 522313359278541276261011666544408585353203047449922209714249276657465962464600803924953342260046424242277240526269922899744797044447316881744282255074608599383592178481717111364735981853532086496928255685974389537497998461568966703673861491093633 (-209377501949195253853523/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339793446777713895080666582969064384723626617708642711808143143022445478920595535736633863593125577579569611817624224498421220542835959496773803021819306433442202837603007962295846214097438718777819470369778368715700569667183978679508370955460738 (-29820009993060070376631/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 994994264049959430889043389982870532139836864763384079126070237688175028656404248246913384573696944921256121714512050565961695105817204630106958586105384315382644299024092375702657351903463469733510443813075195040742471435269868685254039569670273 (-33510233928860929181/8680000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1426530315997949426109148055165195787460080558456679593400394815719421988456214000713917962479127960898249349745625383406556916459559320868281221881315740280365493276012317556863605344003574986074565739542852513843357642271599210160497576896573569 (-83538055167054891498861/21700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2096724293957182114734664855746214480094972999685001800277440349487903567586643071349001304868118830148239211706211826701025070091927561435122931421087618066325969571001818150487154057868803534530865225601057716357274625838011729985649974421856385 (-207269247606890831921803/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182023681780335320906388957762614445773336310611513664911999033279822054830498359522918596549727121147468032171941805703291080803693222983696761981504080810404611763460284884200213426499305532625045287837549698509415489402229999557634753485611289 (-2981809586056180423733/775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1586075402441769568168048715703311208093223697669981304943178890360879219833484862114343942066157344586753230021775557503495288630645740850733923843355039956741172191584480304600015909792030768864781857384856663898340080672038470856424339567018113 (-104874466110996028102331/27125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1797974013501375130940003257625416393174080004541851004350700577508783366485657075155938105046278628238140439097064473424236273919073788138380324466508007308941529211014993710960125537306328716333428753774240992806536710222811258896440817181266049 (-29963669754344313038089/7750000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤266) (j : Fin n) :
    Fin 266 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough266 : ∀ j : Fin 10,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet1 offset
    rwa [atIndex] at valid
  by_cases h266 : j.val<266
  · let offset : Fin 10 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough266 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 898417113274882954368812412874035466053024571646297986109233564245458106426423327797234876257997571498194931057364973516341457931234807937301488448893654642150129342952092071702660551278894581970054975227690898426448900063153437654288789585481984 (-418046073227026662273777/108500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 675584886018276535493036878214115398065458533778406304998611972998025435997583407064332390099540439578192398039560186987381105471475774476490301313736091339821955193546105294139287227272287147068954969387482852235663644964864601698069718192095488 (-52408146428243019887043/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 588177140684076611070217078939426733055372665172265360462374420333681759014573828533065711612031860717265632404085510038040471724217316284102188126843599181515063068583796287809670258499880800803327145534202273940029178714295029005067244231340288 (-418765722530902625729057/108500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3267852725951856769107961796473117296165344850489625551477140859288921613322535734634557010377028098840275021529735528174916378002104726217703343371506133160277767311890248498687595489425331567985565346430038560571375271612906217792325111846150274 (-12761653366768024744083/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592573043896502834145493916032416703976982853860036068659228570636067829334101541951288697712551380597057537065255058150170060259433855357485413937909067804249799600951372641104265485181028445217961654802736283140687640154622633953733995658510466 (-41933900292211566686163/10850000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1633869333578965479944406790881864909262913847240925253782337407653770599181306415150327464578368570108102317291696487745628382566135410388076386162525127851759817160664843817317618106584893185647802226291829082106301147163123953451581623200166151 (-52294036338360395715277/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1137728166090440074382745425693377649081743504986480875182576437144318583150863570020111514051697371591894860979360138630592746667052959765843494690917173820628673626902053684441973884812483529212110318338120390082336966464441680183224146732920962 (-41682022640554271392359/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 764518590827282111800455671541345624008600918826661559992650988670930011559249815854524173705348518092187719055835546312815091235633305746457420354454456877800205793315610070661506978674868337388241857384401053586211965257163688625066070743482498 (-83042139761370605179661/21700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 490505367617821667711955666007517025839961347135189778249964244779243872020627151679071360224336370265617308876118361842942435647728486832682404569244167896709847921588362579046841429845496404987844001319832435091114878031407482869942248681406733 (-418899081440245295452919/108500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 1531146435392078235363963132395607783346645600152133867221476398900357648557439248107903995654469050501369107578556757534788627667845444924562791323094504838878390126359722026026032023003278896104472742007776775090255873186107113523769713260503311 (-52383194082493667190689/13562500000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 2661517749183824178453324883233740586316315838164480180016431561145723249607861618189844276644328506926477190225162966290145154636611653368799874009716097116022017371673631197630962433940534126669534905736929538946769927812738166400485113459986562 (-104787384611116115969201/27125000000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 667271278554769644571897626708649325972711417602305856349115521885107969001900882319270969601293046216749245198630743077574245270559162973875282569245435760843609846602424311787728073360188595878057881034136650329135217778142671971102473739985026 (-3736449057386515264451/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990749447737078379851226702494723790455543403084020052158572405198254148685955234014149477076539960936031580847429967183367971924702906971362508620762083160915946021650564192662544271702751855412011932259800762397766737735962396476203228620099852 (-104872737187445520458833/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 615637482746833207312198934577327148111580700484673040490020894411093239123887875247737394580920312021465286470657411284129245618531340627886783160591515086969929023010622489535368251810370204644310472278631320568535232939106042624131148947435792 (-416298855604066830004599/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 966038828126080842674607596239526422515291133859117012472189026041357961955626683805178789518269889465838009009931640408674171170467901148517588069042954904964529143152762258768716818986492310152108315211763450237368530323766359146445695726268689 (-83807925225409341660929/21700000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 627220501036961568187406372273343941556724927271996785156739481943650929930712752896018335075583658748032564009631032478788424596124385392282523015432206679967582578603901637800075509967843795090656746721640400530657006034323502977849134217474323 (-209712858504690309350941/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 543756573676633482568114781456021582050886633541223704096508146675461618371680537086306691925413225640046001938742082063907725518261057733920555545630309975212390702015665677826627184680309100654994548165056329975555453752180776150529095721754899 (-5190496500910151828783/1356250000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 853675517838201122081611267429536625500298769897081264383719587826697953954687148549876022614368282891464636918920688559817025047659762057632294163371408411644569296520750286736248530037612876130801576646885682619251629020977013215866829034570006 (-104431871527535454620211/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186169988598743826614635664177703175553607709451086716257207302267615577447414357017046977955191010349077849223453311062684740208738352340918272596717065357073683711141556066116559262289027939171393316133052369594079703464712604878087034487398678 (-418747196729207094015861/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033610495472719225095638804988109467767286631459719342506235468989504786224659185780283142597609845520466087447022278376665590304639134981500437068326204896364338880089052668969423435988061400676187535009652363668463552309067828846575543519969558 (-103309429018886462675991/27125000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true packedTree8_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1667191120797536933656549534604576472726274314227945152335221002431707812732809377743735685275566252830520007628432289976052201654817209566622540979327726946713608598814602913291904912395549574313710662930135252586297271764258556717505964898115714 (-104082495007800530879563/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2044278745532836565909425122797296823427403145348594337528340035079025147967814456960296320061639978182238247584493746916288482541515754306692288250010101141507072902146117585464081108033220026469756919335103144360357653120372684152939324448125058 (-25994339769722319322233/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054841230354007422311804415109990447290974077351134464575844569245257180888735042152722380240905449033557807592084718173908023672979811870098505075286969564577188582045045811307166881547716074009363971922713369782428815674723338869793648692142209 (-416876943422318452040519/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2388795906785175645585416695621880823593773724262948482598477122236548315940118754422797206701696977196220146686506747270800082945926252978856681537706176339886476090008089567225021904215508083255199635876164353716941460871370825378144087102918786 (-52153453957323402891989/13562500000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 1951808570709787005415272144256432790753953513220609923003511311483879152343968205258251275824436666091364903364680941255660256551178847134081632321981213319817670585318173737258571570740001915505835669286881874380775054933361175207779338757112079 (-83758517767873067377343/21700000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1836510083818733594036727531236323851664894069744388296386138330218973113678232566248617827922737296918681042423412994091504605904331449390001578098128010045171576101878710194993465754607620434716193396671494940483485020821184548682066607522795650 (-3253499478045401873501/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186397352262745612373219963704296133657426407783910806074151497987120904822514501671251724069400745631533178251834848410280373185264076146378377833214261602509254818506245511858999300316609753483946526165626496921184089911233812502590443113005342 (-416200399551546812406433/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1859344152258571281999487250337742163867311248137289592593643053252865966122513546228299106464028861868832353358763086992298089910074603832605343277368624700630370597049943343547714464898362826333430258364921929374555474639235383132442400218566786 (-103927219137985395616657/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1151566848637941164261785942271239203589690526461110850089668474450734285851543262019698322643551437887036993882698450785195804740000851976961992124934969583840374107009803159289645721604094047391804361237686484868991022971547799845907052371345537 (-209096338721830386738379/54250000000000000000000:ℚ) true)))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 1190517429821255788235719105788679690680943444062884367834444967745347274388213343984714123252544721476433128321787424033218495880554928176726281789899629092520158248342746058373085891704914354877871182782798130328705929197748167355374414978707725 (-41944021751244234977947/10850000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1444183753974341707264945615890597758053936494695862441939715708202607448538313207880022562744568186920954912508448757601362735986808570590207512185198695856303855427900737173173462080345426869243382868516605349537376463399667429479071438631592208 (-26180076788443492360333/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 966919787439162114297709093694234858887151610104399373138617182163583133258842563454203421578453639933862370096012052436976062142981134510370038983930429530011682348391563025807744637473766985180856614182247636352116958175459291670280485154115857 (-209714447355179081686431/54250000000000000000000:ℚ) true))

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true packedTree15_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 false packedTree12_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 false packedTree7_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false packedTree2_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3264166954927151280089486113232711780248730318510196905575987909428016303274289119405837427443459967195434359984498401367496653203310508862438766255245487504140372353963535054088126662700015095121198240674925760852579711744071724154033034067615873 (-50989038540901373712591/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2381709370258907514356763655393431929971227723400639636315076057891922010078602891962028013148009199943913497261366664194378582425678194851020753671586076886076603846489940857381375393443979591513545933620468214574125100963932797721103163555418242 (-3298100785220491771569/875000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2076078297987789976619585518829887869826537236177330830236163678311536402128179823176116523895947792618161944983170802830508387121856185885220152120000653150278735411943761442244624211956003665423707190172574586839092373648613873830470734036250754 (-52334132794690765076483/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2131957587328823114270038749196394680874428243067461160650246550460062701007446814114837933625592135867365432216055080267863473725648663312365750481001450518223554206654144952833494873256702241361663674201278780689905989984540573154660964546543876 (-104791885156209902968523/27125000000000000000000:ℚ) true))))

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 true packedTree24_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 2150388291784479314872585080453692342333584596481676625518806737427513746836396012893493327945096405824825560077366805408445209324221426000828930719319949808225540182893059418127425930352247387106603979867145061647764604807782586181365429007069314 (-104540121671528378030309/27125000000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2463013329787746963659840562943688904823989115156523557794464787396121024760863585518051498092092299235881829283006669672423903971841261680182375836066579781541209498046244545520719420961655035809056137385530166382165342944581040944671760492658817 (-2603157337486688470893/678125000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1908810504765713968694537572514489199950960673728011943092147802221801100132738686443612319842609107097624377413638232982997006836351179825723928754152587320626990357028076027338480333526616698868698317441005946278511523295222565856758153877274917 (-104144253205557695365987/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1489980849211272597885615548819420647283257271797565841751214497749009330484134203224543162872289378730628908508713308097324846628600081488771052218754237254608095478565739618678167111952824989680805819368535640447923980754258788521908490398642305 (-209633529546099250907827/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2119893586403861204097896117219972030729732540191457107313432705289648847132680626549688243723889486384492564726548944130910763802334286864360945405030143960961354582146309027589469898596015603405825726005634395992306036849466383817591324851056770 (-209787443695348049050169/54250000000000000000000:ℚ) true)))

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 1722980261709070070118328773729398333888597132212293567870623999579552231827737832849433390662020777088429806815533750922511196608811656882828564146537733781402843546391252750139234211054193306942014867880479379645144861063835197755116047270781058 (-103830208837224010002383/27125000000000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1315997766375865586666396466539500535633254574765718259016881547862120661670586447562971541603969336975160295704729207212444263256613820879754339556423510855640788997921922836396565514306205693707820139588589104798891253621171672491017857147465856 (-415972221818136710312337/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 522313359278541276261011666544408585353203047449922209714249276657465962464600803924953342260046424242277240526269922899744797044447316881744282255074608599383592178481717111364735981853532086496928255685974389537497998461568966703673861491093633 (-209377501949195253853523/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339793446777713895080666582969064384723626617708642711808143143022445478920595535736633863593125577579569611817624224498421220542835959496773803021819306433442202837603007962295846214097438718777819470369778368715700569667183978679508370955460738 (-29820009993060070376631/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 994994264049959430889043389982870532139836864763384079126070237688175028656404248246913384573696944921256121714512050565961695105817204630106958586105384315382644299024092375702657351903463469733510443813075195040742471435269868685254039569670273 (-33510233928860929181/8680000000000000000:ℚ) true))

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1426530315997949426109148055165195787460080558456679593400394815719421988456214000713917962479127960898249349745625383406556916459559320868281221881315740280365493276012317556863605344003574986074565739542852513843357642271599210160497576896573569 (-83538055167054891498861/21700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2096724293957182114734664855746214480094972999685001800277440349487903567586643071349001304868118830148239211706211826701025070091927561435122931421087618066325969571001818150487154057868803534530865225601057716357274625838011729985649974421856385 (-207269247606890831921803/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182023681780335320906388957762614445773336310611513664911999033279822054830498359522918596549727121147468032171941805703291080803693222983696761981504080810404611763460284884200213426499305532625045287837549698509415489402229999557634753485611289 (-2981809586056180423733/775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1586075402441769568168048715703311208093223697669981304943178890360879219833484862114343942066157344586753230021775557503495288630645740850733923843355039956741172191584480304600015909792030768864781857384856663898340080672038470856424339567018113 (-104874466110996028102331/27125000000000000000000:ℚ) true))

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 false packedTree30_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 false packedTree29_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 true packedTree28_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 266 39 4 :=
  .leaf (decodeClippedLeaf 16 1797974013501375130940003257625416393174080004541851004350700577508783366485657075155938105046278628238140439097064473424236273919073788138380324466508007308941529211014993710960125537306328716333428753774240992806536710222811258896440817181266049 (-29963669754344313038089/7750000000000000000000:ℚ) true)

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 266 39 4 :=
  .split 1 true packedTree34_packet1 packedTree35_packet1

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree35OK_packet1⟩

private def packedTree37_packet1 : ClippedChartTree 266 39 4 :=
  .split 2 false packedTree27_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 266 39 4 :=
  .split 0 true packedTree26_packet1 packedTree37_packet1

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree37OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree38_packet1 from rfl]
  exact packedTree38OK_packet1

private theorem numeric310Collision219S1Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (63/20:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision219S1Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision219S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_219 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 219).1 (representativePattern 219).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 219 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  by_cases here : p≤(63/20 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Collision219S0Grouped4Support16 p K below here X ?_ failure cut
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (63/20 : ℝ)≤p := above.le
  apply physical310Collision219S1Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]]
  apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 219).1 (representativePattern 219).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_219

#print axioms solution
