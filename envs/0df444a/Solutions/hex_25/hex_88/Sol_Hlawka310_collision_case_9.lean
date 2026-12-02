-- Prove2me | solution 1 for Hlawka310.collision_case_9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:31:51.164096+00:00
-- url     : https://prove2.me/submissions/f42521b6-b4f2-4555-8dc9-9105debae196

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

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[615733873341203202689527584962386092211982104786957343984903702721051648284145042579923698110701156125032319463083424817866559252293186261234295435768357240983161991359988271196723928958521731121618779882610749987919702741480254445554028323855570673406649092874184998885244449161677590540334149050765059052955609706532851701247469549059205401052578549766174268955809969514186627539663621114167939796606670841728257,
  553638245920187132203253559011233750497384654285999617898495936759555248176296470747915709791661848172842714905412845983216330071941033804745108721490509047018762383581592834474744864022572462316065234446205095005969504290879931036691466318902174772869672229074082336164077649451803531580286616210054327111715501432780232028827773647731629225786862963446873930148019731886326433887955946135803443607275571373542084,
  630964722857437492968380840689563935313597787005119648136921639393942099393299537193189957848471393028057495313151682012090175133144811431719694284606913085452619606674841834681717516481568319863659953762916715825593578968351115242135861306044908185922719890342724456461425372379777231083970529639429088017514803572606575292410151990918280057073540479034225043851651025121873377447378052809488765158560150265390353,
  701567454593433088819258299556660524272885406551134633113256634579609138307203841313466858040087547544310272965412692105740587216411088106194505658741201943191201422394210610166151599224250458466462504209336943161526593293900973498195198901880218757659898603301612223640324295005081861500076131647585866127389489201509752366561623330595394476426736550172529549322132326666637639412267407521025755809506215807700550,
  445728449469081512393641428099428453879910120632405702221690885710120678940128244435141047652359511771239413159260137277695462400231820769030923499402173647128463337993060635502587595253214289673580647027368318348522887712414531429207766176272158250157483762976200849238049734256315898149404491611962165645536419468538141348582710098334625894995443547500655676947162823836134312407988530265103175171455085330209744,
  690039531815747584058323918032472312752152830283528455183731258919738514689367524434684420597993128233194962513051673094499146928443152592372081096400800661760544644668847307471678299834927008424023046517493721273075244221204539457150009666283865354208529786386499859660231224030065727870858557162598670755031523386418557318763916531707275989541603038464239781458275715390991788335459187663605980313337663323092746,
  445079292898036391259142359125617145897560589098657843628210160853332009718050752312503208976023373618154171066536500594337253745349534625769434543661876410091316029293938397195048118304233207414017117370102788523579964483211562158870885303331187479955398854063293411664787966030376351709820186413348468373917162992889146512809151372401376118848473841404122952084797361846108000925020313949767917168267583426506941,
  664411875452772505511126356143813672567273058351885706500914350032003520567787137909742922117676024459036806577953961937646308753261411679307477989441307977164049441799648714260265390877232315593765644648083083941494828326130011797607301042352208525390667654765182941517147407448670027754637745348948028926022838829680395619179678075472208830565483295691490330853235408281797438358997978529316866384774740005228678,
  623894423087794241549596985558153904552335330493442797144003876497883133611059993860340338642305396334643887614745524767501128925337504078817587977486043487784666830642787528099636268652765892507177677482770254451177557012052839915656630452549548603401467578865097184235523450058863076350601175985783251953376983653549948268970423304357814013338862408680733657657421602797279183125346158024925794385912287442980268,
  615396474259586392806707270471989529464090023051766095239129339023369296978973108177168393273599839735892697866929040612967768858187405346208821685538648295923128864073150564422470913571631392827921210997785176389137962941697473801596999039201373047143590137510712891837615187970724442588021809210227293661410940228372340746100864295356496168640773450105155740945140016749035777899389808728846648456055173705690196,
  671942434025317794889896187934445144452206556197908611264519001980192229901527005773129768487993219410688570922725405015717331521678726646481234238252717386959222409767156639504305929807238186004380905639704023886055498058233472354525268286960367842242359664845498223780667008814986367745348962119838939722213020160434286970868028496821116534876795015851677874949247061223205280382238360016392544162199787847791739,
  613469017400182609733889209820306536028598249836378676932092829645617814739152387951119279874079834969001017883628836676823461359129325903342273297675449353384325156384461569749352837724092322290001126527271335403301599771557146083952932531266884117640690326912872470525180805491042095751960141851264954699744461323402103174948201833682458593413885228854700406945985939889536494824042960412290336293680275976880818,
  456986032972369651053229393648467839826011228333068108895287419157536626655142975122023466544625053392484281942416482733509603009855036960120618011591595644220813865776878004172955522731008668591270050083474727452084206667675623146410472630199546342788791099415931069810395773745692268780387553114733053578620120124624347797126602374767865252596265668989600853897414042410020555428251511850982893023805025245851380,
  551776987438908177742238541382903546052422371398712185046748679330053102123765874732610548574199291030069240293871168075233493528512105996407621065541379312391122293624709369485254343258903528910241959802140231888122332863821834844123400843755933118511380196379242734915726473174035140833976993046213088155784419876447683777099917734077883619882827934088629776430879375127097124870381266450973825436171021587161805,
  741963232569460307731575587810365154217427812716213283340353771204124210033061677642784066516389561477911816478515537906331824206036784970234440411413549251203940499250841646677338996039326225570773816361762859742636312659844624571186811599449342067019482339531584345511568290687004752441858293358234389890959866873083269614386011617023933868458134807460313048937406181768417943815196311585467377697537892813261218,
  571769399575059314393917065668170245555752970396025792293809456751427475925944568649729739947407433467564490471099352891990100739994322722872604569323492680330968197040291244125834619091296792680214207504819999834988434172818078073503309346807395729127856253521856747760291463291280110551885512426147192630236119273889618223926261892542468901113732225982031370026754571442406924123443501153561247764573148574630728,
  1021158896940171929366311036274664274109938325966098574959119408808321086197000249375399249916430513815154000485188010699121431463600154045030881573652840155945964808738180180974051370468920980275045220479421493054469312068158739790662309655425859922440509052973069379860083656892177846177585855295807227889452219376187818694020206818567572001148373255673107276997139685948769290584048643773851232028556273563023587,
  827507763224429006991716324370374024490712674688949031086677138894210458147574852650302442874238284178049947765726669682265481400194675622411708160394727454301928762265382389389566194684880404017134783312648271344160203471630511447247113362465016663343088517086013047139701934304141745814076186508064385939821163310624852748699388535691727191336405684966826173007689447607917523120160414956375755707929146984091867,
  482514125123176264874828218682055051535120830568090425536470954769416584457958704675308642739244495526522521580371070504399063911730585303093373607060768637423409259676841862645537481503823039766542762582904610620433875628944642578030611346235053407721951071518220081069524275785150320289266529352687582548563146584669510976386657399074346224132976168634278402240583446472681654291806651263586243162876947682018750,
  690430298621749938808771725789332469056260652470147890528338168006626179386645105371690027651512072983068766979428921435018168068226180321752198618649241571904825314836186522599029677959986765601639566692424033319398862475597791197182922587292213484289335268981576127236521476987889405279089208066447158161072805623671853942317599946411993893674526673716624822233815513269498833603455235514451161665443305545756564,
  735711558838766841157296366635163868997028227325046546499268656842601087917083641487865446188488224845213772980457588492292150234610473861356588421797643292943881005639675527334179492458840914753421796469174394462861612651746544038195727328930508462500261293451586180697440985179357938624614100555233744453033793270029298881805361760195068373078305681401143249187555230984113201494966946741501769010118404315366434,
  614835169030448143412776146896752973325537243528350317177114771817404937433462839932711197469926509666940156419855611120951292386326051962402641979021627292465832995013609707797005432771605746804972271951699183911046010347950970790963378664620909016222188416616699629305895649061865909778912164889518215897927660518186922817746285458844886710053802730082635313710481585908727569006465698949844379213571998929932903,
  635928597561026211690833940051409913605516718422345675490373134396753293971062859343592597172349215782683697832299054330399424960776410390152444453420740366439729940400087364675046120763677065847002302840274860457347587102240947031320595181505785757740544860666026317575103838423213129408071129039871319453581195944065567977313806911083201044751050949441422443141879442768322737295430389312253658268538351208796139,
  651444027636150323531193968133345878518091980766177964456959263960664872171728671086438615346095396659103023297619978817119294251904600748069713811266066165884436749401162647454828915513135069928537744413890901209311787172430914695043510492503888122264731003149320557790158504634409457837644456057568751628552309574648859522622887446742309211873122935766821990915849835214084562457638892719734689827225343984227223,
  767428947655371776215303638805303312275857435401346017479528974505096350371951647200133502365793903435218002896325356992692960883398223821040450966939112779384579956727799101552102915266108185287194371234261025370893870825617076762623450833178174720078838936044340256810433802006826341790650431927295244141009938122485312089563997041958702840082318955561782552785633710285707835928417734711129031803140307843984264,
  679019582621822366945594315219055738104084646453021477754071533782074213989520182497763823170437705768284735526437000458534382242757409736414615315747289480931210412323570060353919447277309677425485157746096433671395963408304149986009036045085798963268969835934865819302242778423151174460341191176832403740745604617264259209867923402569659398382489174684627134850713647823992098120482385709727038177374917865771987,
  880153373745287659906072441260333239105350445533853138756401045853906238255658922207632363174965359886990211332231188045286096157433530603412270034809641556076232758105691185924086049102506097734973866206289887610348247445778880485050389859023191697226402332788896326418401172153487750537040314940289879507987190263397982833510983602191624920217750124923617995030578997127076698194369898452556701362940825044994124,
  216383212036870481308273371339002741526910057269323561736392401732066656465126192961397106440371330459964264795232277894788941942678621246559516589342450738710348712849718285517677141186240366058583792073617648478962070686459151263474222167671806312917869679626128127957699309979553715391938052432881722390324870990524721773520212261182125220319717416390236739289732743228904995797570465820515723923772221709183682,
  516060307889862222682239854236743701535863454299911021663161555400023059576071980791277540082696023933957240639627566459088858912982318965755082015733792807788713837187142299066035360657633864935410508844138600848480560893490770024883259942175222592266456869124139941214369776847780829544892274917462732237583729477817131774596240882922591507470199941970218838271722793593044841156642218657377908048575230096776515,
  508856621548633705486193632727993730197327761236969384356959788023415202816279468364757516977675727226177552411452997754306513598236519204446489468525285744619062703191455164341307100285992548611228273323681671783509363462987170777311718572497534440446011234268970639436196444170233185603936593224563875537562267264692481464575486804478847055081100756315550752196108280515500553362564811536206754481397071996554301,
  519169000684006559745371054262866980647378988361250275563047032319532118608571243398950899783102027955583383593975043460412979400612339618766062525557333313204130732051337996185278971835756652029211889179529936875235213344110938077140885277964433237089191124324500234775469210927782755092017390393424724510121828483014275578271377333573648744609207961481149319205739064312602333315255705349580685721534857045813909,
  734283054124305004686907675810043428707272253528692517022330064528093793647023187728974647533963096201283022588390876046096558803711230814860806720792628446037724941589336070285277004924119128741471997899052295848647813447638582143200159460217951650320497589809996128465823898847082553373625085938283015528864992848938065174284735662873490287667378353262942532065579282641126410678352019949925981535549246200652396,
  843666953059505536634533025757128687644648665978877557907786410184114283567973969502992111519784109923187976619483716512326901414503558795569328201241659389938075863800173924710895982065369853836836961529488153274962990516103252859953577437791903372911136108044546118902164897173364194726399577548006803965684555068774730205781311776575236226502099336192934247274734962600312333918254064471647269277672234613568084,
  576200965401985692643831638574620351768644705858743881032221081726445796620477320458730937516963920931889357061786127535225635965631903050962704247574566039248198232987241006102250621902459479827198803772398]

private def model : ClippedChartReplay 64 536 42 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 388259050134365512758196855085250146074827429840354261452028597854646822648177679562482590409590300805783752319503779050679703061734137602353357892187647876104007461358025644697568801177004424594744995042033464935376729962841037257208687782428928 (-376592379439228636023/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 836572711991148623411513906430766093287118853046075424463330095558837320754971433047870184948826062275267329900606953941444284464167554290788361297206792852241832453518898467908052509331431217937987978782543631095553194019080201855932325619544323 (-941140077602792379693/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795506040706337304819733230543237249640682901530669792728385767933887740637474192350296404745270979361079669780515458266592152803229194773759934071857583249913806753826846678221064488300302590338919910462373214816326387912565628183239021706727555 (-940417582057592094537/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1044115859373377592277665802172306934021670204930953044983729991291298811115093057412989965291492781958969206947482999449490590925363997244895550589052087980447682954508833690910366237484225656015883574702683439820647900023044657685836732412363008 (-74734111400031159/20000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1289548201532180419120959953708212733302063443624941971874380320686200550606691578238690783810844947604975052000050962371895962508131023833112580973109160483785796905069940277489983291043649930643968320164910646208189729997321984019428843169153280 (-1880729471093531678211/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2819320504293878359549453645518486880797609006805224537134440620224937970485141144719121024956669792448798936606944765021734214749294625284228180760495191693255501714558044910751605392883636792208722404509746469360436764547650762132813526842048642 (-1877413663817343639/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 12 7621545681292937943310494565335531407709841392307582159834738047099672250538710925868970535628254340819115133217858409056667135209770291170926965675857141489451929973893334928501670146 (-940900573528415196507/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 520831314930039572783254437345368928919417151807553940291652430277722629927960024541641426751921815499390791786418646809081544897866807966739392556513985181678352807006110504547797188521734867038881991008508895791632336083444169210361328873697546 (-470011391075164987323/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1442792326900105961652470789639772185452216640266713652861169335186496689118859495647432694602447727622607049920567538208261668551772546337705626635915620055963149823294480490501598988786018256052206857326510859856363917799194819188607590178013451 (-1878617782979001485661/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1248425462553492998164874722191237174762232293394485520062283790547609726436030677525599203365959300041966939231656976998917416585527933850407541374340509149224705793791953200732961895151630985054059702856872034597217717499447283666004134120460556 (-1881654478479565438179/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3228642066158728646417166295600133803218224701254083812687983177601896355071940893204860094539984901361306087376493391919923052488936865433764941834672890605158488871563357093004929891005092837073100637246756059090892712664900740577431955346526478 (-929660984748153778383/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2056425836168896101085134360878886228576950187399483885965438618165591581049261871514840326305334655692593233967771767878395062325475357953487483196385732908625211469146194699762771652277466531223601083024685305532132715356292154384962707852480643 (-1879107651200300945793/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2357279145864198152176451967260531880946619428040699424517659301037495579418311660100455197911071228607557699908023896884010073530449723385530668422230705587069122556044958802632438403745450779088663999116685832417368931060667066334772527704162576 (-1880865820667809306323/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 558986136312811639922817533123145419041161264942711548123765002553334201123504981160798932559813420654756249592573124787912846919668926325495216500887535179212270414224728936400806158367709415127270352983795959300549965554386338056861415811756302 (-375685455374346743643/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 527170434760403807366566135390670681066402948806721006884465302630678484533149557162413193222790415438461427950164417497231053540263616864693176846988908106437460638291550210067118526054736827271792887596740315115394898783076915549652555941892366 (-941413967701647734469/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1682378200888637021391352182582755097464836790725243296607656414442554764046189899258041322421162316422496989635776009259670996480540330574473371992010141627672010293490995880388067422736885771657416054140390748732104667083574234163498401741598851 (-469972954765092183381/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1804437194865895079480097940638511844577247985993186257824664565686094297709019873260492891306836134533604307773251188419563069716303540175124628586393146398344339986107025149430214819882352093099059070612166490651679538843929354261076915836449037 (-58603865716118917911/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 312592558198418243081649697632397318278995057269494235439558091127625927784653235049139485556288623230621608632066266911245958008743323528713846846945330670899241850942047289429036262914519702818419365310966246714640288548232361649860492132864272 (-1873714439326813041/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2356070672435964519275104944483242713128755491437650150020215984462957555229078707653428204804622734711369759899245122329512124208712836617685035424450383671131600594345833760959069924832468088548516349485562898943202525750696738282173904325607699 (-1880240616396167283/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2031435863218865033475835874343429181537523623785368182006293712454319316733525992488148010868902084078506075824935915688683208567554291656434552749278485529626403142834302233989910643051501350455973545342609756555086967725621430492244219841642772 (-1865161436536175419899/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2095488314969412431386398433538186632814934398473747401438267782348620036208734007947198854813640830229063897466910208894979021978136110605749666948534178139937620676011737902205354045197121218839049142026423253361872290069358740943378621602050325 (-1873372412443943295801/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1648493487389114320792575916983248431855387397484352628158467173245031055047443417252222190179367170843433334051867713735156042411513208736015216770979164658773384131506255993496703441386003236827217972938016246652269991772203434077416155745517844 (-1877913166956133411509/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1700473993900629406138449094072558955110166784820536829091944629817829815560211514979367755456599740103442001756742825344094817152678994855895403999275172976377346109665026105626583474391844285758643221668452025214403556585121328851184354368250133 (-470677081811937225333/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2859060880530449925877047075078548437982615436499942328133488719781198606881051629513239920449552471150718383451519265970408456276604650823166575593981796063689340691600661211256896552232978381281137727410601211728211284778069212342306526306467970 (-935617485606927639/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2184617840608521150261745451220391794322233958414485873155991252170600349445787297473907115026959819266219746939985729517421646643755433410213393606422941172549866701565252677724264703559494542394384816142074075166968048317749464591634313131229460 (-930534491456232831/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838894211541664151898592611657278665571574557896511214121167492854717421799113907360596993691526084451049448025572914612993238753611510009679940454307083731785694500490880467426444901215219708262265048910058660631895205004191517636742961631306005 (-234007371349772394723/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2006378220341112624038496509494549362070855547035479182382655625210977486688852546821304310906013449271882308093114047775781983001312635695646895101723889611507298207576336021749830255682525933646083312555605716253849330593298298694524113109549335 (-46503634892552090787/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2272628911014239428156421613162493172483282373606962177981793148473961681725211611055319089657500653131666468590029851948078511046960743711472007337706693591094102826577418975011628574001803032289956129612351268379520719608272601859828113343414552 (-941171236253665677/250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 260396982174511346931749417282478099929270681871039424622229658612745416680028835342408487760000279554349089103998887122644845405537395843852946193429359831999342424417960434061796384285216516878754462616059113762743310331443695108935298861637899 (-1825437536015147691/488281250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 402990543348725309222364062875283300688581699324733777255236432208136682690045809963320966466658576505457864234358011776170111939597452875600992725469349775219086117046059195189121948902046227533147223923038526805924501881182802563174401885737231 (-234760543963191934611/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 192372165013300970942947454343190385165319991644090146464800411992633379169266252133444823794834125001308552343763595776352839708271198439715117282624676367283851581190373322209716882112699410963556523087064449704392345460688154121146658998616338 (-453697966690677643143/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020677450031696452409203679841310286002300232802971094142677539614590263454733901363819968926599654098120013461228316063832914180478743890829244546783713540796230241207781001694558820836702340066978175324956699100520294387969159968723929187193101 (-1877706610400895257163/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 458144738214045873683643168219793211745515876340333339303283003318363615061252842890034697794138992891936953295855292597269707729265513108726308780986941803604688843387525566823690435690028227226903549056000029482894673570324984843615837037711489 (-469970136548790442269/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 35344924146167712052467456397716639672007539144136008620283235274990406060470207996617400989600700073195853866494986422950435687791816936028825155886838789645311803289290078211040508725765453899247747 (-56363055232247219151/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 908964140916365623602900115640243740100486465110119848222082864187316178826668737227103255145745153405075468747495714648011759776401464814344289915966867677260778233438560228853267122285451860605050632627679111801555923459258714903831223109320987 (-45708514091922641673/12500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1909288960848204718463326896767804822747585210863630439093254986823459728108708271428450215788348217666122042247714359316216618815888141818063956463828566595178926087466414856520435971157590604041159486372210536185515353844609718612285126597898371 (-469918349067767482053/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 372021471253842242484524542694552893349534346431410760582859148789893410087796449897157503355975864858191555660833317990756904734148077528039142019360421713847409532632985870631246514090895828361805229775797424114381036080817862472153173963014412 (-938837317436299214613/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554743913343687038997314453062052721847414152074194472732040255525945578130741143975392197436500916074037364384151953317638033105744673630889641091216597195005868766217630860834870372519210887051695716153945691007248758249063403160781088684777744 (-940927335933288211149/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1927348105827747992594265106973919852272322818736614345240964416935126994830683723131420633470929577975811096533731761528205307981912176885695711695883883891261398982854085213120734727081941470208082957353413447220175150910824634627949844276085012 (-187692440663107066803/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1944271448317602552543130017653379953195090952761555814945643242560648226880481490906667933102292812089965280654960466359780661833350899569157414768381474949776923440958819345628211043726831465573938310310934799094379556699684674562408777112830081 (-58797181237816152951/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2440746537466399184795513718143359803983622827248054331485664136184573662209433962895841947861768835705801246480328003765742003325573889098685237123913736334955796786448320721353392808333415391930494550484538176029327421207227293342848914068541569 (-468905776137106911/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 1242083767660111698876112203125265200099215941560092003314033506313104124074511176206835698452606396101380839266514268003848610368346717096051656241349088719837391595751812844451723155609981590339864 (-908734409478503153289/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2184048584923245220855864615662984156745741617231950413151294879428455909202615650567517425033427034845933176259508633320813712728795017427938420177841326346133387516622372424852810019139295535907002000965286115701210340565039306735365976322113812 (-186322030854341457/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2215981549760718812660228611446906734971282164215660572896760405044507759767163882957722492791950514963507280454876390941180818767302109599487377945822683670646319951656972612712492363338912954603033253505488466880453579007750272774300464258846849 (-23536121520661884507/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 19694362427843937562471414360758336893096280747572497615933534857050292700072323436929538769907468764133991376527735973570795342904461299304994448057170964446232579679782321573820256076873481064968322 (-177127544404481055183/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1169745210422403619177712522686076510114849152349809757401097751074374281889336250046934349773567872859874878462487059093174314987261358216494611700847580273773303777134420473497883697628595123878755482136718151687656153932048010638329440381075741 (-923795521745638436013/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2110623535620137719994671788316697592067610384333128301211540674415989151381226102422699702538704951016590952956523137744276323207729824638221843106712274445741438055362465710363438914438588335309883253250993107925156321438277457003007827754516759 (-1876102060264748457/500000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 532801442714313877428237001634715945579871093840174799316293556732521940099987396886127851636300403248279882490235177906138303086682532248862757965574307567433140893009590701431078992067541242411778372930015604696816691642910297137996154756919426 (-373049362553840070939/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1297106421938781592826135140091694879421980799445914201941236504789205516630629167933370378013620196734604279635285091553935447654923742260132975547607883671980124992443668140492611333058169314488632272098766800692628401901445028234729255098183943 (-58721553639178750233/15625000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 603140738103949603344064166286462230162879417658120517170517846320561958660533474570534776378448957825553710501454866119248036632770474446772405378797000315508841638818959518640107846247581318711033256850457667118200067651309303985051062951022851 (-941279747846689313907/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1343549637355485535350253595191635216541379472316795920762299187672825993623453426466124076823951833161052217492679177403365314265348628501584914243599861545771362005684140957530434770229558649962098278277794581132750671991551969475780941895860486 (-1880227158902190969069/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 573038273462958386437018928350896521910226114535180404469440129345491202034910198055047457917536152536636610881390014505711592336396591048029131386491878707752772080580197414074088871080175209704709465805339260601615970919237393779441835899273346 (-1880714287526783718357/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 617134946878710794518659962072807735116784349878640108141957647132558875262748258462817495587846793646260133394758260846016137715462434745669592823192186075733272639002955890064923389975198780891322842995571501505181582793476851520380688148705541 (-1878265207094457637431/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 565790975276222494952550415692182351365343587374930602135155820916404220881133010394758978665538254547510731222304300167004273711292240851678581930754779021845813118840745271144377807933731318200395755380812247316126962246691849500348288340336927 (-46911887061281479149/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 426586640812971324134816757840941066000982790507781231811419301018059968202883950795037144533257296032146737360267207584185246390232546563167645244656486108703501141520166852920410123139045638000663362378843951321868261316713106776361512672194848 (-938959229316524446047/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2279832215933877851310313609759857051925376677652711598526617473987030532965985081100440745159571756648888222093107762449493354756632187216219004225843777564681414648063928138389675803836753565245242432190993931573226578697689306094975336006328450 (-47058051061878475149/12500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 239758357486699012087877287437994015545954185769526115638705551314630807272867936701066610926597650948042148154744812760997322614261856805656623662478093938320223043744771018628044069101011497579540786916552310786454151979919849390209040035049728 (-470270554896989144853/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 875433848012109428102221321534606844727613278581415867593508733015540665916625489766442807967313552860425899876828822088754193700286462494805751137500498215487865983001653317755767525478806167358027549336195958050746816672285978911496041074884864 (-938182734789063631377/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 587506796858121234799784109639734551904879542379804502530540324098598824261949276212261007653141226638467594003755143027596376561653730783783426056985165950572286636712520199445317874034122967057469161125382432011085700085413820428797314156429442 (-44887538911962153/12500000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2520058297448759525476673316173722922805973614031849654709524267256142411376345769467051434829467110707111505631933665175272507064140263888306175592966757148058986163644632327330156185288055950469303149917722982105818810863194726251387089347051777 (-1862722570404103074417/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2054098360521713584629899339924857378552646507283953038061130400155944331888813466034656527337588618737770552107981012859338454029202628131219332165646865738938192196976453036528713672240198496153107318713702219792518744646974011087281635482402945 (-187312527086955051561/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2563427740540425485763469778713070811328601557213004786671181869548250063064719232143539795005843271563643651196760651659759147466455624799044422826644440910869454642761230451335621100814042213199007877496515647400291936182390690994925299021283591 (-75176650061179689/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1632050867064779715319604074444836972050717199010158519660680908518515384342314506356468367313024070763150340548868583127053180989649570879887193699307635830141980917746774237913958944020081529038866700063561825368976945430315495521749121587806471 (-1882162254674834159337/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2863866200759663495902906644476960846046797786397195152793086542272968837597688000646948308118988502663553500560457045110471522855901057649420239876716973515056274603405467992685349789875688909168789236469636121054423450269635257308831665880989952 (-456881530197627/122070312500000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2157829014483631978384907996030690823903402949110286696742143080722439362626273884017980127838876382403451643468236054078980047509610158308629115459711227121294146970355308191937282518865087820305361332938377631115290878022636945399600525388710144 (-373305466490689857/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926058287832818502471951320329041118286547969920006749625714984380454407693882584967113083482431432596861310493230135899367699281909108551971994913347321195253314199086581915238464462309103031914851619676770490346080754480600567390732797806919936 (-93545236150145968887/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2479015079751569447130253920543293111078303188193671969807776563719222579052591558947108566414090304715926686232083247770130432755732325634997739384514295417405387806138671167428087333949046991350384394335765923433410079782655078522852379425931520 (-74085263055049893/20000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2256601374588351751395284446507989117733384473543206937234469486844036086589365292475022479496870877532671508164968383822101422806264362674411019218200845310938701217541436534085528336269158892097320072276063746552514930896583639089930343749357698 (-94103937073651041/25000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 251943268267119941570271149202896404254869471458904606945777493086038016921229050170833594190076527041156367258610935532156264058554708062898588050151868003539186696811159641314934246970298540732384341494358517165329857079376408152370736491364608 (-3751598589985401819/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070064098928821186121291014239010203246714446567860478915487521750135747918314155520141714405468402295350991011331587893626279015814430282990173172066965248173980341711077076759585516805934245655623470242321778681528006264856087077545641919168768 (-936320836812628650447/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 551461438306894908779602475369335781621657590931293481214027731387816096988568097696729652190537536027371844772747396710562010252970353773778188108493368511633923305400315208329877337996073127551216476686585218553465755540084820444420114067751042 (-225256908745111032831/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1211426421656775927012993895904280182690185568204008247850810193511319782472330435035499900815736798255849468897130280689618826990217972965115768467705117739056615554050158457541749226966383061774709195046385634363307709397733597421129986375319808 (-234850932496674703929/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 500883428815451749209198656819848882913963867886479524580121038922458049573255905719645797843541842758094811855069434635789299108904118046361033599420770399244977151298627796465109855729582205521803141554738473047793899155630385062402089757905152 (-1877894969336817850959/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1015389766680286475387660088133892163832854178743340802141652426406658305123792881829781500372429263152586176561403181301560921646357752133236577426853857435767219296902810452540918453146268528545454516918811849882828913331394923426352845376893056 (-183019606457462946171/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 10038554550113895404394508649116170997114739535825291393103942522763587697241833482878206603447837921610700741693261956618000827556241949238022280177992159175567718516785114596349670617484709187231874 (-225347368477699168083/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1180434219886829428383913666841959774062441673476614041843688476496024910964287811941293237154052580718374461369307363355956804903761387704781266127615360548074188297671619420608661384344943676649115428648419803549141742556045343159732368041394306 (-1882929956194166512431/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 362181461517696337053320093398765501764962945699785451861659945076622460162991877467449000143570445459495384222490854304595667524910344955524863270669543180824768130205786325449322472053290073064160117518104092448360792868187886341574541194072322 (-1878114312869936225967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1473969540023634086485125460945771651551310901173100246196908560523850914315712704267742241111782712599814497019058805018443690032787366458919388706620335561415838629445540497045969398245291351005121895029455608079900180184938203182316408383819906 (-938434622634710878779/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1808443473381212237691252099556017205935702904467948817415652113682229466961477152414182982904388608459918966577329457030892482943256975487205712718262025706326897736413091015262073153982355291184634026413619918182964579185645344695045184332660992 (-1877810513027095257501/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2123804819666578360444738343242446551980073362421929972526863740009318111860882639652893294916259569314223479640195013128287288356199801589907300922637612876620532785126744521681320701093874622203620355473242348670918379933832039901039237245681792 (-93704391346790552103/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2481944578123702608953105074375002682910709908697349356373295982381482980080009396696903190309984272961785024990649226322295896658911044623646079608191931456798667521358671047027189303578894328152408591047441125546089661791699814213212152400871680 (-1875450089496601923/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 200803582747432385630709279805243784309650158780524241872568791153191090566315342919196953859528342373178458077691296226313098826617371935159133520663822633415043348212220944967177930966076659619713314579709177770121017912275534412335573749993602 (-72665098803893762133/20000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1956026428448691535294683219407248838974150644597295065324552281223611727005639290080704180548926431321032937557997009550043220382559638185372793344060953079251421781204186930639200264799769494049947436054502624524505551312684117873088499921355008 (-187089163299646191/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1513303818553084298724613328930764214618593417376962445955171661930341065197586781455578914893293473889264256436073763022233646964505502378714816520291258871086079999223538157929534105610759303515045486717789882447185116060053933271113196580135168 (-941077748858566532691/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 21391894323711302697928108533654695867969815334163573773474757919179450832507084211615411192258035066257212134541347473977888184151392170854587086793605954421414824028916265237914358285217448069787778 (-441053709420750766557/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1324298532702202694633751865276638859564749321334210964922014317380956725950295498254314773246210935370937992249029632924690674165908386948907690456968321648686933344305606819394941443971154056717225588991000478069729620998500831678329285062709376 (-463612082651870109/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2052540727978351164297075958416787281690218919393769009911711669206059200190172780204997438894942690530305375469879504958697745633034323666167235743607820780855511099284295351645090036213949619834435447511709685248513806943271904493887030020145280 (-117494461117383672531/31250000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 13 8426941319325318197209842353137256436862335248337170213018765062724101572978393722479221541452818833969866410645067016375855729404139454115702758272941293026601173642984916745816665694578840252088610 (-934776878656099743081/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1079778432221065971253376274493953794061010152261854249193303269892784261275130977282641490964963234024768599800923900974987323813265740305435138801857500870830082180185234410834286526085673874469608106074891738262376508320458184256081981944922403 (-187729156696814149449/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 739664035873487418708602341559736567350860956664117091987134440266951269977985734861816477812031849332387499201916785128062222597453404590401343651153577340765783387389968884487546723390929916275395193294298751665729518218522867811814449929421082 (-18736060669944157893/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 239666698335178416928025646522398035275624649282938293728325259768876078417023693253005780923868111739395119011515467497568577288571229322426459344723280398899399760243290869317878437579392258271596664753771889721625277676797032863421198446817408 (-1876575511135050937329/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 958248816077143543705662672518799382007700254210675250570102511609325697504176869093852569116976292631742304021097258318112663434243660110152309995523360548119256646778518377089638953618430288432964073793888978758551293280857632190014920815030401 (-1879776688209298634679/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 11282933205402923848672882601952531427588338903764646766067537085470339723025846965569739318503808805986764537559500700179848699467182668501428550326780533939703364395393628396519334016 (-225291670026990728817/62500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2240760308144202020489161846328551208172397514791926908122219711617388153933590824919650480900957333434628661321805270030767643432722264236538784218755189565489676565446177277390438632438803971801673055730922735645643650689159014889243857737113731 (-937687358305748139/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2082603028251156550397865433913236789078621508197243015798402034963315119592987691662283701313602764204045252825009096868445773224301131400857746048201108590668547316886966274451586653929382234081072910948860396941041608555263046329709457556308259 (-1882681140230843957967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2346177839522983143281073578120629461391600186142990769826556839304481157724646911853185549846329121045154089423753901630890173729584087577065296340290780223456156235267801688630450058606941102804222810295309198226635606833092034421080296616001819 (-940426718518591581261/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1120794847625867169835114648662390234674236564582108302847924431992108675396445809149749944938823619612945316093862530578932202890606067111341615739784444588973188027816511849104851975846116607483378236079679851448026850258389376744714393830465664 (-7165925607565923/1953125000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 857033253809126136751794519276561775522339117624575211689144950185299702881343352709658681337566980236078450729796799753086336925739639185847498377501439843220255405580975420432901643137268104863313140102639141892823880584837654549115282746404992 (-451107167530540449/125000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2262314899220868629909744041219859383892474662989966082593333513759916448678545524629560928766600932493143052068900064659183639978368744751397362472471722856380490017212676041659827855986922898729838538980756277306265577319293182227744145400561944 (-457431655885851/122070312500000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2096483281701137253718756612924017500816894627419248438877915569176769762783312010075526698986822319228584795712414081193443930525733715117302609778354758786308597393785048513286432573888656971913712830657679335843975070413978483210086977965555997 (-23524401976987881261/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2322893028935641173237997182145309985041087830038997322010324437335356992886033779850397283862213439337676672635208143872615211848532959500171073642251983728821501206686514801109024031044087972855323416282599201096486873736441671599835539052728599 (-9337181166807821049/2500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 267064736138077411414785534705181602432100381046874520740559770381536004368492142668987216561240852907906783069331815835729789949198503359981319290107827497554281764114545032392788918046424521176350697889326754157094099534229708974463137003503896 (-920077103931451599/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 857380251028950740059917222299292150811650778087092304976519752526016370741393138461865307951171451579510241652395015143291705639453414179042133478439714651356752829377352957605822378415117407042201150565215064444559731053280165661410478074093696 (-361579822892572731/100000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 15 126801956592087226129447195009963306992274698935317753706281259557999576260592918565386801825436413050827728500924454859443080640760447115677661170974370210192638022579605942083709139436385094797746762231754886079278685169047568514 (-469218361664749384449/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2006426329023368483242714483148600903807309739201902535365372103883564528972293893835762298403172809144720918697824686644159903784057913285614268540781782708127869455568224566360657028659647071893311836317462589956319392515488579630662709994979613 (-940354173736856703309/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 10528995825802260155353906266519465483750622398804899645676375714349704620651063216688767006324632592203219799939931917876613798077942150141205706298502276585988429764258353461558359037094392417792128 (-910948139854266309087/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 23904725796131395645914399685517116627101316175449338581666985358071173040157838251808857910340863346183290504923640841764619991770710200104502959703934975072527194965288787457161672138239100893954178 (-884246860942368439749/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 887362665363217782251226077041699532045371785288901411698080142590642849512158170019573699270136349042543005546009902702857580121764992625403998844751392277642798521004905705094303063464854092445039662029808680716900925454584814128834494094237975 (-941084133238938365361/250000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤536) (j : Fin n) :
    Fin 536 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough536 : ∀ j : Fin 24,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h536 : j.val<536
  · let offset : Fin 24 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough536 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 388259050134365512758196855085250146074827429840354261452028597854646822648177679562482590409590300805783752319503779050679703061734137602353357892187647876104007461358025644697568801177004424594744995042033464935376729962841037257208687782428928 (-376592379439228636023/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 836572711991148623411513906430766093287118853046075424463330095558837320754971433047870184948826062275267329900606953941444284464167554290788361297206792852241832453518898467908052509331431217937987978782543631095553194019080201855932325619544323 (-941140077602792379693/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795506040706337304819733230543237249640682901530669792728385767933887740637474192350296404745270979361079669780515458266592152803229194773759934071857583249913806753826846678221064488300302590338919910462373214816326387912565628183239021706727555 (-940417582057592094537/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1044115859373377592277665802172306934021670204930953044983729991291298811115093057412989965291492781958969206947482999449490590925363997244895550589052087980447682954508833690910366237484225656015883574702683439820647900023044657685836732412363008 (-74734111400031159/20000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 1289548201532180419120959953708212733302063443624941971874380320686200550606691578238690783810844947604975052000050962371895962508131023833112580973109160483785796905069940277489983291043649930643968320164910646208189729997321984019428843169153280 (-1880729471093531678211/500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2819320504293878359549453645518486880797609006805224537134440620224937970485141144719121024956669792448798936606944765021734214749294625284228180760495191693255501714558044910751605392883636792208722404509746469360436764547650762132813526842048642 (-1877413663817343639/500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 12 7621545681292937943310494565335531407709841392307582159834738047099672250538710925868970535628254340819115133217858409056667135209770291170926965675857141489451929973893334928501670146 (-940900573528415196507/250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 536 42 4 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 520831314930039572783254437345368928919417151807553940291652430277722629927960024541641426751921815499390791786418646809081544897866807966739392556513985181678352807006110504547797188521734867038881991008508895791632336083444169210361328873697546 (-470011391075164987323/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1442792326900105961652470789639772185452216640266713652861169335186496689118859495647432694602447727622607049920567538208261668551772546337705626635915620055963149823294480490501598988786018256052206857326510859856363917799194819188607590178013451 (-1878617782979001485661/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1248425462553492998164874722191237174762232293394485520062283790547609726436030677525599203365959300041966939231656976998917416585527933850407541374340509149224705793791953200732961895151630985054059702856872034597217717499447283666004134120460556 (-1881654478479565438179/500000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3228642066158728646417166295600133803218224701254083812687983177601896355071940893204860094539984901361306087376493391919923052488936865433764941834672890605158488871563357093004929891005092837073100637246756059090892712664900740577431955346526478 (-929660984748153778383/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2056425836168896101085134360878886228576950187399483885965438618165591581049261871514840326305334655692593233967771767878395062325475357953487483196385732908625211469146194699762771652277466531223601083024685305532132715356292154384962707852480643 (-1879107651200300945793/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2357279145864198152176451967260531880946619428040699424517659301037495579418311660100455197911071228607557699908023896884010073530449723385530668422230705587069122556044958802632438403745450779088663999116685832417368931060667066334772527704162576 (-1880865820667809306323/500000000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 558986136312811639922817533123145419041161264942711548123765002553334201123504981160798932559813420654756249592573124787912846919668926325495216500887535179212270414224728936400806158367709415127270352983795959300549965554386338056861415811756302 (-375685455374346743643/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 527170434760403807366566135390670681066402948806721006884465302630678484533149557162413193222790415438461427950164417497231053540263616864693176846988908106437460638291550210067118526054736827271792887596740315115394898783076915549652555941892366 (-941413967701647734469/250000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 536 42 4 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 536 42 4 :=
  .split 0 false packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1682378200888637021391352182582755097464836790725243296607656414442554764046189899258041322421162316422496989635776009259670996480540330574473371992010141627672010293490995880388067422736885771657416054140390748732104667083574234163498401741598851 (-469972954765092183381/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1804437194865895079480097940638511844577247985993186257824664565686094297709019873260492891306836134533604307773251188419563069716303540175124628586393146398344339986107025149430214819882352093099059070612166490651679538843929354261076915836449037 (-58603865716118917911/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 312592558198418243081649697632397318278995057269494235439558091127625927784653235049139485556288623230621608632066266911245958008743323528713846846945330670899241850942047289429036262914519702818419365310966246714640288548232361649860492132864272 (-1873714439326813041/500000000000000000:ℚ) true)))

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2356070672435964519275104944483242713128755491437650150020215984462957555229078707653428204804622734711369759899245122329512124208712836617685035424450383671131600594345833760959069924832468088548516349485562898943202525750696738282173904325607699 (-1880240616396167283/500000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 536 42 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2031435863218865033475835874343429181537523623785368182006293712454319316733525992488148010868902084078506075824935915688683208567554291656434552749278485529626403142834302233989910643051501350455973545342609756555086967725621430492244219841642772 (-1865161436536175419899/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2095488314969412431386398433538186632814934398473747401438267782348620036208734007947198854813640830229063897466910208894979021978136110605749666948534178139937620676011737902205354045197121218839049142026423253361872290069358740943378621602050325 (-1873372412443943295801/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1648493487389114320792575916983248431855387397484352628158467173245031055047443417252222190179367170843433334051867713735156042411513208736015216770979164658773384131506255993496703441386003236827217972938016246652269991772203434077416155745517844 (-1877913166956133411509/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1700473993900629406138449094072558955110166784820536829091944629817829815560211514979367755456599740103442001756742825344094817152678994855895403999275172976377346109665026105626583474391844285758643221668452025214403556585121328851184354368250133 (-470677081811937225333/125000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2859060880530449925877047075078548437982615436499942328133488719781198606881051629513239920449552471150718383451519265970408456276604650823166575593981796063689340691600661211256896552232978381281137727410601211728211284778069212342306526306467970 (-935617485606927639/250000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2184617840608521150261745451220391794322233958414485873155991252170600349445787297473907115026959819266219746939985729517421646643755433410213393606422941172549866701565252677724264703559494542394384816142074075166968048317749464591634313131229460 (-930534491456232831/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838894211541664151898592611657278665571574557896511214121167492854717421799113907360596993691526084451049448025572914612993238753611510009679940454307083731785694500490880467426444901215219708262265048910058660631895205004191517636742961631306005 (-234007371349772394723/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2006378220341112624038496509494549362070855547035479182382655625210977486688852546821304310906013449271882308093114047775781983001312635695646895101723889611507298207576336021749830255682525933646083312555605716253849330593298298694524113109549335 (-46503634892552090787/12500000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2272628911014239428156421613162493172483282373606962177981793148473961681725211611055319089657500653131666468590029851948078511046960743711472007337706693591094102826577418975011628574001803032289956129612351268379520719608272601859828113343414552 (-941171236253665677/250000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree15 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 536 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 260396982174511346931749417282478099929270681871039424622229658612745416680028835342408487760000279554349089103998887122644845405537395843852946193429359831999342424417960434061796384285216516878754462616059113762743310331443695108935298861637899 (-1825437536015147691/488281250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 402990543348725309222364062875283300688581699324733777255236432208136682690045809963320966466658576505457864234358011776170111939597452875600992725469349775219086117046059195189121948902046227533147223923038526805924501881182802563174401885737231 (-234760543963191934611/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 192372165013300970942947454343190385165319991644090146464800411992633379169266252133444823794834125001308552343763595776352839708271198439715117282624676367283851581190373322209716882112699410963556523087064449704392345460688154121146658998616338 (-453697966690677643143/125000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 536 42 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020677450031696452409203679841310286002300232802971094142677539614590263454733901363819968926599654098120013461228316063832914180478743890829244546783713540796230241207781001694558820836702340066978175324956699100520294387969159968723929187193101 (-1877706610400895257163/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 458144738214045873683643168219793211745515876340333339303283003318363615061252842890034697794138992891936953295855292597269707729265513108726308780986941803604688843387525566823690435690028227226903549056000029482894673570324984843615837037711489 (-469970136548790442269/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 35344924146167712052467456397716639672007539144136008620283235274990406060470207996617400989600700073195853866494986422950435687791816936028825155886838789645311803289290078211040508725765453899247747 (-56363055232247219151/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 908964140916365623602900115640243740100486465110119848222082864187316178826668737227103255145745153405075468747495714648011759776401464814344289915966867677260778233438560228853267122285451860605050632627679111801555923459258714903831223109320987 (-45708514091922641673/12500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1909288960848204718463326896767804822747585210863630439093254986823459728108708271428450215788348217666122042247714359316216618815888141818063956463828566595178926087466414856520435971157590604041159486372210536185515353844609718612285126597898371 (-469918349067767482053/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 372021471253842242484524542694552893349534346431410760582859148789893410087796449897157503355975864858191555660833317990756904734148077528039142019360421713847409532632985870631246514090895828361805229775797424114381036080817862472153173963014412 (-938837317436299214613/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554743913343687038997314453062052721847414152074194472732040255525945578130741143975392197436500916074037364384151953317638033105744673630889641091216597195005868766217630860834870372519210887051695716153945691007248758249063403160781088684777744 (-940927335933288211149/250000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 536 42 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1927348105827747992594265106973919852272322818736614345240964416935126994830683723131420633470929577975811096533731761528205307981912176885695711695883883891261398982854085213120734727081941470208082957353413447220175150910824634627949844276085012 (-187692440663107066803/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1944271448317602552543130017653379953195090952761555814945643242560648226880481490906667933102292812089965280654960466359780661833350899569157414768381474949776923440958819345628211043726831465573938310310934799094379556699684674562408777112830081 (-58797181237816152951/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2440746537466399184795513718143359803983622827248054331485664136184573662209433962895841947861768835705801246480328003765742003325573889098685237123913736334955796786448320721353392808333415391930494550484538176029327421207227293342848914068541569 (-468905776137106911/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 1242083767660111698876112203125265200099215941560092003314033506313104124074511176206835698452606396101380839266514268003848610368346717096051656241349088719837391595751812844451723155609981590339864 (-908734409478503153289/250000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 536 42 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2184048584923245220855864615662984156745741617231950413151294879428455909202615650567517425033427034845933176259508633320813712728795017427938420177841326346133387516622372424852810019139295535907002000965286115701210340565039306735365976322113812 (-186322030854341457/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2215981549760718812660228611446906734971282164215660572896760405044507759767163882957722492791950514963507280454876390941180818767302109599487377945822683670646319951656972612712492363338912954603033253505488466880453579007750272774300464258846849 (-23536121520661884507/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 19694362427843937562471414360758336893096280747572497615933534857050292700072323436929538769907468764133991376527735973570795342904461299304994448057170964446232579679782321573820256076873481064968322 (-177127544404481055183/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1169745210422403619177712522686076510114849152349809757401097751074374281889336250046934349773567872859874878462487059093174314987261358216494611700847580273773303777134420473497883697628595123878755482136718151687656153932048010638329440381075741 (-923795521745638436013/250000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2110623535620137719994671788316697592067610384333128301211540674415989151381226102422699702538704951016590952956523137744276323207729824638221843106712274445741438055362465710363438914438588335309883253250993107925156321438277457003007827754516759 (-1876102060264748457/500000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 536 42 4 :=
  .split 2 false packedTree23 packedTree34

private theorem packedTree35OK : packedTree35.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 536 42 4 :=
  .split 0 false packedTree6 packedTree35

private theorem packedTree36OK : packedTree36.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 536 42 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 532801442714313877428237001634715945579871093840174799316293556732521940099987396886127851636300403248279882490235177906138303086682532248862757965574307567433140893009590701431078992067541242411778372930015604696816691642910297137996154756919426 (-373049362553840070939/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1297106421938781592826135140091694879421980799445914201941236504789205516630629167933370378013620196734604279635285091553935447654923742260132975547607883671980124992443668140492611333058169314488632272098766800692628401901445028234729255098183943 (-58721553639178750233/15625000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 603140738103949603344064166286462230162879417658120517170517846320561958660533474570534776378448957825553710501454866119248036632770474446772405378797000315508841638818959518640107846247581318711033256850457667118200067651309303985051062951022851 (-941279747846689313907/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1343549637355485535350253595191635216541379472316795920762299187672825993623453426466124076823951833161052217492679177403365314265348628501584914243599861545771362005684140957530434770229558649962098278277794581132750671991551969475780941895860486 (-1880227158902190969069/500000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 536 42 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 573038273462958386437018928350896521910226114535180404469440129345491202034910198055047457917536152536636610881390014505711592336396591048029131386491878707752772080580197414074088871080175209704709465805339260601615970919237393779441835899273346 (-1880714287526783718357/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 617134946878710794518659962072807735116784349878640108141957647132558875262748258462817495587846793646260133394758260846016137715462434745669592823192186075733272639002955890064923389975198780891322842995571501505181582793476851520380688148705541 (-1878265207094457637431/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 565790975276222494952550415692182351365343587374930602135155820916404220881133010394758978665538254547510731222304300167004273711292240851678581930754779021845813118840745271144377807933731318200395755380812247316126962246691849500348288340336927 (-46911887061281479149/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 426586640812971324134816757840941066000982790507781231811419301018059968202883950795037144533257296032146737360267207584185246390232546563167645244656486108703501141520166852920410123139045638000663362378843951321868261316713106776361512672194848 (-938959229316524446047/250000000000000000000:ℚ) true))))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 536 42 4 :=
  .split 1 false packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2279832215933877851310313609759857051925376677652711598526617473987030532965985081100440745159571756648888222093107762449493354756632187216219004225843777564681414648063928138389675803836753565245242432190993931573226578697689306094975336006328450 (-47058051061878475149/12500000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 239758357486699012087877287437994015545954185769526115638705551314630807272867936701066610926597650948042148154744812760997322614261856805656623662478093938320223043744771018628044069101011497579540786916552310786454151979919849390209040035049728 (-470270554896989144853/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 875433848012109428102221321534606844727613278581415867593508733015540665916625489766442807967313552860425899876828822088754193700286462494805751137500498215487865983001653317755767525478806167358027549336195958050746816672285978911496041074884864 (-938182734789063631377/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 587506796858121234799784109639734551904879542379804502530540324098598824261949276212261007653141226638467594003755143027596376561653730783783426056985165950572286636712520199445317874034122967057469161125382432011085700085413820428797314156429442 (-44887538911962153/12500000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 536 42 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2520058297448759525476673316173722922805973614031849654709524267256142411376345769467051434829467110707111505631933665175272507064140263888306175592966757148058986163644632327330156185288055950469303149917722982105818810863194726251387089347051777 (-1862722570404103074417/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2054098360521713584629899339924857378552646507283953038061130400155944331888813466034656527337588618737770552107981012859338454029202628131219332165646865738938192196976453036528713672240198496153107318713702219792518744646974011087281635482402945 (-187312527086955051561/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2563427740540425485763469778713070811328601557213004786671181869548250063064719232143539795005843271563643651196760651659759147466455624799044422826644440910869454642761230451335621100814042213199007877496515647400291936182390690994925299021283591 (-75176650061179689/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1632050867064779715319604074444836972050717199010158519660680908518515384342314506356468367313024070763150340548868583127053180989649570879887193699307635830141980917746774237913958944020081529038866700063561825368976945430315495521749121587806471 (-1882162254674834159337/500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2863866200759663495902906644476960846046797786397195152793086542272968837597688000646948308118988502663553500560457045110471522855901057649420239876716973515056274603405467992685349789875688909168789236469636121054423450269635257308831665880989952 (-456881530197627/122070312500000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 536 42 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2157829014483631978384907996030690823903402949110286696742143080722439362626273884017980127838876382403451643468236054078980047509610158308629115459711227121294146970355308191937282518865087820305361332938377631115290878022636945399600525388710144 (-373305466490689857/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926058287832818502471951320329041118286547969920006749625714984380454407693882584967113083482431432596861310493230135899367699281909108551971994913347321195253314199086581915238464462309103031914851619676770490346080754480600567390732797806919936 (-93545236150145968887/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2479015079751569447130253920543293111078303188193671969807776563719222579052591558947108566414090304715926686232083247770130432755732325634997739384514295417405387806138671167428087333949046991350384394335765923433410079782655078522852379425931520 (-74085263055049893/20000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2256601374588351751395284446507989117733384473543206937234469486844036086589365292475022479496870877532671508164968383822101422806264362674411019218200845310938701217541436534085528336269158892097320072276063746552514930896583639089930343749357698 (-94103937073651041/25000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree43 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 251943268267119941570271149202896404254869471458904606945777493086038016921229050170833594190076527041156367258610935532156264058554708062898588050151868003539186696811159641314934246970298540732384341494358517165329857079376408152370736491364608 (-3751598589985401819/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070064098928821186121291014239010203246714446567860478915487521750135747918314155520141714405468402295350991011331587893626279015814430282990173172066965248173980341711077076759585516805934245655623470242321778681528006264856087077545641919168768 (-936320836812628650447/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 551461438306894908779602475369335781621657590931293481214027731387816096988568097696729652190537536027371844772747396710562010252970353773778188108493368511633923305400315208329877337996073127551216476686585218553465755540084820444420114067751042 (-225256908745111032831/62500000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1211426421656775927012993895904280182690185568204008247850810193511319782472330435035499900815736798255849468897130280689618826990217972965115768467705117739056615554050158457541749226966383061774709195046385634363307709397733597421129986375319808 (-234850932496674703929/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 500883428815451749209198656819848882913963867886479524580121038922458049573255905719645797843541842758094811855069434635789299108904118046361033599420770399244977151298627796465109855729582205521803141554738473047793899155630385062402089757905152 (-1877894969336817850959/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1015389766680286475387660088133892163832854178743340802141652426406658305123792881829781500372429263152586176561403181301560921646357752133236577426853857435767219296902810452540918453146268528545454516918811849882828913331394923426352845376893056 (-183019606457462946171/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 10038554550113895404394508649116170997114739535825291393103942522763587697241833482878206603447837921610700741693261956618000827556241949238022280177992159175567718516785114596349670617484709187231874 (-225347368477699168083/62500000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 536 42 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1180434219886829428383913666841959774062441673476614041843688476496024910964287811941293237154052580718374461369307363355956804903761387704781266127615360548074188297671619420608661384344943676649115428648419803549141742556045343159732368041394306 (-1882929956194166512431/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 362181461517696337053320093398765501764962945699785451861659945076622460162991877467449000143570445459495384222490854304595667524910344955524863270669543180824768130205786325449322472053290073064160117518104092448360792868187886341574541194072322 (-1878114312869936225967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1473969540023634086485125460945771651551310901173100246196908560523850914315712704267742241111782712599814497019058805018443690032787366458919388706620335561415838629445540497045969398245291351005121895029455608079900180184938203182316408383819906 (-938434622634710878779/250000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1808443473381212237691252099556017205935702904467948817415652113682229466961477152414182982904388608459918966577329457030892482943256975487205712718262025706326897736413091015262073153982355291184634026413619918182964579185645344695045184332660992 (-1877810513027095257501/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2123804819666578360444738343242446551980073362421929972526863740009318111860882639652893294916259569314223479640195013128287288356199801589907300922637612876620532785126744521681320701093874622203620355473242348670918379933832039901039237245681792 (-93704391346790552103/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2481944578123702608953105074375002682910709908697349356373295982381482980080009396696903190309984272961785024990649226322295896658911044623646079608191931456798667521358671047027189303578894328152408591047441125546089661791699814213212152400871680 (-1875450089496601923/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 200803582747432385630709279805243784309650158780524241872568791153191090566315342919196953859528342373178458077691296226313098826617371935159133520663822633415043348212220944967177930966076659619713314579709177770121017912275534412335573749993602 (-72665098803893762133/20000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 536 42 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1956026428448691535294683219407248838974150644597295065324552281223611727005639290080704180548926431321032937557997009550043220382559638185372793344060953079251421781204186930639200264799769494049947436054502624524505551312684117873088499921355008 (-187089163299646191/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1513303818553084298724613328930764214618593417376962445955171661930341065197586781455578914893293473889264256436073763022233646964505502378714816520291258871086079999223538157929534105610759303515045486717789882447185116060053933271113196580135168 (-941077748858566532691/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 21391894323711302697928108533654695867969815334163573773474757919179450832507084211615411192258035066257212134541347473977888184151392170854587086793605954421414824028916265237914358285217448069787778 (-441053709420750766557/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1324298532702202694633751865276638859564749321334210964922014317380956725950295498254314773246210935370937992249029632924690674165908386948907690456968321648686933344305606819394941443971154056717225588991000478069729620998500831678329285062709376 (-463612082651870109/125000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 2052540727978351164297075958416787281690218919393769009911711669206059200190172780204997438894942690530305375469879504958697745633034323666167235743607820780855511099284295351645090036213949619834435447511709685248513806943271904493887030020145280 (-117494461117383672531/31250000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 536 42 4 :=
  .split 2 false packedTree51 packedTree62

private theorem packedTree63OK : packedTree63.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 536 42 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 13 8426941319325318197209842353137256436862335248337170213018765062724101572978393722479221541452818833969866410645067016375855729404139454115702758272941293026601173642984916745816665694578840252088610 (-934776878656099743081/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1079778432221065971253376274493953794061010152261854249193303269892784261275130977282641490964963234024768599800923900974987323813265740305435138801857500870830082180185234410834286526085673874469608106074891738262376508320458184256081981944922403 (-187729156696814149449/50000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 536 42 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 739664035873487418708602341559736567350860956664117091987134440266951269977985734861816477812031849332387499201916785128062222597453404590401343651153577340765783387389968884487546723390929916275395193294298751665729518218522867811814449929421082 (-18736060669944157893/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 239666698335178416928025646522398035275624649282938293728325259768876078417023693253005780923868111739395119011515467497568577288571229322426459344723280398899399760243290869317878437579392258271596664753771889721625277676797032863421198446817408 (-1876575511135050937329/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 958248816077143543705662672518799382007700254210675250570102511609325697504176869093852569116976292631742304021097258318112663434243660110152309995523360548119256646778518377089638953618430288432964073793888978758551293280857632190014920815030401 (-1879776688209298634679/500000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 12 11282933205402923848672882601952531427588338903764646766067537085470339723025846965569739318503808805986764537559500700179848699467182668501428550326780533939703364395393628396519334016 (-225291670026990728817/62500000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 536 42 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2240760308144202020489161846328551208172397514791926908122219711617388153933590824919650480900957333434628661321805270030767643432722264236538784218755189565489676565446177277390438632438803971801673055730922735645643650689159014889243857737113731 (-937687358305748139/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2082603028251156550397865433913236789078621508197243015798402034963315119592987691662283701313602764204045252825009096868445773224301131400857746048201108590668547316886966274451586653929382234081072910948860396941041608555263046329709457556308259 (-1882681140230843957967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2346177839522983143281073578120629461391600186142990769826556839304481157724646911853185549846329121045154089423753901630890173729584087577065296340290780223456156235267801688630450058606941102804222810295309198226635606833092034421080296616001819 (-940426718518591581261/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1120794847625867169835114648662390234674236564582108302847924431992108675396445809149749944938823619612945316093862530578932202890606067111341615739784444588973188027816511849104851975846116607483378236079679851448026850258389376744714393830465664 (-7165925607565923/1953125000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 857033253809126136751794519276561775522339117624575211689144950185299702881343352709658681337566980236078450729796799753086336925739639185847498377501439843220255405580975420432901643137268104863313140102639141892823880584837654549115282746404992 (-451107167530540449/125000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 536 42 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2262314899220868629909744041219859383892474662989966082593333513759916448678545524629560928766600932493143052068900064659183639978368744751397362472471722856380490017212676041659827855986922898729838538980756277306265577319293182227744145400561944 (-457431655885851/122070312500000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2096483281701137253718756612924017500816894627419248438877915569176769762783312010075526698986822319228584795712414081193443930525733715117302609778354758786308597393785048513286432573888656971913712830657679335843975070413978483210086977965555997 (-23524401976987881261/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2322893028935641173237997182145309985041087830038997322010324437335356992886033779850397283862213439337676672635208143872615211848532959500171073642251983728821501206686514801109024031044087972855323416282599201096486873736441671599835539052728599 (-9337181166807821049/2500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 267064736138077411414785534705181602432100381046874520740559770381536004368492142668987216561240852907906783069331815835729789949198503359981319290107827497554281764114545032392788918046424521176350697889326754157094099534229708974463137003503896 (-920077103931451599/250000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 857380251028950740059917222299292150811650778087092304976519752526016370741393138461865307951171451579510241652395015143291705639453414179042133478439714651356752829377352957605822378415117407042201150565215064444559731053280165661410478074093696 (-361579822892572731/100000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 536 42 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 536 42 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 15 126801956592087226129447195009963306992274698935317753706281259557999576260592918565386801825436413050827728500924454859443080640760447115677661170974370210192638022579605942083709139436385094797746762231754886079278685169047568514 (-469218361664749384449/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2006426329023368483242714483148600903807309739201902535365372103883564528972293893835762298403172809144720918697824686644159903784057913285614268540781782708127869455568224566360657028659647071893311836317462589956319392515488579630662709994979613 (-940354173736856703309/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 10528995825802260155353906266519465483750622398804899645676375714349704620651063216688767006324632592203219799939931917876613798077942150141205706298502276585988429764258353461558359037094392417792128 (-910948139854266309087/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 23904725796131395645914399685517116627101316175449338581666985358071173040157838251808857910340863346183290504923640841764619991770710200104502959703934975072527194965288787457161672138239100893954178 (-884246860942368439749/250000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 536 42 4 :=
  .leaf (decodeClippedLeaf 16 887362665363217782251226077041699532045371785288901411698080142590642849512158170019573699270136349042543005546009902702857580121764992625403998844751392277642798521004905705094303063464854092445039662029808680716900925454584814128834494094237975 (-941084133238938365361/250000000000000000000:ℚ) true)

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 536 42 4 :=
  .split 1 true packedTree75 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 536 42 4 :=
  .split 0 true packedTree72 packedTree79

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 536 42 4 :=
  .split 0 false packedTree63 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 536 42 4 :=
  .split 1 false packedTree36 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Collision9S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision9S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision9S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_9 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 9).1 (representativePattern 9).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 9 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision9S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 9).1 (representativePattern 9).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False :=
  HlawkaSchatten.MiddlePrimal.exclude_collision310_9 p K ha hb X chart failure cut

#print axioms solution
