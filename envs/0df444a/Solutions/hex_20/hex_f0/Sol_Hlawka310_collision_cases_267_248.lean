-- Prove2me | solution 1 for Hlawka310.collision_cases_267_248
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:38:47.150339+00:00
-- url     : https://prove2.me/submissions/ee13414e-715a-42f6-bd5c-7663bdc878b4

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

private def supportWords_packet1 : Array ℕ := #[643891719441310797241757506106208683265730296297672569002183833364769619088065793297513194835378850580017037695012131067700372148834928927123778425522996821863006194405865418297942894871262923334344750032110194813469304605839718045580721134846512593842580045466938509309734006922897835961551216340411761127580133171181046850113219025480692677703462653292334553175641516921845655124853396832008170008314300501577169,
  650827009540567386717418194632852437944897350664239131174829445139177017230521544610871300719179043276636427705292008034691965068040700698689928679183009912128833543028947286574498140957675761828379043881619754654322554229597987173825191316155824053954231129975442128430352631982181661140913068803257905359816439987243141750102344526371694660494047676963545591424827455352018520389661491058910233678307306201056554,
  705081444937520389472757528326436875226404225096283454637930668341188560186544757039426702155630379162414493642857819140737828448328363761086862501387395198705563396198459197963922409799015857939891143263632537350869846497690433000230235486002653076117894937589701117375824981650278770414598950040283627498675886434798934646244502266381246125586215060655334465955216454878695584161052252975845453537833179031729223,
  717793991929562462311210050135026012326706647620693484138125696793728038796547660362842828250703980711710059226330749159808684880328702311576716648199129344025799552538265162804121794315879814669997597224810473511440970673252247609278593212647988852320302979822195388540174317362861075167784842458381202540194704926609986014857423423206377627328274258444494324994537082704268314525426190807755689115816996579048777,
  780591679826315251723347575996881026193414348574586419021624509157591190750852205768653424149901499007225966606566596652536215235748092994543958442986941148635467295938362226603503526603531831330328290510061494915984321995239089557804355588815857536483550605415377704503618803369348839863463305102757437265128413490015308186502678433773577287139517978715233462781897727167733109398052905836049603762933052142332121,
  660450888539646855076985111331315743566820247667139357867689906900616952144847744436594106443622454700484387277377277537473204175960333342962239340288342590146469518994889810605635606284582539794931596258566037751463463124496575248138491638690985218690349432444142230573926565344080963977463709310870421699150245082324512108713454778296707387891897913085419390654034850241976828897301029880192641867505793729452801,
  850458891182941042757816697726141286534884193428667562496462072265711097643296755967139513820510292564088985269500851797545319029799948335055260925581133418125924581244051354494526274212888507950719311120311610268884803746197683580245270561748235895150789669987047589560996226834988498181755994675389203114634855820021259292967854264241222269144683453254983011208842444486464815069621566162091613681848577022085934,
  867792486649548711135262179317833643991460353024747438466803887179544905747577459872281472044209596910565802634221363235645584122805317641083874534273419767294725907029691674901292017459734849124461655932567360910350789707284361944768589514064022978151293882850858910432651805817364124535181816682005947396589955851163789773810982546136975834969867835859261852866980677285963096125406220447436454545131198286757736,
  807410507031702688137191743395513972070676921234696607187537504660939313357797825507613756508912437351187651398299157412555355846192064566046659356817816136121218853013708609920912549674470728851283540041423336125325293837089738573282423105252099577218562676602556852060542882639490551266216509444221987662640460456198285578551122159998618319217742232180816608925207449400371758331202265658064659324085183988751216,
  1207746711771964228784181345666093736175512734107172916444417015238571356777674490852957995304804513045656775195808526918619639987187290969674641773163763705086225355671234234292197292245621720881538733127983596504667133925787818077600886008134744920810004609728396325055600120024674120860220667484729059748394113027322134845191426283060533370280500886958418718120619552666619752981415080583550399910866307756715818,
  819335328227549698505145339645618214084889253488267021794605105050506463122852903012493833759797528427201766790338405060954185089804863729347333552423025880056634736353751747782616133499937441817194736288517944293998119813238248969285144615326854714812132998258856072007495322563421902449610509912505989831231868214408946025851976710285664307190100918195524225680836465879286758688457776053785668616492756516298522,
  688421579109110122143071540979890335383400689098613277283829209686710808769348428694863103026545400069689054789905617805380585621733022315722396531283727597485533928742692513718600260321707536556485608550882583551463145529046388898734520242306339125563042983067771302487577452906518967298941088928641384627154372622437021240235813112826765989003191618104333946997624940760718926138905496302596849835310442249634376,
  689915409441412825614855758307946904410542569493881039159238714650201739152650883959067030347982463238151452049643282357189480913034468153930592800121967461943687354044364987656627784659403335518040633753472480260654542778433136058998118955802315326489132773804318424242568278476818246516227562610431763026176407911435719950022733135722951325100165643241411346863536460519421024978572488752716793379748042901067795,
  900406248803585286530136097166006614359247251058272853167547769301435815775637276880729893909059429145496085688454468923536821746670368222850715313965242534861213229066256196582711891921848712841976631488120516379770154565007493944316959214440407461443510203546269219057542031468838623974771965323994520428667430668886198647916933400519234047382487286013632293909571219930092474294948814161869442381262823989412139,
  663464205039663795668245295568883430202319519464094064333479297716853650064117033557235799238014406390004948812687945818029381734850108171957563030116071908690680092799628094691934148158475252076230933212155240529972000066499722819970322885873006095748174894208555078578582201728782436283361184912912185579107574490438903587516373197486803668901055384610473920026824438444143655680204625534276840936968227134234805,
  803130593158444394211725853080317485192237024878419607799576819326111353646101607599016450425768116381826218568208046069526290763461392556625222642240773537257415006388521228248711279733741776329883552422062557362957443954649860516687464883314814471128106965074606001765211967470586314985453055459236454483438627079855807371784648019429352182192140432206679585112387556420859834567448885891617086537504669588236187,
  727270691374171191653657893532429379530701658562273482627174680539976915198549700427892050102108002828234131649718416363318639213527931844665754233565639630959041172245434383663089251805974196035643862086495683118983397401217988169680961137844065901422252358689720792296388318497853232803901528521293666725050790992354127255952548518777448508358959204209720464786455198022559037834194438920464845376020904859352115,
  760255309995593065607242813767619180866216631358630721574518667888132909085214390924317407141385878063255446804804230825074088310640173048828008635534505290475745187847414783480016887412422530902449779898265323688982434661182627799090065125601005512545447389301987206466841177138458414118318036127656904994824951774984091230982349076385311303157986908148892166738134105290985272762877458325239778533570356406451568,
  928793659224894068455978007038222763675931176217518491211284889480315223520421593134550222535901375020639259218204905228367656627755806761138837509573318309253570045050377230919615159632037407441200099511317108108232818923197658903378352324753984898608963970606445312343348886062761669466682869996549490106849162512869017995137398074098693524137094071670074105529996976724680711855155993409583695279930712561776310,
  797438019591496059929173042489714202613218289591519428316187900818594340654541708293344203034529993908133044355518472608157329279559930726919883580207683069173777242427753773266593437018974511370062568087779406268385791228514744791208249957867871874653514673940505834351480939011278486273389169171740311921063943497215998455629485100170854995035354536231855259591965195562342293168087979305864106590014205319992665,
  998400478286464381235932408668669147258073772770576081809439332326642399628248564595678954909997909643484695927011141061401056079194368402914460247634537246310134139122276653599790774999661664151750351280585296532127235141739860552276263201457359372080296051798099458206469620725094350725461410016153650391724862015215370627467526767726470656324778571537024136401380032833339556521312788438772105931244565229961055,
  614376506040097250665613407199694436584413385361918495494062606973847708847742560183229590069173170512529513869980340118155093631844845472316585312510553872789649833620525272488150914895679179191193867130874639846272006681607943988782340601405623980570004292996743648476050419400790227008523634279945069317001303414757190535777802138300933569963924615241857344350286278500429872628361390541139664335012410527448589,
  618444040084827628214144689828336446915603172914495555372121473548602462351779964595351809521601377255775459927074042374687536511720518422421752826992726391930350009844061081064353378833268111480850184296983]

private def model_packet1 : ClippedChartReplay 64 360 30 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211088752586554643261635712604542818775477995437721636776476991117483160257876905988345755381746051704415932327048593647629330528322194273205739563898562387783480873420583611998923069809930216860626271935929787224521074875634865142129441449476225 (-462303338308679454609/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3231616182924312770633547872458030594152132612109167014625551383465219102207588539042421940657220748376216357259078389192839941203426281196183785059541786749748736797093872834675726760607252135331800207987581852877687283686750385713753912687566977 (-232629343235799318849/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3203915297450276979927181335962392427458408503004410640099385408052553617254697643191325171949448177722095052784924412296302914409689413982669663356080946944888419159970977123668868590619911144180202616614633217210776368275263909862676465558040705 (-1852585272158545695837/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2826932016722078741119095554329313601372034334786664239681067928440898766291014414429391102348497841155396628829416686230357264433339639729123857143540307223206570800436838408378139116040015905550474410129693648858812004780508965854105025178026240 (-375479015061843119673/100000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082508153977696196660895315997406720462639025653885644283043881342337068815334295905660267188717075077119336744713568218017505092108903089621033958862450102391490073407144912804430328323031038997955168706940267085786972154949196068612473858785409 (-177516589883087411019/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266225912758753739400232240366745445677465401478341429300126979071984652505989989685396012010610261905034320104614189201800409577095008093414559751080428481707448663659593944091129187699132399767234261441252289701708906669437213039995747047989377 (-940482963794272325469/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2772136774618084496472877589039796157622032208661886793897646692332841735164360478313133655647746595964453703129362642604152519258210332143865078762833568034890638697924250849689038378967777014536176320688255125727474614784744765121939410058641668 (-1878203028820993421391/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3061097941041659245196004188608162447671135176868643566517412456213155288946932470592578630185997460669706980399435189680018506713902700408809869931901117293081900354918010392808445346831894386147544185896826880900899613585328267570378131709526276 (-938088862167577233861/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269551376581701734768745956387275792540220773377873031206913686187033258690323229222621658226804201718542078127502323861392711003992087975647755883436046197063868182875347367736045322843081870351099014581196280095401602832462617148793250461417733 (-941440479217808256339/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2101931466243702628896189795413443387880240249707311931655122359260677773718847949856868088321469908974269785406283284460667552989055105951917604012208143683281636638476122953130778889628905484141422013057811194934979343979967020046547033248596098 (-117562701940960873119/31250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2760880723457550508984820287173584294547089216495327578141601231558027244964363716199847352045439253420132442884136992978481514998175049158265628070861263277557626864699225584632114225480184035340468284309895666440854381250342519735044850969379076 (-936489604821345191847/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2430886810203199785866699763199658886202469146732099893216460736131700953841221128815034593621330349598113235272602251461506155736727016913315751891457310864412405167652124142772814685205945439891605938185699298439492687120940743908529912070177030 (-1881917835303362753943/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2842610993112260393702927731786459928932000361078126344215461301392080577990569476486108868520198023424595421389317411233311021391415087026824872467902102458232413098189083444798044537593233180395812913059549732756249406531490903762443001745277194 (-93544889510199217467/25000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562888647201686530653970354348933320866939539208816895238149152785249944600915051638012025951121741670724112302162763493636026261936055261377207126523383522734638445370525033770607766959694241142729695817662154859432930838052419758192636652773505 (-936534550186005254121/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943886370484103651802784390450224403824009073177934960243764603598538547858285286461145328750189485087956229864164813815858376082536755413975174893009975241989271027876917614325295972021816563102627132989178916386691415353826267524169270774169729 (-1876192245900919275627/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238643124071587854396271033560583901653540550045826348422644145271835704424736860629679098240298267392732070019190660867812812746011042202828709361569596916631025647241721473365975375022695513689715321988386020478817878826443017146773323434369153 (-5828379567581897019/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3021493347458363913943854533425222727590290471239049310420780803488538943911879500285902482672134175116736750253523810829492300470424553744026346956450639166347263258010712249764285296608236872583264117722924544785845930678616881027207591846576257 (-936538310183972458053/250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3147204876575888709883776767465786390611412378651497535415718791434551927570559028899136960495046663227807233999149780079249633341434860279504517573375806754947068134889409065985111298113782509281208073342575489379656876346453106484781470535549188 (-23481075624286613679/6250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2874034636253559647617104478111862116321379590114760992588402323232023654733565142407774397929248436258570352143702470744741237535298620403840700679778866143639154199100742266961277578476320597087547458853550790184284598905997834231090258373419139 (-934035614543287097241/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2970449462552285669829741405012204660824879059142315208454757257016767358294712513895566586757429805247172334239136157358711930148449072442219480955134830666094745264286479334505725826054554743079023249682686745597325683678092442355830107996344451 (-376319887301496922233/100000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3127025876039179764954990409106684475460820984331021673442478097934112194571403082023796955068251795834305729996982407795589815006145356904922536225438942924259234089151960136035002641103771858368935849735257862144522256037954667256577681745420548 (-1883069121187880166423/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2781641716628978577333152418035784642506689061377106615237208131672380322568876793281378110629726337671306602096935926354891815263151840383573990025473757290017981797371289813029439253514473952139281720083897075263445347508139632983311557353238788 (-1874499800018004678717/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2983728891436159937932871207160819217815041958395223244596139809216229093784405264820297822646079062080051764248720807882072981452872073944257246496132241696942919379636369261890081507007017021082686074863748208092558315576981479066210648970920198 (-1882006761900774005373/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255489497879219112067164310762358257284404004659225762860422013610468288735988664329058711040862118515570373278012025780128757580272832977135649130290519827596681361493902209008134776612764762433968047245040120823932496289216651008579359446302986 (-468695749417928204571/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2762158950568015261137785698678313414863231725964675272666794956351273172968793946063647239024367299885768328363942720639073798451011152754598767295814227414855527871945879181160864832952304458165075535586795798606534790986192225347213510086287489 (-1874227671516336261621/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2366390857352071522127594964979059917965680002207772251549086117377996920025993889052984679012103738197460239929923489161697326746734205979818127409661849483359702507343206984437747589241294508831869520154154823472450904873104437754981734380380289 (-1878377755674843925671/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3153999583282992914838207557886581293693987359941309010268730918075596908318062757084272215538567608976438528106608929821482240402559988431531360342664519402789019854927909779068956718060233138367751968877400947781619074625706143984227290495406346 (-936927181708726047219/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3207795118113751994542092728354708740668796149213260087345484226724960693171824329029034535231169246280050364513911861195042633649932442290584909844355614666212193529863745775691946181703148606500636432083927445746677498192850528409244682204213377 (-934382397248254016229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019457817167451098167952381872429687724054618910697103007814415350145497952867437612197699015107357649489151339101330220766568045149394284516156003171222068227826936324506061079802810008276239400298210766461582979560763826328571948281884884713740 (-938986655117396906631/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3256247750098577091409185502752676508227695072172269968080388344229543623159832427802270020349187420675254439142726251532998264706247651666727386598881750893493652468596997695726855041554838558780843886479751851185709849543230934956666469654196353 (-46880490695184985983/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2671923081518607689129582456744272937928992274681923429579716055790204753567131022093610783815989632672331364796267254514797464976094753419120148361792388067934760743651380278445296056488562008599018176995870716432987975729760225390868987154731137 (-58824740702802618393/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1921962069263451736949688384011463208111998294146384731832037701742486490234854450445394413642138339029639330805087865119710954536112648749088332907836782347193799362815046328469231487029853744686300608006023378434008605166874590408971469545529612 (-470761060843671996741/125000000000000000000:ℚ) true))))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259785418271464667916333679367419595291345826815963232988164249232412549358693127596635566928574423995208479715273461311169103311613718850587459455602921175001602238005552540064154498170956361799510846572416623039640156310494333482509204767957123 (-93862846777773638199/25000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2719410492367342124384729956670538280785811397684033934169934282466420744328881029940357239943120349560861236447064927353438034220400711313699336737333855819310285336264193503540279465188090853273256266196022976759108943777713944464709017611583619 (-1874403916400024587251/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2720601826914729841142985763975402554834000130585539381209291234416706375531612017952283721842970743746598820292743934086933887193748231150537807015877014171285937461093254378974078749129196026137044864062288128218856445166828672221083951302271107 (-470341302361210158381/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2856179985732268765371038454112623614426661963570646306025748343619092473562602638721162828345610350040073959539055490675900933873156649514498110469351918876896153041185249217136091422465089745815745261026613250663251170520692793329358523403165827 (-187782500511412303437/50000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2677232852667827513181607736790808252686667857381407573609802429275570872763606462459356881491894100849028462844023439709232166489682154262787024655414284998206130158725892966161349656603647369796783204222700729661585933408349519987214847488094339 (-937734102211715674881/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2794788592679067929804982342565953867805545776053540313082877575631530924557515149336700560834187950132382085485883169016207500798660277336764104934651967090146594799907667065910288535778625784153039259668244021563755003612197021569057148398108939 (-7530740845132146141/2000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2981447883514556069231687036192013234936029872467448148520621381534129500050193213718547057971106838748191045873710155751305071105575587188691491399923275911078134696303180709780074204401220605982310679786029735145401826545635455290783955153866883 (-188150556248890443333/50000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3247365642310804986222949881961642991552623265671390441112454426322643558751437668049737528247320641780197349700547865122780264465940744465779289763278955911864273532244666941258734083988024734743628874414309251714841440598535536177714112871604353 (-187010461991465534379/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3244801530292048035102707503838580128474616359591450458930769195761807194709839187594762077291183534273049732275093821949911817107021899638658939942616221919038815365736042402488978349157617687936458074967869669450729885630181282352948626242588801 (-29197311648512471733/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102923842979839513199708322939421756083778797671822205456791557646048076133984052615144370129892151368864539973298057877307397558527699755065042194835965146820570869021806128858238278497015359413783428974173400725173714213477552417576096735867009 (-46740754688978434269/12500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3248745400359783207105337299067703615738102234085132365969406857229364357985104882600136407496035971227295289331266131388871886370543805331316405718260978560865968805065021809504948329430353122762210625776373477008240386514456681735658901897904409 (-467724797609276667903/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2299547841561363632051909664166900319287231443458203305122547076291442989232090033610969983932519796334530322718921585064370491918442733889159325323801623085027152954573719322104368369250738055190981951574143518810145249659708132725182888251474049 (-470706054557398670751/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3243646296791552223832925990709688633961572620829435130160355106833444784146531419079981094695256017187392350457466892555928690645663529273636468667871623478865116842113246451171922621866548749912036580359840463952544247030742271925297538114945305 (-466990675820187690399/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2461578039681069079096200022713645366959527856086960992990642496292495641216078598062226003656652482141048207997355722560888852653248069924043096789483557070642830837040007867072830050473374961011653198468310847755887205520687989711138198257848451 (-470673989053429770879/125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832057531878727856318763357327065444218087153598498857868938662311357481773541381845374804651160219156078916724629768965959933055501174904018968632369071431480396070324326932776507317891247276149430660139393367681868380887927589117943634819444867 (-1867049301231561792237/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1012949012928537725191452272439066206347501774955432324523214737922019178582500060775756616697404335422097532893971689968493655154350543410393630907996806645130809200737361977262068790640204581278439279394063476300032466752685852646775510898999579 (-1879427121430371039987/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3201040367399381557069917288386849871328331803775525576977184726473298468501925511283658580508786248171487151542745310335250699589379981037724687585372263254087177363958878405753508660458844120057355230412505206864632012742845189813073731260833921 (-921713320233343757583/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2520040481347696801891944012630837414940159708961903039148985846869001634198308985961734736731773676552665842887046180604208812538983169422682563062784312744113201902859321381064831382659694012442227270363685738000442401340653284498264482574491777 (-375490877104097724789/100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2370751374134135624426919812702222291358242939503938530327521341193098000647725804301742716837614266734233064702177306694566851951382112128435146147506806010031510135011756662094684428744674734286270240956395000318812118364910494941143606335299868 (-14669995401719042487/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2035482097726916790186364572383034256582621006455772292081441476088255186328917207259144616146144944975949182775492525611848809808594444723051892510382033837742777535175457818197733435991495495994206515986307537994504953344043237925660509316161665 (-292344401378875833/78125000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1937715670112032676221089988101938558871726734934095917922153160947926221441001054513186180852003667288660882338114452166876154842420801659183528627522874415001910253788933437759706082515280315118534765390515466406594677784390924147679491757343001 (-941089761038054641959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1677601558330870629058145778852115700817141715218785258342415658966871892517894456280000602525959840875809683486379018402159205063841573122091190724217143122822838857104757642381979314862292235128870121763811425613255064443231700889936854293315865 (-941208518696341516191/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1918987848310142130118077646343013271467538742522280667412054637076421279307445266539209121107113861128632571824409368799740548325457215739490357854280799646417452048197905228194067295588556654959514509930363408270683520923655003165666308247425153 (-7345188119111294787/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775518771631504890220095371025297009970414411069940277762856496301754075735977544402689635692788342906538483485194414550346517866561970311910900888755600257508136207428029694021366319704441722112857520793459529500968548883193120823744401866916123 (-235287678417282985767/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 947556290276981033026789352155170359132133993011932836177950959240794008542647017856982537737268826591150675010428005970945628451538996132759726483442727956548315750108210015807542310682582577293686031415911420916619725924947434986518959582249243 (-1880575591680811958649/500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3217616868951001290895381600061225494812431421237332874679339425113103829387014966507302047909898649764402545193321137494269282290125733939241920871216015534918673259479503629426923895132680334132675836946315738964026518348895939205554731889770625 (-463243193048535848331/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203500146760416808939823780000033022179229149128393334975259933167724761328741589026570120626272969401297902291539409961158534702469876813644678983728427334285661183867276063038179449669742424092894798135279387225882988147011312186014181671993610 (-941025479184357018189/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1993137419056471988959200511969109227499052971573331717325452651409600452324620601956941252912155968564971251237078341058058006173760870386458782834623484982697315317054798794828857489517199784041277762408948221349267294248530195947659100176675100 (-470314845782353789299/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2132168020487429443630329951279209302560377213576414577326087520343850103417078611362539301695599900893028719495093071801869790329836827976052532181091394872302330857735313130584045021934824740625064631254562512822457517903051375527278432871215234 (-932900908572515232399/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1721908456529778745561915015873434265791524698788633994860233700777353068270236573693141138726632663629812905611115157847502739093122726973674452819466073487393757124869682337453286244647038813381862247697795653254954706636513040021398893079093532 (-58844661771194394177/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705428354671190692151760896613603913353553187712909640947745782298218472821932796769454972200247208750310642387065716312767423593429843661272574116603473532682107254606793118191088768978908761127411359308863786485040883487811990871018287224750363 (-235252144095808765017/62500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1561648824617453537844156852897842900654481037098083140555795823632267630669564850424494215051148218670667073921532691593186727122230390603934796838242701344324722773939572272242070099734396116433663919240256114955074596899407280148857069785125148 (-23512787124558580587/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1008897152283308439198750235730470673203408339911274594085985120847986305604957920898633949401654447851154012531959601547135563195863665451541565484645567892078428228321390032998278100067386273765550653940054518709110678805594470768020092429959451 (-187838894575349567649/50000000000000000000:ℚ) true))))))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤360) (j : Fin n) :
    Fin 360 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough360 : ∀ j : Fin 40,((model_packet1.core.support (supportIndex_packet1 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320_packet1 offset
    rwa [atIndex] at valid
  by_cases h360 : j.val<360
  · let offset : Fin 40 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet1 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough360 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3211088752586554643261635712604542818775477995437721636776476991117483160257876905988345755381746051704415932327048593647629330528322194273205739563898562387783480873420583611998923069809930216860626271935929787224521074875634865142129441449476225 (-462303338308679454609/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3231616182924312770633547872458030594152132612109167014625551383465219102207588539042421940657220748376216357259078389192839941203426281196183785059541786749748736797093872834675726760607252135331800207987581852877687283686750385713753912687566977 (-232629343235799318849/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3203915297450276979927181335962392427458408503004410640099385408052553617254697643191325171949448177722095052784924412296302914409689413982669663356080946944888419159970977123668868590619911144180202616614633217210776368275263909862676465558040705 (-1852585272158545695837/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2826932016722078741119095554329313601372034334786664239681067928440898766291014414429391102348497841155396628829416686230357264433339639729123857143540307223206570800436838408378139116040015905550474410129693648858812004780508965854105025178026240 (-375479015061843119673/100000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3082508153977696196660895315997406720462639025653885644283043881342337068815334295905660267188717075077119336744713568218017505092108903089621033958862450102391490073407144912804430328323031038997955168706940267085786972154949196068612473858785409 (-177516589883087411019/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266225912758753739400232240366745445677465401478341429300126979071984652505989989685396012010610261905034320104614189201800409577095008093414559751080428481707448663659593944091129187699132399767234261441252289701708906669437213039995747047989377 (-940482963794272325469/250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2772136774618084496472877589039796157622032208661886793897646692332841735164360478313133655647746595964453703129362642604152519258210332143865078762833568034890638697924250849689038378967777014536176320688255125727474614784744765121939410058641668 (-1878203028820993421391/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3061097941041659245196004188608162447671135176868643566517412456213155288946932470592578630185997460669706980399435189680018506713902700408809869931901117293081900354918010392808445346831894386147544185896826880900899613585328267570378131709526276 (-938088862167577233861/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269551376581701734768745956387275792540220773377873031206913686187033258690323229222621658226804201718542078127502323861392711003992087975647755883436046197063868182875347367736045322843081870351099014581196280095401602832462617148793250461417733 (-941440479217808256339/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2101931466243702628896189795413443387880240249707311931655122359260677773718847949856868088321469908974269785406283284460667552989055105951917604012208143683281636638476122953130778889628905484141422013057811194934979343979967020046547033248596098 (-117562701940960873119/31250000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 360 30 4 :=
  .leaf (decodeClippedLeaf 16 2760880723457550508984820287173584294547089216495327578141601231558027244964363716199847352045439253420132442884136992978481514998175049158265628070861263277557626864699225584632114225480184035340468284309895666440854381250342519735044850969379076 (-936489604821345191847/250000000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 360 30 4 :=
  .leaf (decodeClippedLeaf 16 2430886810203199785866699763199658886202469146732099893216460736131700953841221128815034593621330349598113235272602251461506155736727016913315751891457310864412405167652124142772814685205945439891605938185699298439492687120940743908529912070177030 (-1881917835303362753943/500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 360 30 4 :=
  .leaf (decodeClippedLeaf 16 2842610993112260393702927731786459928932000361078126344215461301392080577990569476486108868520198023424595421389317411233311021391415087026824872467902102458232413098189083444798044537593233180395812913059549732756249406531490903762443001745277194 (-93544889510199217467/25000000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562888647201686530653970354348933320866939539208816895238149152785249944600915051638012025951121741670724112302162763493636026261936055261377207126523383522734638445370525033770607766959694241142729695817662154859432930838052419758192636652773505 (-936534550186005254121/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943886370484103651802784390450224403824009073177934960243764603598538547858285286461145328750189485087956229864164813815858376082536755413975174893009975241989271027876917614325295972021816563102627132989178916386691415353826267524169270774169729 (-1876192245900919275627/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238643124071587854396271033560583901653540550045826348422644145271835704424736860629679098240298267392732070019190660867812812746011042202828709361569596916631025647241721473365975375022695513689715321988386020478817878826443017146773323434369153 (-5828379567581897019/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3021493347458363913943854533425222727590290471239049310420780803488538943911879500285902482672134175116736750253523810829492300470424553744026346956450639166347263258010712249764285296608236872583264117722924544785845930678616881027207591846576257 (-936538310183972458053/250000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree5_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true packedTree4_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3147204876575888709883776767465786390611412378651497535415718791434551927570559028899136960495046663227807233999149780079249633341434860279504517573375806754947068134889409065985111298113782509281208073342575489379656876346453106484781470535549188 (-23481075624286613679/6250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2874034636253559647617104478111862116321379590114760992588402323232023654733565142407774397929248436258570352143702470744741237535298620403840700679778866143639154199100742266961277578476320597087547458853550790184284598905997834231090258373419139 (-934035614543287097241/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2970449462552285669829741405012204660824879059142315208454757257016767358294712513895566586757429805247172334239136157358711930148449072442219480955134830666094745264286479334505725826054554743079023249682686745597325683678092442355830107996344451 (-376319887301496922233/100000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3127025876039179764954990409106684475460820984331021673442478097934112194571403082023796955068251795834305729996982407795589815006145356904922536225438942924259234089151960136035002641103771858368935849735257862144522256037954667256577681745420548 (-1883069121187880166423/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2781641716628978577333152418035784642506689061377106615237208131672380322568876793281378110629726337671306602096935926354891815263151840383573990025473757290017981797371289813029439253514473952139281720083897075263445347508139632983311557353238788 (-1874499800018004678717/500000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2983728891436159937932871207160819217815041958395223244596139809216229093784405264820297822646079062080051764248720807882072981452872073944257246496132241696942919379636369261890081507007017021082686074863748208092558315576981479066210648970920198 (-1882006761900774005373/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255489497879219112067164310762358257284404004659225762860422013610468288735988664329058711040862118515570373278012025780128757580272832977135649130290519827596681361493902209008134776612764762433968047245040120823932496289216651008579359446302986 (-468695749417928204571/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2762158950568015261137785698678313414863231725964675272666794956351273172968793946063647239024367299885768328363942720639073798451011152754598767295814227414855527871945879181160864832952304458165075535586795798606534790986192225347213510086287489 (-1874227671516336261621/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2366390857352071522127594964979059917965680002207772251549086117377996920025993889052984679012103738197460239929923489161697326746734205979818127409661849483359702507343206984437747589241294508831869520154154823472450904873104437754981734380380289 (-1878377755674843925671/500000000000000000000:ℚ) true))))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3153999583282992914838207557886581293693987359941309010268730918075596908318062757084272215538567608976438528106608929821482240402559988431531360342664519402789019854927909779068956718060233138367751968877400947781619074625706143984227290495406346 (-936927181708726047219/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3207795118113751994542092728354708740668796149213260087345484226724960693171824329029034535231169246280050364513911861195042633649932442290584909844355614666212193529863745775691946181703148606500636432083927445746677498192850528409244682204213377 (-934382397248254016229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2019457817167451098167952381872429687724054618910697103007814415350145497952867437612197699015107357649489151339101330220766568045149394284516156003171222068227826936324506061079802810008276239400298210766461582979560763826328571948281884884713740 (-938986655117396906631/250000000000000000000:ℚ) true)))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3256247750098577091409185502752676508227695072172269968080388344229543623159832427802270020349187420675254439142726251532998264706247651666727386598881750893493652468596997695726855041554838558780843886479751851185709849543230934956666469654196353 (-46880490695184985983/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2671923081518607689129582456744272937928992274681923429579716055790204753567131022093610783815989632672331364796267254514797464976094753419120148361792388067934760743651380278445296056488562008599018176995870716432987975729760225390868987154731137 (-58824740702802618393/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1921962069263451736949688384011463208111998294146384731832037701742486490234854450445394413642138339029639330805087865119710954536112648749088332907836782347193799362815046328469231487029853744686300608006023378434008605166874590408971469545529612 (-470761060843671996741/125000000000000000000:ℚ) true)))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true packedTree14_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true packedTree13_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 false packedTree10_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 360 30 4 :=
  .leaf (decodeClippedLeaf 16 3259785418271464667916333679367419595291345826815963232988164249232412549358693127596635566928574423995208479715273461311169103311613718850587459455602921175001602238005552540064154498170956361799510846572416623039640156310494333482509204767957123 (-93862846777773638199/25000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2719410492367342124384729956670538280785811397684033934169934282466420744328881029940357239943120349560861236447064927353438034220400711313699336737333855819310285336264193503540279465188090853273256266196022976759108943777713944464709017611583619 (-1874403916400024587251/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2720601826914729841142985763975402554834000130585539381209291234416706375531612017952283721842970743746598820292743934086933887193748231150537807015877014171285937461093254378974078749129196026137044864062288128218856445166828672221083951302271107 (-470341302361210158381/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2856179985732268765371038454112623614426661963570646306025748343619092473562602638721162828345610350040073959539055490675900933873156649514498110469351918876896153041185249217136091422465089745815745261026613250663251170520692793329358523403165827 (-187782500511412303437/50000000000000000000:ℚ) true)))

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2677232852667827513181607736790808252686667857381407573609802429275570872763606462459356881491894100849028462844023439709232166489682154262787024655414284998206130158725892966161349656603647369796783204222700729661585933408349519987214847488094339 (-937734102211715674881/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2794788592679067929804982342565953867805545776053540313082877575631530924557515149336700560834187950132382085485883169016207500798660277336764104934651967090146594799907667065910288535778625784153039259668244021563755003612197021569057148398108939 (-7530740845132146141/2000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2981447883514556069231687036192013234936029872467448148520621381534129500050193213718547057971106838748191045873710155751305071105575587188691491399923275911078134696303180709780074204401220605982310679786029735145401826545635455290783955153866883 (-188150556248890443333/50000000000000000000:ℚ) true)))

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 false packedTree21_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 360 30 4 :=
  .leaf (decodeClippedLeaf 16 3247365642310804986222949881961642991552623265671390441112454426322643558751437668049737528247320641780197349700547865122780264465940744465779289763278955911864273532244666941258734083988024734743628874414309251714841440598535536177714112871604353 (-187010461991465534379/50000000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3244801530292048035102707503838580128474616359591450458930769195761807194709839187594762077291183534273049732275093821949911817107021899638658939942616221919038815365736042402488978349157617687936458074967869669450729885630181282352948626242588801 (-29197311648512471733/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102923842979839513199708322939421756083778797671822205456791557646048076133984052615144370129892151368864539973298057877307397558527699755065042194835965146820570869021806128858238278497015359413783428974173400725173714213477552417576096735867009 (-46740754688978434269/12500000000000000000:ℚ) true))

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3248745400359783207105337299067703615738102234085132365969406857229364357985104882600136407496035971227295289331266131388871886370543805331316405718260978560865968805065021809504948329430353122762210625776373477008240386514456681735658901897904409 (-467724797609276667903/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2299547841561363632051909664166900319287231443458203305122547076291442989232090033610969983932519796334530322718921585064370491918442733889159325323801623085027152954573719322104368369250738055190981951574143518810145249659708132725182888251474049 (-470706054557398670751/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3243646296791552223832925990709688633961572620829435130160355106833444784146531419079981094695256017187392350457466892555928690645663529273636468667871623478865116842113246451171922621866548749912036580359840463952544247030742271925297538114945305 (-466990675820187690399/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2461578039681069079096200022713645366959527856086960992990642496292495641216078598062226003656652482141048207997355722560888852653248069924043096789483557070642830837040007867072830050473374961011653198468310847755887205520687989711138198257848451 (-470673989053429770879/125000000000000000000:ℚ) true)))

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false packedTree27_packet1 packedTree28_packet1

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree28OK_packet1⟩

private def packedTree30_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2832057531878727856318763357327065444218087153598498857868938662311357481773541381845374804651160219156078916724629768965959933055501174904018968632369071431480396070324326932776507317891247276149430660139393367681868380887927589117943634819444867 (-1867049301231561792237/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1012949012928537725191452272439066206347501774955432324523214737922019178582500060775756616697404335422097532893971689968493655154350543410393630907996806645130809200737361977262068790640204581278439279394063476300032466752685852646775510898999579 (-1879427121430371039987/500000000000000000000:ℚ) true))

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree29_packet1 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false packedTree26_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3201040367399381557069917288386849871328331803775525576977184726473298468501925511283658580508786248171487151542745310335250699589379981037724687585372263254087177363958878405753508660458844120057355230412505206864632012742845189813073731260833921 (-921713320233343757583/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2520040481347696801891944012630837414940159708961903039148985846869001634198308985961734736731773676552665842887046180604208812538983169422682563062784312744113201902859321381064831382659694012442227270363685738000442401340653284498264482574491777 (-375490877104097724789/100000000000000000000:ℚ) true))

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2370751374134135624426919812702222291358242939503938530327521341193098000647725804301742716837614266734233064702177306694566851951382112128435146147506806010031510135011756662094684428744674734286270240956395000318812118364910494941143606335299868 (-14669995401719042487/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2035482097726916790186364572383034256582621006455772292081441476088255186328917207259144616146144944975949182775492525611848809808594444723051892510382033837742777535175457818197733435991495495994206515986307537994504953344043237925660509316161665 (-292344401378875833/78125000000000000:ℚ) true))

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree35_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1937715670112032676221089988101938558871726734934095917922153160947926221441001054513186180852003667288660882338114452166876154842420801659183528627522874415001910253788933437759706082515280315118534765390515466406594677784390924147679491757343001 (-941089761038054641959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1677601558330870629058145778852115700817141715218785258342415658966871892517894456280000602525959840875809683486379018402159205063841573122091190724217143122822838857104757642381979314862292235128870121763811425613255064443231700889936854293315865 (-941208518696341516191/250000000000000000000:ℚ) true))

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1918987848310142130118077646343013271467538742522280667412054637076421279307445266539209121107113861128632571824409368799740548325457215739490357854280799646417452048197905228194067295588556654959514509930363408270683520923655003165666308247425153 (-7345188119111294787/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1775518771631504890220095371025297009970414411069940277762856496301754075735977544402689635692788342906538483485194414550346517866561970311910900888755600257508136207428029694021366319704441722112857520793459529500968548883193120823744401866916123 (-235287678417282985767/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 947556290276981033026789352155170359132133993011932836177950959240794008542647017856982537737268826591150675010428005970945628451538996132759726483442727956548315750108210015807542310682582577293686031415911420916619725924947434986518959582249243 (-1880575591680811958649/500000000000000000000:ℚ) true))

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true packedTree35_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false packedTree34_packet1 packedTree37_packet1

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree37OK_packet1⟩

private def packedTree39_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false packedTree33_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3217616868951001290895381600061225494812431421237332874679339425113103829387014966507302047909898649764402545193321137494269282290125733939241920871216015534918673259479503629426923895132680334132675836946315738964026518348895939205554731889770625 (-463243193048535848331/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203500146760416808939823780000033022179229149128393334975259933167724761328741589026570120626272969401297902291539409961158534702469876813644678983728427334285661183867276063038179449669742424092894798135279387225882988147011312186014181671993610 (-941025479184357018189/250000000000000000000:ℚ) true))

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree41_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1993137419056471988959200511969109227499052971573331717325452651409600452324620601956941252912155968564971251237078341058058006173760870386458782834623484982697315317054798794828857489517199784041277762408948221349267294248530195947659100176675100 (-470314845782353789299/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2132168020487429443630329951279209302560377213576414577326087520343850103417078611362539301695599900893028719495093071801869790329836827976052532181091394872302330857735313130584045021934824740625064631254562512822457517903051375527278432871215234 (-932900908572515232399/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1721908456529778745561915015873434265791524698788633994860233700777353068270236573693141138726632663629812905611115157847502739093122726973674452819466073487393757124869682337453286244647038813381862247697795653254954706636513040021398893079093532 (-58844661771194394177/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705428354671190692151760896613603913353553187712909640947745782298218472821932796769454972200247208750310642387065716312767423593429843661272574116603473532682107254606793118191088768978908761127411359308863786485040883487811990871018287224750363 (-235252144095808765017/62500000000000000000:ℚ) true)))

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree42_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1561648824617453537844156852897842900654481037098083140555795823632267630669564850424494215051148218670667073921532691593186727122230390603934796838242701344324722773939572272242070099734396116433663919240256114955074596899407280148857069785125148 (-23512787124558580587/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1008897152283308439198750235730470673203408339911274594085985120847986305604957920898633949401654447851154012531959601547135563195863665451541565484645567892078428228321390032998278100067386273765550653940054518709110678805594470768020092429959451 (-187838894575349567649/50000000000000000000:ℚ) true))

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree41_packet1 packedTree42_packet1

private theorem packedTree43OK_packet1 : packedTree43_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK_packet1,packedTree42OK_packet1⟩

private def packedTree44_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false packedTree40_packet1 packedTree43_packet1

private theorem packedTree44OK_packet1 : packedTree44_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet1,packedTree43OK_packet1⟩

private def packedTree45_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 true packedTree39_packet1 packedTree44_packet1

private theorem packedTree45OK_packet1 : packedTree45_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet1,packedTree44OK_packet1⟩

private def packedTree46_packet1 : ClippedChartTree 360 30 4 :=
  .split 1 false packedTree32_packet1 packedTree45_packet1

private theorem packedTree46OK_packet1 : packedTree46_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree45OK_packet1⟩

private def packedTree47_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 true packedTree25_packet1 packedTree46_packet1

private theorem packedTree47OK_packet1 : packedTree47_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree46OK_packet1⟩

private def packedTree48_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 true packedTree20_packet1 packedTree47_packet1

private theorem packedTree48OK_packet1 : packedTree48_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree47OK_packet1⟩

private def packedTree49_packet1 : ClippedChartTree 360 30 4 :=
  .split 2 false packedTree3_packet1 packedTree48_packet1

private theorem packedTree49OK_packet1 : packedTree49_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree48OK_packet1⟩

private def packedTree50_packet1 : ClippedChartTree 360 30 4 :=
  .split 0 false packedTree2_packet1 packedTree49_packet1

private theorem packedTree50OK_packet1 : packedTree50_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree49OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree50_packet1 from rfl]
  exact packedTree50OK_packet1

private theorem numeric310Collision267S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision267S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision267S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_267 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 267).1 (representativePattern 267).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 267 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![true,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision267S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,true]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet0 : Array ℕ := #[616043221872858374353222257480547955866014227562067269300115129350691945620919555423086604337038541235751899785861261686591183290989492564158159676744653135828156453031672634926674918645848564875600001070050544161680926511464469956257849434243688957271001310432680448887458079705790775691488584039569738051946538088891449298166390326299190158700229870962279746853619833408351500515574263438769231733370184159898688,
  615764878855127044155424134514138516376420258248313025000312872654088479951917124427076899957722868300451507519336837129131555234368588905035348665517626613832681359828567699177959439591771480067146690611420111034084484936044641630127255717694348070284328127863759161557408406792845921135680575870746167463786622541228545608587941470411590867963458210749930581728201645770978810102919834187268709185211435716860248,
  619966208511414922265543792768797405067499008274060468179827290998083928885123726838039427902293927567990614059532975166099553164792036729126935901515017948680342078301867447244149611242880226036304548271357094030731901530635844858064840334545662968229035522864476668402944718546554681848407861343087223417988521698916857684952247831037402863282351450180808719168217329658077968529857975985827263391810630184244714,
  596200373605902392217663376481326571428295302685584820218462473598965527091838975719263124508579584055247426241733703978077436990058257399246996558647012188681161354466717279413140836004651979809073377117083952135231450405641510937974999792788251977146688455482369585616142501171405744825960480791282896183431101003610835160146847585608191261049207919332457843346466402498607780512163248244274364033302706703137688,
  620704922408718967724962798899865988895738669554709642966991221718540221120242017334248529054838709666918161505270421940176756922284516245693023885877875063642764395533281782294009174525660674576866719078286713982656498681273412638401842039837360025219270540857733703852837720541148210948580382032865413863506904033322401999118417528999389012505663453720405238446638767988482674223761122420403930386902245734218906,
  425297732827946888176169963862770059268957546076272657712097412106647302421703376959654556032357528922919804693805224205790811588286375642996714379563454035837319993310300429783592020430330899597240311361852193067146604803780957629793789810820167985143278759224878769898540114950978735135597993807149349900504314729474281445327248090441554383177033519002839134766111004308095843861768654409746564527383353715245229,
  422164606334776890509354487778948190975069123466196445915009473559708055856162325459391793391239144564580817489282450654902921109165175766321401084026978770278861334104739737444976129762834194229898251726124481808382909968820402946261111247649176937322903762419934769899900596232041714349554793158847236681954884644119277408150203440795631791517430886756062994081513911655215089964762641026729636952827422618208791,
  719651465940617983606511816697670818721040411442948520553541451109044414551068877839331849785166690045613529482347467331599991972283207170858756874048870378983502019250350161030451011150591727832400295564503184534900317828696255276531877671143916534296919947887489656562588842454334884257302309488636485846740198997903002866687605233149110818943859545402591439843263285263105532648194507869810268818581989466369840,
  981159898383538426455516903976242825271592819308552044175946621019703532366456114190512679749060707415055030853577178577396416271526646326795092141947578343973418771075559605023559303656522917661484054099593367963124792662798845452072056760511179847705944154337787088257392383571476893474095806993741398580943224176056810556177030332322673790443068794773706787893898655331665778024728228333816626061888382319622965,
  505811459116119721394331108277334035516395040783967521037850041800953933161365427531036783846539226449867274121637943249918188009259856194560354719273436121024260940981927517847869652859052205155041566323873360791541426879658613089567990104258607381241215784580151422681340700782544017631432112241284138785471636334437458676028343868385835801258802529954099905211011906076751267047216861132414589988885040238813585,
  336983768726379053229710746679090463291944466622455195275989258843022579817395010533290699423856373036718746759370978769207378781750933467700393239710014311416785744577049398514761840193350819746777730542087259870690666531372980545068877683474174201051429359860259776880945562406034729611868513075076049993905771915391577521923704293627886711856509597623929780339202570664734674329002422371521125350756575990763807,
  612290375063418779672056365890345127805372833128813096587480951971550996306324989473563226292779424517351630352053736472790694433852628955897895720319648986309001590383057411863102653459383694113983910602955841479362716065389827818698790027518786982742277059083886247907353418001282821232640080601079547511151663252853506114494332009492575094164868560606995840771541881340938153111186215233350088772446022558124929,
  1126557670271176796521743697920154060669440756865612347534456794418354499509645286646319690588682771974836478290481569938042742498794394839340158268181262228051115587731842079588590565986841047038552097468357010141794403582699986231974266367241211564301950648562683651925064953690152409482437517381172125422660980181069263366725260306447046625629566146492025353829517300332279247318304378691076047988131407893894695,
  845971555549950215287962649360297041385246848870479116219193303186664813197396078775800991575054136742333227380606115374563977370542046037118845194015743716017994387823195341521441273556276042231083989045163690388637470504215841982071366271569728198734463938853549627851106192307104449756660279893463746338284317320466188011922230280707815258591823738868981911451217803408671661130077805864673283780679373094631420,
  1044737554864895840967694661258331562762180585109508936645188616548799744700305387868415849628055282450683929470758725802822593619002310193954554119311767732792113916738833781266638635236601442094182047832199645060112236300862575722511746929364163864195599659588042641856009918351536119239011437105727150219534729253597880686332049855322638999627360801323776750338582931208862275459899470421202501633059315675914457,
  733977364107387834497862084033840043970927998041049506517203639947500168322490883989373533549722532524877139038629176324866500881268254514551573144614420418195035042732508780824988353862025929836602635201882217797121135820789184652733944016741672864652638645860662438834770831081725063522144636452281104406786361801680446754525785932597727969990398282596834559251060519306726601275092484931115496115653855746334326,
  608734035321645911088318671720809569666969227772572357067948030920632566126124036037457810902476741616159295533641043807802181113060974998753418075043533232806500475066843020540451092389116134537024672580012474877365313931714777231769281832188508935305890134111202500200771396034647668991864230719280074232354997547447138235002615366285960399812989098572457429559829154781674396677816087091844737479835577829305976,
  394613380704385069591487534707920524563714538477856320202445021864419193779163742710786023788288467265615513174605191919674286732396321982840934225825064666538911575501562635495953271437403239984600819548163732308698204231708708432748005124361422740811068825555229085922812154127888248118409291503582088042162963180212224460888213863351843126854126054956332505622545964874391044423239587330275203962937279192561167,
  455690416746905317371450055732538558876219532848887282351982204879998474124706830474003085672944844652159356170561074593126250802594129039644593855563343541121493732820931469251197295184632403228385425581105304120943789737648177506264756118874318527860299347002209747699922475996314068591432397791592914203386603576819385875172750697657697376234891205607306223473571334078888665384357871790247258430324705814267041,
  696153321008950894282598505264612233072245707992599416479519357019725665739708319988078223002796864556956345119298253131241057480848567759204700500732249553145009591049662488392932285480734982121706249057150193450356071672923627867933019052302930986582632378517172211916444589582339895720848797221994335490006833847315506288049739409737318867179992016407083211646723953498927690802123831559895554468519176476576297,
  418007899424040945738678052779914085432529279468610436181673237833000503530488708600726891097470823313183751704038211204394318408767279274069733199061384586592646582894489507627456579773403885920716707361882606063977257738320657989289007982940589973304914190573964613715787781088381117757173334426172207401890526371464899291050104999107770734037139271602443320660675655600930877240336882360538826374611823489465055,
  2490513205267957979116787773939336334332764415743744]

private def model_packet0 : ClippedChartReplay 64 338 33 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 537418469676592841854519717556531993019166046838885815712613819182306413596408730932271509553606196453575877169306374093723314407336052978183821208551948194443444523876836402699165154562839483147546398393544435521834980076343704223990170269942016 (-1875905066548805952801/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662038844092981660754014839094705848528125201444153334968543473110134725792717467418645641759877911668345152524550729790406820768952315869977037762421464634083448951443313652972897373667993819597929285090656802273625349789766089701975980325027970 (-93026623167844842291/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2974597853125204117264403095150498300585078900752780717153759155151495158651832924531687752605901995173774675118479101143797090324294455894408155234980282811386931331080335586911784587995989794558865789551228907631565631968094346216272414242156674 (-183179646303927255081/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1654647205161927120324719859646079347556817526892374569291872739792880957979740995040536894700655328207640712901307940321684097201989222217281723141269137752904899236852389164224312528504989679229746319347438039266129670947771946557229527233102085 (-14632648386593824287/3906250000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 549383023417552917454005410601959557113689980210582237953058284434284439960186757162120416425758622855566492078107696789471212399153892573715548530936299303545206610273826845545148636735313003706995428783542396692021614678741997148199415412187392 (-58554907395869017047/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1060625837062256467921095770277622770742442810148626059209521884744140005905848279262283597784411981822035740974626989036189125899740906092113225739352059739662240882270979430706805404283713851156437389812652701635881446082038560865741878915735682 (-1880372823639512153967/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1167718811255023706953532910821466864706311055644945856652967400772847675000204858605641850846188932868401583646339159399297599592054381340144041441240008289517951792145945240966029406762895649366072879045906194585924618738515980598073498930413698 (-373275712379719464477/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 380280197832934915828632313014962916305607233898635133630710442674684300148964647259882247671190940151743874103131132778338403155899960891885650280949903624887914236304469808481698224328134410885447588188910427421576961397638879970710523623579904 (-469232793173079420981/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 617692273069415770945991495053987726163517771234064033484264067447558672210027530270122798447677138036297196771433119189925868796368767158305017688812053299921249515484887722889113263004265900375998133922861500228360653674014739100745952170594560 (-234473871520219423941/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 591655447900353423000679782482166344951470797902488934868123091801313461570513272610334706526917378991430392724211423993356137888514272406457011685992909893749324760052273522723579849198293661820618444531221778626218790926626185837762019649110272 (-234536044499727695211/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 574976321439102801715004579425816276962286093226934461074592058164331775351062951502510913955445772295416816648660023266733258462913074815361473049592119498813049992125138376608329500667034267525461586276802048205227827192733780569723736616116480 (-939489643196494737591/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 605416953390179749389313208096216110301687425517033760374703383019665422622319865914570913592205275363148321624390395057328420064284968926032764210246094694725569479627948710407157180090221041506293852147376859378499439564618257734741303952040192 (-940994571760784424753/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1358605857663340390961818232795299789423635979519721841942348244400123770878957727538093130532962184807715484525079658002095764950606259834359806092548278629382854954950733011878559624800591742150401681306484468522477079162955591067917068524994821 (-234335653831897760073/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1770409014868339835943538561302033378678298157852172456774262058980580571928689404757160320149696887905700073387108702788368793016473413513801081053561144753883587904906377532067583786620532782200083495410465137877909977421797987315178403102142594 (-369835637940908169573/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1304114114403767311559138685707243300517290934610037865656277156374662873125941908944347702698930980915303563640865693455722286046582040330148247820186470474035637550213078430658967976286428204341304327929803359382007763427831595573294562258997509 (-938555297111451865977/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037891933771118293099672960130895250361780586109668926663075384735665268892290724372826414084686721522581744974015019279034831901639908809887754044210357034949757185523543411426724804998423251486675350781821355451570526707217712241136474615431298 (-188197039915337752029/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1952434791033987128396206604153309573385998049430057680208566584247743416004229955008455887830969255357622954064175220701396907518738590224032001993955535556226879802981044542083384205652302407216927725655848534804882873426237533189429198167699586 (-466660546301136821733/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1316707571302859386553279761704334935449212232730444119636500822805751869213914972312463344129747142269397515979818218634339116635055910539231549808796092111027228632715217675655660815598601917783757097879074918046191519805778226094990941700788485 (-1880683041195524543607/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1579439269452896615620176777486904393282884533330732187597355009905563013355687298244734475061242877526020901520518883430268040670443793073783848676311705316039310034778013489922827194110329370335574362187567940883676319032801331660887924833059077 (-937735770018009858909/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1337413891965324134752076349138296128190745019480109423895333932207938925685696149272197768470834387065857387964136811651807490383076734938621806839527764195433627883518229676976077287707710799091224915541904491543954082012817325398245253363748994 (-1876524991496036722821/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303003004405025836340527648164563388074784162841337817497702728049624128550788587348099093422453660192457951867258665196353800712775738335372733357360397784026915205446253772121727838223827775554087779221833219499383317326018820540198622943080720 (-1880924821142791996671/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1310699247501000932930670461989365073074703170912983364720657997782346201672107302447662640951969708255034832193733010911945617402111255694588219797566312769912572109062863099638599258574309432985972995909508458158882579254727239044198486419656974 (-941435831616452767407/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1132348198461155558397886781943346420457865599639838176597647634002077501016064516286610245757226686769483546394270197083133292885511555536308440934943644722367442579073421763220257940637990519034046376763170432513360003002854826803975571976319237 (-1880623183329174958389/500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2942037808414795177512624069196344038196769257083080646750312556645500830238506281538632005431418420865282075107170553333620046634479835318923395249208022443293614345917574019254025307573990747129629355255066773513162223657841052665072574383935617 (-919758640180889613093/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1772582422916420090649522641324728566640242918683870152553471569310586777781190087692073316625085356672994205185006014320439240292356168600255461608251770440787476614462166122547428531259281097072977681902980845720733260626992679691384083032871041 (-938801067622782166557/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1740959494703144247186741409348414800183791278307497045246877209560771199688636958182208061240783125197824640985689438893192075382040926545627234095575475541422762675621947151524804526856899874683663646951808713016111699608627311575327033919250562 (-376493892241657961643/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2532523316929223755890643344285990440130826408484621003777310191550769304877065287743122655679133329714194754037745560562398284865978977830804837172556324199558813868487891677400304583484218108538430678699733498939794912323998945360988597947105544 (-937016576600819721477/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1940408323737141067692465695882556280865755035487291838687022346632821514286154400312159928987201930021081537121390327254888579397757461492456991904522121860125363894443340108481934462748371062357273372405789642580454670267359298396709103546163464 (-1866906181172900927853/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2305647876608605284510239534652665850544446062488526477493738313971741943701500891804619092048279969641209637066190177303212958663845979885951505542191246525492271003602350693091878507620324606320676984150129200816335678796348215915508275398258952 (-937804483457906838507/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2354169897618622770617205609930811471623940930575118759673207850824457438196744834314168069061172311130952629443881255118318431279683710331562095172712359420150861942358195601058216542938079998452113578195156962163644657055329739851827216571519250 (-29225056167379294563/7812500000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3084676561014950372662643181261926459211661046951299702302743699996196221818236703425619533929267043107382346927759413529866120835084830375785414615359297527027184760639131829116551280963027187220896535243984407941107951459891067860556964331937922 (-375399079225061049843/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2623024500021652305405456053882157908385039182351029468109470883511720699370592894655274742395681716706681338832467626423487479050794161420143131636424011447480900524011355874034934770856176892371232367458172541393130273406266804423835730228453506 (-29364356284458330711/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3090940144744317538449169621048897497867458861820051037636263250943223177600956204589035215895603247851080426126502963833955034751846689845383993900532105623995398042000374523058857973934807089022786220640167794524612497197556772311757593484968066 (-445005420261776397873/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2708509330646838679994943400026680618484013085026350101483335425827603732256330404632922700801055629512036950881458135662269583178632126235676205567944203373324169459657278235456513328635112900097615084093332648220409002649164489811966129158234242 (-469344480855303455967/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2319885441863235395655218995208172625456764175256298205103530111866928177536111231353435840813502467573621902344444257033750591086953830376249108499532946893726070286114738637156801847520106524020904460011394069327553309545518168468065678925947009 (-376556112806165797077/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2369937016824589359798020449179300209078962253839388726149761188143839673860784648607256564497813492071552897390076722315955743724836347763243602932254679836790254414986153457524688251507716204141349555288663230284573680064554916271490918614306946 (-935238952102672422093/250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2032154211539350572215143718160477881481752403372686314989071518650471590454567328761055859341790585119396206044597893174093259979684064198474774736726427205654201365487942578748964801250632514033743956929007632675173744146971837941310511824302210 (-933845371770266262321/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752365836657731842752605379069979976480413352005245756595232688261217604851333946896647196327722769438981498092507137684245308218838188383099711600709278827855903718427027192053571554266137291506563947890222842081604667742935802410113434480705792 (-467891453469095555499/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2791154993657913586108824701073545627499738792463554302224154041971893208983837575131758369794852287397919318748548167064293531338842576222376896601224177404796332149149810832176971771040601487085759907564085305257527642815004399546607783409004674 (-372702344875405227/100000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2627150438139722009039825786151668554425617431841878028977469377459806592930968643517781243968046183494208236744350876682682199252800679582119590523188399905150810799026817311168687151276659607976250998385694910143698521838067983622079969953841282 (-941254293971058690999/250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2450953157761696589287771864109787150638736748083642857793894691873614887674047092396047709208095535920287052048427447862523261018441198398814966210937951910582936861731705996986855015704108030747505009271677561454245972844185623517019662463406210 (-466358424904285401849/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704285545556961620523058165002470464100323332683630186485174762884462855417352026213196321021341884669000657036531778118027801989729737662737219329881428818736201284338480423428737941785159087497649888430531671311588505122978596299710525429104901 (-941513535333622315917/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3064690880802932549211428422081800265014538589921625934406012547591149818779895731204008544300520290027520727634400297989951147688968316964950050909212174517618431824888548221704763722226294404160811426901498690292187145994647823633543676123512962 (-937153619079229418619/250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3101788379100259728842587982774129532195982595649450468240918781810565829787124748790328735287156088918063276752478365519647790018837931169544255550336896934566891639527438661213493264552325369305670221107548451195975421465871379161251136253444225 (-893134514053347693/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255083348078235562665991523759492784724446052785148423302076304033835837142034202411771515175400511896370134451333944940061333935812033441008811255649558482172366692256566755661445986250657503348194922968625504616243669415916438603958254411620482 (-2343186407821317531/625000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2957426830364871265626168828770842970293795329791352412314348035902141993510561349210774890819579001944376486982790164279282448332716883966613362495188439428841403199444471528197777605150723706465120317416674061704633565972841464922102303798800514 (-371441097536145644559/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2552403168459051381229531632503949108347653342607384563636348248586072977197552819489403217309429111639264554301941192026224878461406066923818211927505456362945470954409931311224922156795299960702002220349581562160180397749127931415990610106114178 (-116785268966986118337/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800545980344026126577821377709196595503593180545867581901496702625857057841336875587364273366646581716087902204858348395824399822436791717161284393511003015757395975092420276467685334936490831516975255103895732039418441038975833564263225716531330 (-93448994990614773/25000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3097790331415257496900270018738977827453999721702798879277340988223506792792849312909827991558184452265968084054917371171360120176223830619465039937733880139093537643890570434562458829947046993586892661087587222211583452084216528924970809842737282 (-1875424938989591173461/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3170292876549735220638228769847871399737697594135014312855463445622993770184986161131704459119009645700879421578677947809456830304129393745092276143868013298501947762745617706393005033184546677366357375720016271960157854498596079296081347082621058 (-1825719654002086371/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3211563353723201727655559229664189621248890321713003136478900456843756775347851284059433643441779801243617410030072465288268680416480001341050582234044754703030468468655212333017679028842040801507477039122410414419389483864113667538564470560485506 (-37633367901845161593/10000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2239225596900453435783271167506011516236166889167716428963964665578884739773650724842217726688209332783627318405727173606640930862001613073862880968761664397456985693654836200163206139384071026094159905678153395764515544828595083371730582553256192 (-939023084971302275949/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091894307283952909333457461321613526513868519160176955414672291547741947213679804999267159612460845464531358843784797298096475416883350404944627721505923781209281274903705916659285509622040034971619784041399685898200241607715266716360334108426496 (-232603252666796839947/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2774968649091411391947737926510235433890937674270639330331922685537103814448362219371265329521495548197185763910672990319412551668353023531790242803175874034702831817403675686259470950996994196208517322538283595055122634471203365544209308824170626 (-1863092451221614701/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2173408934393781346230334602111501265041264132250371316877549030596694241422064930737917318144263355818342144846049874787188009759101133660048290358905223333071320298960985889788564782065165650130114337536432149391940482470489462949830238578573568 (-464070002055623965509/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3238945815461136758982104034232256862936525988222796254974616947075283000189436693272538933733507394747011151234644120997866708028499754788404969559354982359724193002844241684955231734658703880382564317395412685687826927602377610827473464465846402 (-116578483845371256597/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2979326855845479224232331001197327273856973901097500848740168337715226434374534077654560348930930097541548232949370716002186032525242172574649349515097986814861287819833919082388373993671855261513723513720666112897679299457663571345457999588757634 (-584497952092859211/156250000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2951651444270330639821169365730047024600962247986336654531460829046195279430336528541812448990011111362721499289167081712185408408294265985133042697288714236390337913193921678015598775460837322198475633807732451328856306525811302594566236728610946 (-117519421942735138017/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052988121421088986493160839254987312999339946625175438216744120166414093107921868827677482668809088295950037325385166483333230078912648001470824604855248359172332462680080038596894424607025996993320814936695041140592298769430420341952691253907717 (-939586898193055299423/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1949142146344576211949046430849418715509100330469955691032400578140211391856013480285575744154669883517794863379537901723205053028170336032539934984058990297529262804975750350970621775207520413344784424560881513102207729781061081763525786049040514 (-470455354549303488681/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330437325583335454351900856220384774799787248263286520330429711158663936511017937549014005332368238423053980385575918880465774208273926186721889823809155964241991036517757894029130407467861053092003929338457849641937112025458964876698526239916161 (-1878969974039671900989/500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2380401501740533259898313135297992846848435934874907560818638428957831486322268495412980540860782173967225501421095384174887399545190259809930906221837980162606170972287533637171545458291669013444458784771920248764111905264057991702253012269338754 (-939430349939517706371/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2521737308692344458099149961751094343234552289148326682938064941775597304599808235495882644897084550282170792719059914510869914941613473545004216914081334237464850423710714786578723255482173041225386309357790714802091568255647321245346014792441986 (-939803848327058787/250000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3182858697654634037938636648896009312012733827178294913026836592718560957423433520917101857410240621098970734176333649502825326785823532995609887917051686761143375625184601305653464796341542547784005921597048897773869118389625865975457403085082754 (-28639939867839990303/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2226024230669919962494012589028269337195633399358462316418475900311164063292210846046400244999333381999125605007710224781998135851805920014520642313185995261614714549749902281354764497789759941109102687697070402162461866355264963492279534465810696 (-470481140442068184009/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2664944587663697221429111138277354063732491100095064727078281643042107843043669906772538015686642946592849784636114506841272435670945887105523183030234692152180382861213838375089159578818631989674059413816262508626252638192245703040203116787257474 (-47070750923699756037/12500000000000000000:ℚ) true))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤338) (j : Fin n) :
    Fin 338 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough338 : ∀ j : Fin 18,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
    have valid := supportThrough320_packet0 offset
    rwa [atIndex] at valid
  by_cases h338 : j.val<338
  · let offset : Fin 18 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough338 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 537418469676592841854519717556531993019166046838885815712613819182306413596408730932271509553606196453575877169306374093723314407336052978183821208551948194443444523876836402699165154562839483147546398393544435521834980076343704223990170269942016 (-1875905066548805952801/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662038844092981660754014839094705848528125201444153334968543473110134725792717467418645641759877911668345152524550729790406820768952315869977037762421464634083448951443313652972897373667993819597929285090656802273625349789766089701975980325027970 (-93026623167844842291/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2974597853125204117264403095150498300585078900752780717153759155151495158651832924531687752605901995173774675118479101143797090324294455894408155234980282811386931331080335586911784587995989794558865789551228907631565631968094346216272414242156674 (-183179646303927255081/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1654647205161927120324719859646079347556817526892374569291872739792880957979740995040536894700655328207640712901307940321684097201989222217281723141269137752904899236852389164224312528504989679229746319347438039266129670947771946557229527233102085 (-14632648386593824287/3906250000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 549383023417552917454005410601959557113689980210582237953058284434284439960186757162120416425758622855566492078107696789471212399153892573715548530936299303545206610273826845545148636735313003706995428783542396692021614678741997148199415412187392 (-58554907395869017047/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1060625837062256467921095770277622770742442810148626059209521884744140005905848279262283597784411981822035740974626989036189125899740906092113225739352059739662240882270979430706805404283713851156437389812652701635881446082038560865741878915735682 (-1880372823639512153967/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1167718811255023706953532910821466864706311055644945856652967400772847675000204858605641850846188932868401583646339159399297599592054381340144041441240008289517951792145945240966029406762895649366072879045906194585924618738515980598073498930413698 (-373275712379719464477/100000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 380280197832934915828632313014962916305607233898635133630710442674684300148964647259882247671190940151743874103131132778338403155899960891885650280949903624887914236304469808481698224328134410885447588188910427421576961397638879970710523623579904 (-469232793173079420981/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 617692273069415770945991495053987726163517771234064033484264067447558672210027530270122798447677138036297196771433119189925868796368767158305017688812053299921249515484887722889113263004265900375998133922861500228360653674014739100745952170594560 (-234473871520219423941/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 591655447900353423000679782482166344951470797902488934868123091801313461570513272610334706526917378991430392724211423993356137888514272406457011685992909893749324760052273522723579849198293661820618444531221778626218790926626185837762019649110272 (-234536044499727695211/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 574976321439102801715004579425816276962286093226934461074592058164331775351062951502510913955445772295416816648660023266733258462913074815361473049592119498813049992125138376608329500667034267525461586276802048205227827192733780569723736616116480 (-939489643196494737591/250000000000000000000:ℚ) true))))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 605416953390179749389313208096216110301687425517033760374703383019665422622319865914570913592205275363148321624390395057328420064284968926032764210246094694725569479627948710407157180090221041506293852147376859378499439564618257734741303952040192 (-940994571760784424753/250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true packedTree1_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1358605857663340390961818232795299789423635979519721841942348244400123770878957727538093130532962184807715484525079658002095764950606259834359806092548278629382854954950733011878559624800591742150401681306484468522477079162955591067917068524994821 (-234335653831897760073/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1770409014868339835943538561302033378678298157852172456774262058980580571928689404757160320149696887905700073387108702788368793016473413513801081053561144753883587904906377532067583786620532782200083495410465137877909977421797987315178403102142594 (-369835637940908169573/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1304114114403767311559138685707243300517290934610037865656277156374662873125941908944347702698930980915303563640865693455722286046582040330148247820186470474035637550213078430658967976286428204341304327929803359382007763427831595573294562258997509 (-938555297111451865977/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037891933771118293099672960130895250361780586109668926663075384735665268892290724372826414084686721522581744974015019279034831901639908809887754044210357034949757185523543411426724804998423251486675350781821355451570526707217712241136474615431298 (-188197039915337752029/50000000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 1952434791033987128396206604153309573385998049430057680208566584247743416004229955008455887830969255357622954064175220701396907518738590224032001993955535556226879802981044542083384205652302407216927725655848534804882873426237533189429198167699586 (-466660546301136821733/125000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 1316707571302859386553279761704334935449212232730444119636500822805751869213914972312463344129747142269397515979818218634339116635055910539231549808796092111027228632715217675655660815598601917783757097879074918046191519805778226094990941700788485 (-1880683041195524543607/500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1579439269452896615620176777486904393282884533330732187597355009905563013355687298244734475061242877526020901520518883430268040670443793073783848676311705316039310034778013489922827194110329370335574362187567940883676319032801331660887924833059077 (-937735770018009858909/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1337413891965324134752076349138296128190745019480109423895333932207938925685696149272197768470834387065857387964136811651807490383076734938621806839527764195433627883518229676976077287707710799091224915541904491543954082012817325398245253363748994 (-1876524991496036722821/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303003004405025836340527648164563388074784162841337817497702728049624128550788587348099093422453660192457951867258665196353800712775738335372733357360397784026915205446253772121727838223827775554087779221833219499383317326018820540198622943080720 (-1880924821142791996671/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1310699247501000932930670461989365073074703170912983364720657997782346201672107302447662640951969708255034832193733010911945617402111255694588219797566312769912572109062863099638599258574309432985972995909508458158882579254727239044198486419656974 (-941435831616452767407/250000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 1132348198461155558397886781943346420457865599639838176597647634002077501016064516286610245757226686769483546394270197083133292885511555536308440934943644722367442579073421763220257940637990519034046376763170432513360003002854826803975571976319237 (-1880623183329174958389/500000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true packedTree8_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false packedTree5_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false packedTree0_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 2942037808414795177512624069196344038196769257083080646750312556645500830238506281538632005431418420865282075107170553333620046634479835318923395249208022443293614345917574019254025307573990747129629355255066773513162223657841052665072574383935617 (-919758640180889613093/250000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 1772582422916420090649522641324728566640242918683870152553471569310586777781190087692073316625085356672994205185006014320439240292356168600255461608251770440787476614462166122547428531259281097072977681902980845720733260626992679691384083032871041 (-938801067622782166557/250000000000000000000:ℚ) true)

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1740959494703144247186741409348414800183791278307497045246877209560771199688636958182208061240783125197824640985689438893192075382040926545627234095575475541422762675621947151524804526856899874683663646951808713016111699608627311575327033919250562 (-376493892241657961643/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2532523316929223755890643344285990440130826408484621003777310191550769304877065287743122655679133329714194754037745560562398284865978977830804837172556324199558813868487891677400304583484218108538430678699733498939794912323998945360988597947105544 (-937016576600819721477/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1940408323737141067692465695882556280865755035487291838687022346632821514286154400312159928987201930021081537121390327254888579397757461492456991904522121860125363894443340108481934462748371062357273372405789642580454670267359298396709103546163464 (-1866906181172900927853/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2305647876608605284510239534652665850544446062488526477493738313971741943701500891804619092048279969641209637066190177303212958663845979885951505542191246525492271003602350693091878507620324606320676984150129200816335678796348215915508275398258952 (-937804483457906838507/250000000000000000000:ℚ) true))))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 2354169897618622770617205609930811471623940930575118759673207850824457438196744834314168069061172311130952629443881255118318431279683710331562095172712359420150861942358195601058216542938079998452113578195156962163644657055329739851827216571519250 (-29225056167379294563/7812500000000000000:ℚ) true)

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true packedTree18_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false packedTree17_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 true packedTree16_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3084676561014950372662643181261926459211661046951299702302743699996196221818236703425619533929267043107382346927759413529866120835084830375785414615359297527027184760639131829116551280963027187220896535243984407941107951459891067860556964331937922 (-375399079225061049843/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2623024500021652305405456053882157908385039182351029468109470883511720699370592894655274742395681716706681338832467626423487479050794161420143131636424011447480900524011355874034934770856176892371232367458172541393130273406266804423835730228453506 (-29364356284458330711/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3090940144744317538449169621048897497867458861820051037636263250943223177600956204589035215895603247851080426126502963833955034751846689845383993900532105623995398042000374523058857973934807089022786220640167794524612497197556772311757593484968066 (-445005420261776397873/125000000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2708509330646838679994943400026680618484013085026350101483335425827603732256330404632922700801055629512036950881458135662269583178632126235676205567944203373324169459657278235456513328635112900097615084093332648220409002649164489811966129158234242 (-469344480855303455967/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2319885441863235395655218995208172625456764175256298205103530111866928177536111231353435840813502467573621902344444257033750591086953830376249108499532946893726070286114738637156801847520106524020904460011394069327553309545518168468065678925947009 (-376556112806165797077/100000000000000000000:ℚ) true))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2369937016824589359798020449179300209078962253839388726149761188143839673860784648607256564497813492071552897390076722315955743724836347763243602932254679836790254414986153457524688251507716204141349555288663230284573680064554916271490918614306946 (-935238952102672422093/250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2032154211539350572215143718160477881481752403372686314989071518650471590454567328761055859341790585119396206044597893174093259979684064198474774736726427205654201365487942578748964801250632514033743956929007632675173744146971837941310511824302210 (-933845371770266262321/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752365836657731842752605379069979976480413352005245756595232688261217604851333946896647196327722769438981498092507137684245308218838188383099711600709278827855903718427027192053571554266137291506563947890222842081604667742935802410113434480705792 (-467891453469095555499/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2791154993657913586108824701073545627499738792463554302224154041971893208983837575131758369794852287397919318748548167064293531338842576222376896601224177404796332149149810832176971771040601487085759907564085305257527642815004399546607783409004674 (-372702344875405227/100000000000000000:ℚ) true)))

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2627150438139722009039825786151668554425617431841878028977469377459806592930968643517781243968046183494208236744350876682682199252800679582119590523188399905150810799026817311168687151276659607976250998385694910143698521838067983622079969953841282 (-941254293971058690999/250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2450953157761696589287771864109787150638736748083642857793894691873614887674047092396047709208095535920287052048427447862523261018441198398814966210937951910582936861731705996986855015704108030747505009271677561454245972844185623517019662463406210 (-466358424904285401849/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704285545556961620523058165002470464100323332683630186485174762884462855417352026213196321021341884669000657036531778118027801989729737662737219329881428818736201284338480423428737941785159087497649888430531671311588505122978596299710525429104901 (-941513535333622315917/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3064690880802932549211428422081800265014538589921625934406012547591149818779895731204008544300520290027520727634400297989951147688968316964950050909212174517618431824888548221704763722226294404160811426901498690292187145994647823633543676123512962 (-937153619079229418619/250000000000000000000:ℚ) true)))

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree29_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false packedTree27_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true packedTree26_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3101788379100259728842587982774129532195982595649450468240918781810565829787124748790328735287156088918063276752478365519647790018837931169544255550336896934566891639527438661213493264552325369305670221107548451195975421465871379161251136253444225 (-893134514053347693/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255083348078235562665991523759492784724446052785148423302076304033835837142034202411771515175400511896370134451333944940061333935812033441008811255649558482172366692256566755661445986250657503348194922968625504616243669415916438603958254411620482 (-2343186407821317531/625000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 true packedTree30_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2957426830364871265626168828770842970293795329791352412314348035902141993510561349210774890819579001944376486982790164279282448332716883966613362495188439428841403199444471528197777605150723706465120317416674061704633565972841464922102303798800514 (-371441097536145644559/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2552403168459051381229531632503949108347653342607384563636348248586072977197552819489403217309429111639264554301941192026224878461406066923818211927505456362945470954409931311224922156795299960702002220349581562160180397749127931415990610106114178 (-116785268966986118337/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800545980344026126577821377709196595503593180545867581901496702625857057841336875587364273366646581716087902204858348395824399822436791717161284393511003015757395975092420276467685334936490831516975255103895732039418441038975833564263225716531330 (-93448994990614773/25000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3097790331415257496900270018738977827453999721702798879277340988223506792792849312909827991558184452265968084054917371171360120176223830619465039937733880139093537643890570434562458829947046993586892661087587222211583452084216528924970809842737282 (-1875424938989591173461/500000000000000000000:ℚ) true))

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34_packet0 : ClippedChartTree 338 33 4 :=
  .leaf (decodeClippedLeaf 16 3170292876549735220638228769847871399737697594135014312855463445622993770184986161131704459119009645700879421578677947809456830304129393745092276143868013298501947762745617706393005033184546677366357375720016271960157854498596079296081347082621058 (-1825719654002086371/500000000000000000:ℚ) true)

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 true packedTree33_packet0 packedTree34_packet0

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree34OK_packet0⟩

private def packedTree36_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3211563353723201727655559229664189621248890321713003136478900456843756775347851284059433643441779801243617410030072465288268680416480001341050582234044754703030468468655212333017679028842040801507477039122410414419389483864113667538564470560485506 (-37633367901845161593/10000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2239225596900453435783271167506011516236166889167716428963964665578884739773650724842217726688209332783627318405727173606640930862001613073862880968761664397456985693654836200163206139384071026094159905678153395764515544828595083371730582553256192 (-939023084971302275949/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091894307283952909333457461321613526513868519160176955414672291547741947213679804999267159612460845464531358843784797298096475416883350404944627721505923781209281274903705916659285509622040034971619784041399685898200241607715266716360334108426496 (-232603252666796839947/62500000000000000000:ℚ) true)))

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2774968649091411391947737926510235433890937674270639330331922685537103814448362219371265329521495548197185763910672990319412551668353023531790242803175874034702831817403675686259470950996994196208517322538283595055122634471203365544209308824170626 (-1863092451221614701/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2173408934393781346230334602111501265041264132250371316877549030596694241422064930737917318144263355818342144846049874787188009759101133660048290358905223333071320298960985889788564782065165650130114337536432149391940482470489462949830238578573568 (-464070002055623965509/125000000000000000000:ℚ) true))

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree36_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree37OK_packet0⟩

private def packedTree39_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3238945815461136758982104034232256862936525988222796254974616947075283000189436693272538933733507394747011151234644120997866708028499754788404969559354982359724193002844241684955231734658703880382564317395412685687826927602377610827473464465846402 (-116578483845371256597/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2979326855845479224232331001197327273856973901097500848740168337715226434374534077654560348930930097541548232949370716002186032525242172574649349515097986814861287819833919082388373993671855261513723513720666112897679299457663571345457999588757634 (-584497952092859211/156250000000000000:ℚ) true))

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2951651444270330639821169365730047024600962247986336654531460829046195279430336528541812448990011111362721499289167081712185408408294265985133042697288714236390337913193921678015598775460837322198475633807732451328856306525811302594566236728610946 (-117519421942735138017/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052988121421088986493160839254987312999339946625175438216744120166414093107921868827677482668809088295950037325385166483333230078912648001470824604855248359172332462680080038596894424607025996993320814936695041140592298769430420341952691253907717 (-939586898193055299423/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1949142146344576211949046430849418715509100330469955691032400578140211391856013480285575744154669883517794863379537901723205053028170336032539934984058990297529262804975750350970621775207520413344784424560881513102207729781061081763525786049040514 (-470455354549303488681/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330437325583335454351900856220384774799787248263286520330429711158663936511017937549014005332368238423053980385575918880465774208273926186721889823809155964241991036517757894029130407467861053092003929338457849641937112025458964876698526239916161 (-1878969974039671900989/500000000000000000000:ℚ) true))

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree41_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false packedTree39_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false packedTree38_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet0,packedTree41OK_packet0⟩

private def packedTree43_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2380401501740533259898313135297992846848435934874907560818638428957831486322268495412980540860782173967225501421095384174887399545190259809930906221837980162606170972287533637171545458291669013444458784771920248764111905264057991702253012269338754 (-939430349939517706371/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2521737308692344458099149961751094343234552289148326682938064941775597304599808235495882644897084550282170792719059914510869914941613473545004216914081334237464850423710714786578723255482173041225386309357790714802091568255647321245346014792441986 (-939803848327058787/250000000000000000:ℚ) true))

private theorem packedTree43OK_packet0 : packedTree43_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree44_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3182858697654634037938636648896009312012733827178294913026836592718560957423433520917101857410240621098970734176333649502825326785823532995609887917051686761143375625184601305653464796341542547784005921597048897773869118389625865975457403085082754 (-28639939867839990303/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2226024230669919962494012589028269337195633399358462316418475900311164063292210846046400244999333381999125605007710224781998135851805920014520642313185995261614714549749902281354764497789759941109102687697070402162461866355264963492279534465810696 (-470481140442068184009/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2664944587663697221429111138277354063732491100095064727078281643042107843043669906772538015686642946592849784636114506841272435670945887105523183030234692152180382861213838375089159578818631989674059413816262508626252638192245703040203116787257474 (-47070750923699756037/12500000000000000000:ℚ) true))

private theorem packedTree44OK_packet0 : packedTree44_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree45_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 false packedTree43_packet0 packedTree44_packet0

private theorem packedTree45OK_packet0 : packedTree45_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK_packet0,packedTree44OK_packet0⟩

private def packedTree46_packet0 : ClippedChartTree 338 33 4 :=
  .split 0 true packedTree42_packet0 packedTree45_packet0

private theorem packedTree46OK_packet0 : packedTree46_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet0,packedTree45OK_packet0⟩

private def packedTree47_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 true packedTree35_packet0 packedTree46_packet0

private theorem packedTree47OK_packet0 : packedTree47_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree46OK_packet0⟩

private def packedTree48_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 true packedTree32_packet0 packedTree47_packet0

private theorem packedTree48OK_packet0 : packedTree48_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet0,packedTree47OK_packet0⟩

private def packedTree49_packet0 : ClippedChartTree 338 33 4 :=
  .split 2 false packedTree25_packet0 packedTree48_packet0

private theorem packedTree49OK_packet0 : packedTree49_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree48OK_packet0⟩

private def packedTree50_packet0 : ClippedChartTree 338 33 4 :=
  .split 1 false packedTree24_packet0 packedTree49_packet0

private theorem packedTree50OK_packet0 : packedTree50_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree49OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree50_packet0 from rfl]
  exact packedTree50OK_packet0

private theorem numeric310Collision248S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision248S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision248S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_248 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 248).1 (representativePattern 248).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 248 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision248S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 267).1 (representativePattern 267).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 248).1 (representativePattern 248).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_267, @HlawkaSchatten.MiddlePrimal.exclude_collision310_248⟩

#print axioms solution
